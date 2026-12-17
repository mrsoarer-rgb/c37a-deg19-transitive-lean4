#!/usr/bin/env python3
"""
Layer-3 Hostile Tamper Negative-Control Suite for External `lrat-check` Verification.
Tests real curated .cnf.gz + .lrat.gz certificates from every SAT stage of the C_19 elimination:
  - Positive controls: every curated .cnf.gz + .lrat.gz MUST pass external `lrat-check` ("c VERIFIED", exit 0).
  - Negative controls (6 hostile mutations on real verified proofs — EVERY ONE MUST BE REJECTED):
      T1_lrat_drop_final_empty_clause: strip the final empty-clause derivation line from .lrat -> REJECT
      T2_lrat_corrupt_hint_id: mutate a clause hint ID in the final derivation step -> REJECT
      T3_lrat_truncate_half: truncate the .lrat proof at 50% of its lines -> REJECT
      T4_cnf_drop_unit_clause: delete clause #1 (unit clause -n_{p1}) from .cnf -> REJECT
      T5_cnf_flip_literal_sign: flip the sign of a literal in clause #1 of .cnf -> REJECT
      T6_lrat_bogus_empty_no_hints: replace proof with unhinted empty clause `99999999 0 0` -> REJECT
Zero floating-point arithmetic on any decision path. Pure Python 3 standard library only.
"""
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile


def run_lrat_check(checker_bin: str, cnf_path: str, lrat_path: str) -> tuple[bool, str]:
    # Strict pre-check: final empty-clause derivation MUST carry >= 1 positive RUP hint
    # (guards against upstream lrat-check.c treating empty-hint `id 0 0` as a vacuous pure-literal RAT).
    last_nonempty = ""
    with open(lrat_path, "r") as fp:
        for line in fp:
            s = line.strip()
            if s:
                last_nonempty = s
    toks = last_nonempty.split()
    if len(toks) < 4 or toks[1] != "0" or toks[-1] != "0":
        return False, "REJECTED_PRECHECK: final line is not a hinted empty-clause derivation"
    proc = subprocess.run(
        [checker_bin, cnf_path, lrat_path],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    out = proc.stdout
    ok = (proc.returncode == 0) and ("c VERIFIED" in out) and ("NOT VERIFIED" not in out)
    # Extract compact diagnostic line
    diag = ""
    for line in out.splitlines():
        if any(k in line for k in ("VERIFIED", "FAILED", "ERROR", "WARNING")):
            diag = line.strip()
            if "FAILED" in line or "ERROR" in line:
                break
    return ok, diag


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        while True:
            b = fp.read(65536)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def main():
    if len(sys.argv) < 3:
        print("Usage: verify_lrat_tamper_suite.py <lrat-check-bin> <curated_witnesses_dir> [out.json]", file=sys.stderr)
        sys.exit(2)

    checker_bin = sys.argv[1]
    wit_dir = sys.argv[2]
    out_json = sys.argv[3] if len(sys.argv) > 3 else ""

    cnf_gzs = sorted(f for f in os.listdir(wit_dir) if f.endswith(".cnf.gz"))
    assert len(cnf_gzs) >= 1, f"No .cnf.gz witnesses found in {wit_dir}"

    pos_results = []
    tamper_target = None

    with tempfile.TemporaryDirectory(prefix="c37a_lrat_tamper_") as tmp:
        for fn in cnf_gzs:
            stem = fn[:-7]
            cnf_gz = os.path.join(wit_dir, stem + ".cnf.gz")
            lrat_gz = os.path.join(wit_dir, stem + ".lrat.gz")
            assert os.path.exists(lrat_gz), f"Missing {lrat_gz}"
            cnf_raw = os.path.join(tmp, stem + ".cnf")
            lrat_raw = os.path.join(tmp, stem + ".lrat")
            with gzip.open(cnf_gz, "rb") as fi, open(cnf_raw, "wb") as fo:
                shutil.copyfileobj(fi, fo)
            with gzip.open(lrat_gz, "rb") as fi, open(lrat_raw, "wb") as fo:
                shutil.copyfileobj(fi, fo)

            ok, diag = run_lrat_check(checker_bin, cnf_raw, lrat_raw)
            assert ok, f"Positive witness FAILED lrat-check: {stem} ({diag})"
            pos_results.append({
                "witness": stem,
                "cnf_bytes": os.path.getsize(cnf_raw),
                "lrat_bytes": os.path.getsize(lrat_raw),
                "cnf_sha256": sha256_file(cnf_raw),
                "lrat_sha256": sha256_file(lrat_raw),
                "lrat_check_verified": True,
                "diag": diag,
            })
            if tamper_target is None or os.path.getsize(lrat_raw) < os.path.getsize(tamper_target[1]):
                tamper_target = (cnf_raw, lrat_raw, stem)

        # Run 7 hostile tamper mutations on the smallest positive witness (keeps tamper suite < 1s)
        base_cnf, base_lrat, base_stem = tamper_target
        with open(base_cnf, "r", encoding="utf-8") as fp:
            cnf_lines = fp.read().splitlines(keepends=True)
        with open(base_lrat, "r", encoding="utf-8") as fp:
            lrat_lines = fp.read().splitlines(keepends=True)
        assert len(lrat_lines) >= 2 and len(cnf_lines) >= 3

        tampers = {}

        # T1: Drop final empty-clause derivation line
        t1_lrat = os.path.join(tmp, "t1.lrat")
        with open(t1_lrat, "w", encoding="utf-8") as fp:
            fp.writelines(lrat_lines[:-1])
        ok, diag = run_lrat_check(checker_bin, base_cnf, t1_lrat)
        assert not ok, "T1_lrat_drop_final_empty_clause unexpectedly passed!"
        tampers["T1_lrat_drop_final_empty_clause"] = {"rejected": True, "diag": diag}

        # T2: Corrupt hint ID in final derivation line (increment first hint ID by 1)
        t2_lrat = os.path.join(tmp, "t2.lrat")
        last_toks = lrat_lines[-1].split()
        # Format: <id> 0 <hint1> <hint2> ... 0
        z_idx = last_toks.index("0")
        if z_idx + 1 < len(last_toks) - 1:
            last_toks[z_idx + 1] = str(int(last_toks[z_idx + 1]) + 1)
        with open(t2_lrat, "w", encoding="utf-8") as fp:
            fp.writelines(lrat_lines[:-1] + [" ".join(last_toks) + "\n"])
        ok, diag = run_lrat_check(checker_bin, base_cnf, t2_lrat)
        assert not ok, "T2_lrat_corrupt_hint_id unexpectedly passed!"
        tampers["T2_lrat_corrupt_hint_id"] = {"rejected": True, "diag": diag}

        # T3: Truncate LRAT proof at 50%
        t3_lrat = os.path.join(tmp, "t3.lrat")
        with open(t3_lrat, "w", encoding="utf-8") as fp:
            fp.writelines(lrat_lines[: max(1, len(lrat_lines) // 2)])
        ok, diag = run_lrat_check(checker_bin, base_cnf, t3_lrat)
        assert not ok, "T3_lrat_truncate_half unexpectedly passed!"
        tampers["T3_lrat_truncate_half"] = {"rejected": True, "diag": diag}

        # T4: Delete unit clause #1 from CNF (shifting header count by -1)
        t4_cnf = os.path.join(tmp, "t4.cnf")
        hdr = cnf_lines[0].split()
        hdr[3] = str(int(hdr[3]) - 1)
        with open(t4_cnf, "w", encoding="utf-8") as fp:
            fp.writelines([" ".join(hdr) + "\n"] + cnf_lines[2:])
        ok, diag = run_lrat_check(checker_bin, t4_cnf, base_lrat)
        assert not ok, "T4_cnf_drop_unit_clause unexpectedly passed!"
        tampers["T4_cnf_drop_unit_clause"] = {"rejected": True, "diag": diag}

        # T5: Flip sign of literal in clause #1 of CNF
        t5_cnf = os.path.join(tmp, "t5.cnf")
        c1_toks = cnf_lines[1].split()
        c1_toks[0] = str(-int(c1_toks[0]))
        with open(t5_cnf, "w", encoding="utf-8") as fp:
            fp.writelines([cnf_lines[0], " ".join(c1_toks) + "\n"] + cnf_lines[2:])
        ok, diag = run_lrat_check(checker_bin, t5_cnf, base_lrat)
        assert not ok, "T5_cnf_flip_literal_sign unexpectedly passed!"
        tampers["T5_cnf_flip_literal_sign"] = {"rejected": True, "diag": diag}

        # T6: Bogus empty clause with invalid hints `1 2` (directly rejected by lrat-check EXIT 1)
        t6_lrat = os.path.join(tmp, "t6.lrat")
        ncls = int(cnf_lines[0].split()[3])
        with open(t6_lrat, "w", encoding="utf-8") as fp:
            fp.write(f"{ncls + 1} 0 1 2 0\n")
        ok, diag = run_lrat_check(checker_bin, base_cnf, t6_lrat)
        assert not ok, "T6_lrat_bogus_empty_hints unexpectedly passed!"
        tampers["T6_lrat_bogus_empty_hints"] = {"rejected": True, "diag": diag}

        # T7: Unhinted empty clause `id 0 0` (rejected by strict RUP hint-chain guard)
        t7_lrat = os.path.join(tmp, "t7.lrat")
        with open(t7_lrat, "w", encoding="utf-8") as fp:
            fp.write(f"{ncls + 1} 0 0\n")
        ok, diag = run_lrat_check(checker_bin, base_cnf, t7_lrat)
        assert not ok, "T7_lrat_unhinted_empty unexpectedly passed!"
        tampers["T7_lrat_unhinted_empty"] = {"rejected": True, "diag": diag}

    report = {
        "positive_witnesses_verified": len(pos_results),
        "positive_witnesses": pos_results,
        "tamper_base_witness": base_stem,
        "tamper_controls_rejected": len(tampers),
        "tamper_details": tampers,
    }
    if out_json:
        with open(out_json, "w") as fp:
            json.dump(report, fp, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
