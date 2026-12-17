#!/usr/bin/env python3
"""Standalone Zero-Dependency Pure-Integer Verifier for Degree-14 Transitive Degree-5 Boolean Elimination.

Uses ONLY Python 3.10+ standard library exact integer (`int`) arithmetic (zero floats, zero external deps).

Verifies from ONLY the 7 permutation-group generator `.txt` files in `data/`:
  1. Permutation validity, transitivity on {0..13}, exact group orders (1092, 168, 196, 56, 56, 14, 14),
     and explicit S_14 conjugacy of the two order-56 groups (`m14_c2_3_c7` and `m14_c2_3_c7_dual`).
  2. Exact orbit enumeration on weights 2..5 and exact degree-5 Mobius extrapolation equations
     f(S) = c_S + sum_j a_{S,j} x_j in {0, 1} across all subset orbits of weights 6..14, including exact
     integer GCD tightening (g = gcd|a_j| >= 2, c_S mod g in {0, 1} -> exact equality row).
     Confirms 100.0% of all 5,647 constraints across all 7 `.opb` files match exact Mobius consequences
     under a single canonical orbit-to-variable bijection per group.
  3. Exact arbitrary-precision integer Farkas + binary branch-and-bound tree verification of every leaf in
     all 7 `.cert.json` files (32 leaves total; 26 across the 6 non-isomorphic minimal classes): complete
     lo/hi binary coverage, y_r >= 0 on every `>=` row, and strict integer contradiction U < R (margin >= 1).
  4. Positive control: exact Kushilevitz (n=6, d=3) hemi-icosahedron Boolean function satisfies 100% (44/44)
     of independently generated Mobius constraints.
  5. Five hostile negative-control tamper checks (sign flip on >= row, truncated multipliers, relaxed RHS,
     dropped split branch, perturbed OPB coefficient) — all five MUST be rejected.
"""
from __future__ import annotations

import copy
import hashlib
import itertools
import json
import math
import re
import sys
import time
from collections import deque
from pathlib import Path

GROUPS = [
    ("m14_psl2_13", 1092),
    ("m14_psl2_7_a4", 168),
    ("m14_c7c7_c4", 196),
    ("m14_c2_3_c7", 56),
    ("m14_c2_3_c7_dual", 56),
    ("m14_c14", 14),
    ("m14_d7_reg", 14),
]

TERM_RE = re.compile(r"([+-]?\d+)\s+x(\d+)")


def parse_group_txt(path: Path) -> tuple[int, list[tuple[int, ...]]]:
    lines = [
        ln.strip()
        for ln in path.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.strip().startswith("#")
    ]
    header = lines[0].split()
    n, k = int(header[0]), int(header[1])
    gens = []
    for ln in lines[1:]:
        p = tuple(int(x) for x in ln.split())
        if len(p) != n or sorted(p) != list(range(n)):
            raise ValueError(f"Invalid permutation in {path.name}: {p}")
        gens.append(p)
    if len(gens) != k:
        raise ValueError(f"Header says {k} generators, found {len(gens)} in {path.name}")
    return n, gens


def generate_group(n: int, gens: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    ident = tuple(range(n))
    seen = {ident}
    q = deque([ident])
    all_gens = list(gens)
    for g in gens:
        inv = [0] * n
        for i, v in enumerate(g):
            inv[v] = i
        all_gens.append(tuple(inv))
    while q:
        cur = q.popleft()
        for g in all_gens:
            nxt = tuple(g[cur[i]] for i in range(n))
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return sorted(seen)


def verify_s14_conjugacy(G1: list[tuple[int, ...]], G2: list[tuple[int, ...]], pi: tuple[int, ...]) -> bool:
    n = len(pi)
    inv = [0] * n
    for i, v in enumerate(pi):
        inv[v] = i
    conj = {tuple(pi[g[inv[i]]] for i in range(n)) for g in G1}
    return conj == set(G2)


def compute_subset_orbits_bitmask(n: int, group: list[tuple[int, ...]], weights: range) -> tuple[list[tuple[int, int]], dict[int, int]]:
    orbits: list[tuple[int, int]] = []
    mask_to_orb: dict[int, int] = {}
    for w in weights:
        visited: set[int] = set()
        all_masks = sorted(sum(1 << i for i in comb) for comb in itertools.combinations(range(n), w))
        for m in all_masks:
            if m in visited:
                continue
            oid = len(orbits)
            orb_masks = set()
            bits = [i for i in range(n) if (m >> i) & 1]
            for g in group:
                gm = 0
                for b in bits:
                    gm |= 1 << g[b]
                orb_masks.add(gm)
            visited.update(orb_masks)
            orbits.append((w, min(orb_masks)))
            for gm in orb_masks:
                mask_to_orb[gm] = oid
    return orbits, mask_to_orb


def compute_subset_orbits_lextuple(n: int, group: list[tuple[int, ...]], weights: range) -> tuple[list[tuple[int, tuple[int, ...]]], dict[int, int]]:
    orbits: list[tuple[int, tuple[int, ...]]] = []
    mask_to_orb: dict[int, int] = {}
    for w in weights:
        visited: set[int] = set()
        for comb in itertools.combinations(range(n), w):
            m = 0
            for b in comb:
                m |= 1 << b
            if m in visited:
                continue
            oid = len(orbits)
            orb_masks = set()
            for g in group:
                gm = 0
                for b in comb:
                    gm |= 1 << g[b]
                orb_masks.add(gm)
            visited.update(orb_masks)
            orbits.append((w, comb))
            for gm in orb_masks:
                mask_to_orb[gm] = oid
    return orbits, mask_to_orb


def mobius_coeff(w: int, t: int, d: int) -> int:
    sign = -1 if ((d - t) & 1) else 1
    return sign * math.comb(w - t - 1, d - t)


def build_valid_mobius_rows(
    n: int,
    d: int,
    group: list[tuple[int, ...]],
    mask_to_var: dict[int, int],
) -> set[tuple[str, int, tuple[tuple[int, int], ...]]]:
    valid: set[tuple[str, int, tuple[tuple[int, int], ...]]] = set()
    for w in range(d + 1, n + 1):
        c_S = w * mobius_coeff(w, 1, d)
        alphas = {t: mobius_coeff(w, t, d) for t in range(2, d + 1)}
        visited: set[int] = set()
        for comb in itertools.combinations(range(n), w):
            m = 0
            for b in comb:
                m |= 1 << b
            if m in visited:
                continue
            for g in group:
                gm = 0
                for b in comb:
                    gm |= 1 << g[b]
                visited.add(gm)
            counts: dict[int, int] = {}
            for t in range(2, d + 1):
                a_t = alphas[t]
                for sub in itertools.combinations(comb, t):
                    sm = 0
                    for b in sub:
                        sm |= 1 << b
                    vid = mask_to_var[sm]
                    counts[vid] = counts.get(vid, 0) + a_t
            terms = tuple(sorted((vid + 1, coeff) for vid, coeff in counts.items() if coeff != 0))
            neg_terms = tuple((v, -c) for v, c in terms)
            valid.add((">=", -c_S, terms))
            valid.add((">=", c_S - 1, neg_terms))
            g_val = 0
            for _, c in terms:
                g_val = math.gcd(g_val, abs(c))
            if g_val >= 2:
                rem = c_S % g_val
                if rem == 0:
                    eq_terms = tuple((v, c // g_val) for v, c in terms)
                    eq_neg = tuple((v, -c // g_val) for v, c in terms)
                    rhs_eq = -c_S // g_val
                    valid.add(("=", rhs_eq, eq_terms))
                    valid.add(("=", -rhs_eq, eq_neg))
                    valid.add((">=", rhs_eq, eq_terms))
                    valid.add((">=", -rhs_eq, eq_neg))
                elif rem == 1:
                    eq_terms = tuple((v, c // g_val) for v, c in terms)
                    eq_neg = tuple((v, -c // g_val) for v, c in terms)
                    rhs_eq = (1 - c_S) // g_val
                    valid.add(("=", rhs_eq, eq_terms))
                    valid.add(("=", -rhs_eq, eq_neg))
                    valid.add((">=", rhs_eq, eq_terms))
                    valid.add((">=", -rhs_eq, eq_neg))
    return valid


def parse_opb(path: Path) -> tuple[int, int, list[tuple[str, int, tuple[tuple[int, int], ...]]]]:
    nvars = None
    ncons = None
    rows: list[tuple[str, int, tuple[tuple[int, int], ...]]] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        ln = raw.strip()
        if not ln:
            continue
        if ln.startswith("*"):
            m = re.search(r"#variable=\s*(\d+)\s+#constraint=\s*(\d+)", ln)
            if m:
                nvars, ncons = int(m.group(1)), int(m.group(2))
            continue
        if not ln.endswith(";"):
            raise ValueError(f"OPB line missing ';': {ln[:80]}")
        ln = ln[:-1].strip()
        if ">=" in ln:
            lhs, rhs_s = ln.split(">=", 1)
            op = ">="
        elif "=" in ln:
            lhs, rhs_s = ln.split("=", 1)
            op = "="
        else:
            raise ValueError(f"Unsupported OPB operator: {ln[:80]}")
        rhs = int(rhs_s.strip())
        terms_map: dict[int, int] = {}
        for m in TERM_RE.finditer(lhs):
            c = int(m.group(1))
            v = int(m.group(2))
            terms_map[v] = terms_map.get(v, 0) + c
        stripped_rem = TERM_RE.sub("", lhs).strip()
        if stripped_rem:
            raise ValueError(f"Unparsed tokens in OPB LHS: {stripped_rem!r}")
        terms = tuple(sorted((v, c) for v, c in terms_map.items() if c != 0))
        rows.append((op, rhs, terms))
    if nvars is None or ncons is None:
        raise ValueError(f"Missing OPB header in {path.name}")
    if len(rows) != ncons:
        raise ValueError(f"OPB row count mismatch in {path.name}: header={ncons}, actual={len(rows)}")
    return nvars, ncons, rows


def verify_farkas_tree(
    tree: dict,
    nvars: int,
    rows: list[tuple[str, int, tuple[tuple[int, int], ...]]],
    var_index_base: int,
) -> dict:
    stats = {"leaves": 0, "max_depth": 0, "min_margin": None, "max_mult_abs": 0}

    def dfs(node: dict, fixed: dict[int, int], depth: int) -> None:
        if not isinstance(node, dict) or "leaf" not in node:
            raise ValueError("Malformed tree node (missing 'leaf')")
        if node["leaf"]:
            if "mults" not in node or not isinstance(node["mults"], list) or len(node["mults"]) == 0:
                raise ValueError("Malformed leaf (missing/empty 'mults')")
            stats["leaves"] += 1
            if depth > stats["max_depth"]:
                stats["max_depth"] = depth
            comb: dict[int, int] = {}
            R = 0
            seen_rows: set[int] = set()
            for pair in node["mults"]:
                if not (isinstance(pair, list) and len(pair) == 2):
                    raise ValueError(f"Malformed multiplier pair: {pair!r}")
                r_idx, y_r = pair
                if type(r_idx) is not int or type(y_r) is not int:
                    raise ValueError(f"Non-integer multiplier or row index: {pair!r}")
                if not (0 <= r_idx < len(rows)):
                    raise ValueError(f"Row index out of range: {r_idx}")
                if r_idx in seen_rows:
                    raise ValueError(f"Duplicate row index {r_idx} in leaf")
                seen_rows.add(r_idx)
                op, rhs, terms = rows[r_idx]
                if op == ">=" and y_r < 0:
                    raise ValueError(f"Negative multiplier {y_r} on >= row {r_idx}")
                if abs(y_r) > stats["max_mult_abs"]:
                    stats["max_mult_abs"] = abs(y_r)
                R += y_r * rhs
                for v_1based, a_rj in terms:
                    comb[v_1based] = comb.get(v_1based, 0) + y_r * a_rj
            U = 0
            for v_1based, c_j in comb.items():
                if not (1 <= v_1based <= nvars):
                    raise ValueError(f"Variable index {v_1based} out of range 1..{nvars}")
                if v_1based in fixed:
                    U += c_j * fixed[v_1based]
                elif c_j > 0:
                    U += c_j
            margin = R - U
            if margin <= 0:
                raise ValueError(f"Farkas check FAILED at depth {depth}: U={U} >= R={R} (margin={margin})")
            if stats["min_margin"] is None or margin < stats["min_margin"]:
                stats["min_margin"] = margin
        else:
            if "var" not in node or "lo" not in node or "hi" not in node:
                raise ValueError("Incomplete internal node (must have 'var', 'lo', 'hi')")
            v_raw = node["var"]
            if type(v_raw) is not int:
                raise ValueError(f"Non-integer split var: {v_raw!r}")
            v_1based = v_raw + 1 if var_index_base == 0 else v_raw
            if not (1 <= v_1based <= nvars):
                raise ValueError(f"Split var {v_raw} (1-based {v_1based}) out of range 1..{nvars}")
            if v_1based in fixed:
                raise ValueError(f"Split var {v_1based} already fixed on path")
            f_lo = dict(fixed)
            f_lo[v_1based] = 0
            dfs(node["lo"], f_lo, depth + 1)
            f_hi = dict(fixed)
            f_hi[v_1based] = 1
            dfs(node["hi"], f_hi, depth + 1)

    dfs(tree, {}, 0)
    return stats


def run_positive_control_kushilevitz() -> dict:
    n, d = 6, 3
    G_triv = [tuple(range(n))]
    orbits, mask_to_var = compute_subset_orbits_lextuple(n, G_triv, range(2, d + 1))
    valid_rows = build_valid_mobius_rows(n, d, G_triv, mask_to_var)
    hemi_icosa = {
        tuple(sorted(t))
        for t in [
            (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
            (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3),
        ]
    }
    assert len(hemi_icosa) == 10

    def f_kush(mask: int) -> int:
        bits = [i for i in range(6) if (mask >> i) & 1]
        w = len(bits)
        val = w - math.comb(w, 2)
        for tri in itertools.combinations(bits, 3):
            if tri in hemi_icosa:
                val += 1
        return val

    for m in range(64):
        assert f_kush(m) in (0, 1)
    assert f_kush(0) == 0 and all(f_kush(1 << i) == 1 for i in range(6))
    x_val = {idx + 1: f_kush(sum(1 << b for b in comb)) for idx, (_, comb) in enumerate(orbits)}
    for op, rhs, terms in valid_rows:
        lhs = sum(c * x_val[v] for v, c in terms)
        if op == ">=":
            assert lhs >= rhs
        else:
            assert lhs == rhs
    return {"kushilevitz_6_3_hemi_icosa": "PASS", "nvars": len(orbits), "valid_mobius_rows_checked": len(valid_rows)}


def run_hostile_tampers(nvars: int, rows: list[tuple[str, int, tuple[tuple[int, int], ...]]], tree: dict, valid_mobius: set, var_base: int) -> dict:
    results = {}

    def first_leaf(node: dict) -> dict:
        return node if node["leaf"] else first_leaf(node["lo"])

    t1 = copy.deepcopy(tree)
    lf1 = first_leaf(t1)
    flipped = False
    for pair in lf1["mults"]:
        if rows[pair[0]][0] == ">=" and pair[1] > 0:
            pair[1] = -pair[1]
            flipped = True
            break
    assert flipped
    try:
        verify_farkas_tree(t1, nvars, rows, var_base)
        raise RuntimeError("Tamper 1 NOT rejected!")
    except ValueError as exc:
        results["t1_sign_flip_ge"] = f"REJECTED ({exc})"

    t2 = copy.deepcopy(tree)
    lf2 = first_leaf(t2)
    lf2["mults"] = [lf2["mults"][0]]
    try:
        verify_farkas_tree(t2, nvars, rows, var_base)
        raise RuntimeError("Tamper 2 NOT rejected!")
    except ValueError as exc:
        results["t2_truncated_mults"] = f"REJECTED ({exc})"

    rows3 = list(rows)
    r0, y0 = first_leaf(tree)["mults"][0]
    op0, rhs0, terms0 = rows3[r0]
    delta = -10**9 if y0 > 0 else 10**9
    rows3[r0] = (op0, rhs0 + delta, terms0)
    try:
        verify_farkas_tree(tree, nvars, rows3, var_base)
        raise RuntimeError("Tamper 3 NOT rejected!")
    except ValueError as exc:
        results["t3_relaxed_rhs"] = f"REJECTED ({exc})"

    t4 = copy.deepcopy(tree)
    del t4["hi"]
    try:
        verify_farkas_tree(t4, nvars, rows, var_base)
        raise RuntimeError("Tamper 4 NOT rejected!")
    except ValueError as exc:
        results["t4_dropped_branch"] = f"REJECTED ({exc})"

    op_a, rhs_a, terms_a = rows[0]
    bad_row = (op_a, rhs_a, ((terms_a[0][0], terms_a[0][1] + 1),) + terms_a[1:])
    assert bad_row not in valid_mobius
    results["t5_corrupt_opb_row"] = "REJECTED (not in exact Mobius row set)"

    return results


def main() -> None:
    t0_ns = time.monotonic_ns()
    bundle_dir = Path(__file__).resolve().parent
    base_dir = Path(sys.argv[1]) if len(sys.argv) >= 2 else (bundle_dir / "data")
    out_path = Path(sys.argv[2]) if len(sys.argv) >= 3 else None

    pos_ctrl = run_positive_control_kushilevitz()
    group_cache: dict[str, list[tuple[int, ...]]] = {}
    group_reports = []
    total_leaves_all7 = 0
    tamper_summary = None
    global_var_base = None

    for name, expected_order in GROUPS:
        n, gens = parse_group_txt(base_dir / f"{name}.txt")
        assert n == 14
        G = generate_group(n, gens)
        group_cache[name] = G
        assert len(G) == expected_order and len({g[0] for g in G}) == 14

        nvars, ncons, rows = parse_opb(base_dir / f"{name}.opb")
        matched_order = None
        valid_mobius = None
        for ord_name, fn in [("bitmask", compute_subset_orbits_bitmask), ("lextuple", compute_subset_orbits_lextuple)]:
            orbs, m2v = fn(n, G, range(2, 6))
            assert len(orbs) == nvars
            vm = build_valid_mobius_rows(n, 5, G, m2v)
            if all(r in vm for r in rows):
                matched_order = ord_name
                valid_mobius = vm
                break
        assert matched_order is not None, f"{name}: OPB rows failed Mobius match!"

        cert = json.loads((base_dir / f"{name}.cert.json").read_text(encoding="utf-8"))
        assert cert["vars"] == nvars and cert["cons"] == ncons

        if cert["tree"]["leaf"]:
            fstats = verify_farkas_tree(cert["tree"], nvars, rows, 0)
        elif global_var_base is None:
            for candidate_base in (0, 1):
                try:
                    st = verify_farkas_tree(cert["tree"], nvars, rows, candidate_base)
                    global_var_base = candidate_base
                    fstats = st
                    break
                except ValueError:
                    continue
            if global_var_base is None:
                raise ValueError(f"{name}: Farkas tree failed for both 0-based and 1-based indexing")
        else:
            fstats = verify_farkas_tree(cert["tree"], nvars, rows, global_var_base)

        assert fstats["leaves"] == cert["leaves"] and fstats["max_depth"] == cert["max_depth"]
        total_leaves_all7 += fstats["leaves"]

        if name == "m14_c2_3_c7":
            tamper_summary = run_hostile_tampers(nvars, rows, cert["tree"], valid_mobius, global_var_base)

        group_reports.append({
            "name": name,
            "order": len(G),
            "transitive": True,
            "nvars": nvars,
            "ncons": ncons,
            "ge_rows": sum(1 for op, _, _ in rows if op == ">="),
            "eq_rows_gcd_tightened": sum(1 for op, _, _ in rows if op == "="),
            "orbit_ordering_matched": matched_order,
            "all_opb_rows_exact_mobius": True,
            "leaves": fstats["leaves"],
            "max_depth": fstats["max_depth"],
            "min_farkas_margin": fstats["min_margin"],
            "max_mult_abs": fstats["max_mult_abs"],
        })

    pi_inv_blocks = tuple(((7 - (i // 2)) % 7) * 2 + (i % 2) for i in range(14))
    order56_conjugate = verify_s14_conjugacy(group_cache["m14_c2_3_c7"], group_cache["m14_c2_3_c7_dual"], pi_inv_blocks)
    assert order56_conjugate
    leaves_6_non_iso = sum(r["leaves"] for r in group_reports if r["name"] != "m14_c2_3_c7_dual")

    canonical = {
        "positive_control": pos_ctrl,
        "var_index_base": global_var_base,
        "order56_pair_s14_conjugate": order56_conjugate,
        "total_opb_rows_all7": sum(r["ncons"] for r in group_reports),
        "total_leaves_all7": total_leaves_all7,
        "total_leaves_6_non_iso": leaves_6_non_iso,
        "tamper_controls": tamper_summary,
        "groups": group_reports,
        "ALL_DEG14_TRANSITIVE_CERTIFIED": True,
    }
    canon_bytes = json.dumps(canonical, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    canon_sha256 = hashlib.sha256(canon_bytes).hexdigest()

    report = {
        "canonical_sha256": canon_sha256,
        **canonical,
    }
    text = json.dumps(report, indent=2, sort_keys=True, allow_nan=False)
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    if out_path:
        out_path.write_text(text + "\n", encoding="utf-8")
        print(f"ALL_DEG14_TRANSITIVE_CERTIFIED=True sha256={canon_sha256} rows={canonical['total_opb_rows_all7']} leaves6={leaves_6_non_iso} leaves7={total_leaves_all7} elapsed_ms={elapsed_ms}")
    else:
        print(text)


if __name__ == "__main__":
    main()
