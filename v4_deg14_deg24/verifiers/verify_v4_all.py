#!/usr/bin/env python3
"""All-in-one zero-float pure-stdlib verifier + hostile tamper suite for ALL 30 JSON bundles in C_37a v4.0.0."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import os, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VER  = ROOT / "verifiers"
CERT = ROOT / "certs"
KB   = CERT / "deg24_krawtchouk_exact_bounds.json"

def run(cmd):
    t0 = time.time()
    r = subprocess.run([str(x) for x in cmd], capture_output=True, text=True, check=True)
    return (" ".join(Path(str(x)).name for x in cmd[1:]), time.time() - t0, r.stdout.strip())

if __name__ == "__main__":
    t_all = time.time()
    workers = min(8, os.cpu_count() or 1)
    # 1. Exact rational (24,7) Krawtchouk bounds (14 integer duals + tamper test)
    lbl, dt, out = run([sys.executable, VER / "verify_deg24_krawtchouk_bounds.py", KB])
    print(f">>> {lbl} ({dt:.2f}s)\n{out}", flush=True)

    # 2. Fan out all remaining 29 bundles in parallel (100% pure stdlib, zero floats)
    deg24_kb_files = [
        "deg24_4x6_complete_and_m11_farkas.json",
        "deg24_3x8_t821_and_c2wrc4_farkas.json",
        "deg24_3x8_agl18_s4wrc2_farkas.json",
        "deg24_3x8_psl27_kb_farkas.json",
        "deg24_3x8_t8_6_d16_farkas.json",
        "deg24_3x8_t8_7_c8c2_farkas.json",
        "deg24_3x8_t8_8_qd16_farkas.json",
        "deg24_3x8_t8_9_c2xd8_farkas.json",
        "deg24_3x8_t8_10_4x2_2a_farkas.json",
        "deg24_3x8_t8_11_4x2_2b_farkas.json",
        "deg24_3x8_t8_12_sl23_farkas.json",
        "deg24_3x8_t8_13_c2xa4_farkas.json",
        "deg24_3x8_t8_14_s4_farkas.json",
        "deg24_2x12_prim_and_large_farkas.json",
        "deg24_2x12_min_t162_t166_t246_farkas.json",
        "deg24_2x12_min_t12_34_farkas.json",
        "deg24_2x12_min_t12_40_farkas.json",
        "deg24_2x12_min_t12_46_farkas.json",
        "deg24_2x12_min_t12_47_farkas.json",
    ]
    jobs = [[sys.executable, VER / "verify_deg24_farkas.py", KB, CERT / f] for f in deg24_kb_files]
    for fn in (
        "deg14_subgroups_wave1_farkas.json",
        "deg14_subgroups_wave2_farkas.json",
        "deg14_cycles_wave3_lean_farkas.json",
    ):
        jobs.append([sys.executable, VER / "verify_deg14_subgroups.py", CERT / fn])
    jobs.append([sys.executable, VER / "verify_extra_certs.py", CERT])

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run, cmd) for cmd in jobs]
        for fut in as_completed(futs):
            lbl, dt, out = fut.result()
            print(f">>> {lbl} ({dt:.2f}s)\n{out}", flush=True)

    print(f"\nALL 30/30 C_37a v4.0.0 ZERO-FLOAT CERTIFICATE BUNDLES + TAMPER REJECTIONS PASSED in {time.time()-t_all:.2f}s!")
