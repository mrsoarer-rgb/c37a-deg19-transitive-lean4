# Standalone Verification Bundle: Complete Degree-19 Transitive Elimination (`C_19` at `(19, 6)`)

Eliminates all 8/8 transitive permutation groups of degree 19 at `(n, d) = (19, 6)` by eliminating the cyclic shift group `C_19` (order 19).

## Contents
- `verify_c19_stages012.py` — Zero-float pure-stdlib Python 3 verifier for Stage 0 (Krawtchouk profile uniqueness), Stage 1 (Odd Walsh Vanishing -> antipodality), Stage 2 (`|P| = 0` Bron–Kerbosch max clique 15), plus 5/5 hostile tamper controls (verified bit-for-bit identical across `x86_64` and `aarch64` Linux).
- `c37a_c19_lrat_replay.cpp` — Standalone C++17 DIMACS+LRAT generator/verifier linking CaDiCaL 2.1.3 (`libcadical.a`) and invoking Marijn Heule's external `lrat-check` binary across all `|P| in {1, 2, 3}` instances.
- `lrat-check.c` — Unmodified MIT-licensed `lrat-check` source (Marijn Heule, CMU).
- `verify_lrat_tamper_suite.py` — Verifies all curated `.cnf.gz`/`.lrat.gz` witnesses via external `lrat-check` and asserts 7/7 hostile CNF/LRAT tamper rejections.
- `curated_witnesses/` — Real compressed `.cnf.gz` + `.lrat.gz` certificates from every SAT stage (`P1_17_20`, `P1_16_BLOCKED_EXHAUSTIVE`, `P2_NONSI`, `P2_SI_TWOWAY`, `P3`) for instant out-of-the-box `lrat-check` verification.
- `c19_lrat_receipts_complete.jsonl.gz` — Complete SHA-256 ledger of all `72,311` externally `lrat-check`-verified proofs (`886.15 GiB` ASCII LRAT, `0` failures).
- `c19_lrat_summary.json`, `c19_stages012_receipt.json`, `c19_lrat_tamper_receipt.json`, `Proof Note.md`.
