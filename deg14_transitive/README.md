# Standalone Verification Bundle: Degree-14 Transitive Elimination for Degree-5 Boolean Sensitivity

Self-contained, zero-dependency, pure-integer verification package certifying that **no transitive degree-5 Boolean function $f : \{0,1\}^{14} \to \{0,1\}$ satisfies $f(0) = 0$ and $f(e_i) = 1$ for all $1 \le i \le 14$** (covering all 63 conjugacy classes of transitive permutation groups of degree 14).

## Contents

- `data/` — all 7 minimal transitive permutation group generator files (`*.txt`), corresponding degree-5 Möbius + GCD-tightened linear systems (`*.opb`, `5,647` constraints total), and exact integer Farkas binary branch-and-bound certificates (`*.cert.json`, `26` leaves across the 6 non-isomorphic minimal classes; `32` leaves including explicit dual `m14_c2_3_c7_dual`).
- `verify_deg14_transitive.py` — standalone Python 3.10+ pure-integer verifier (zero floats, zero third-party packages). Independently rebuilds all 7 groups, all weight 2..5 orbits, and all weight 6..14 Möbius + GCD equations from `data/*.txt` alone, checks every OPB row and every Farkas leaf, checks $S_{14}$-conjugacy of the order-56 pair, runs the Kushilevitz $(n=6, d=3)$ positive control (`44/44` rows), and rejects `5/5` hostile tamper controls.
- `Proof Note.md` — complete self-contained group-theoretic reduction (Part 1) and exact integer Farkas certificate summary (Part 2).
- `Manifest SHA256.json` — SHA-256 digests of every file and verified `x86_64-linux` $\equiv$ `aarch64-linux` canonical replay receipts.

## Quick Reproduction (`< 2 s`, zero dependencies)

```bash
python3 -B verify_deg14_transitive.py
```

Expected canonical SHA-256: `1a1d3586eaad4b7c078a2adbc3efba755b75db498a6775d03265e4eafe9b112b` (`ALL_DEG14_TRANSITIVE_CERTIFIED: true`, `total_opb_rows_all7: 5647`, `total_leaves_6_non_iso: 26`, `total_leaves_all7: 32`).
