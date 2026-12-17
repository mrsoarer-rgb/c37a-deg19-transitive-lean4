# Standalone Verification Bundle: Degree-24 Primitive ($d = 7$), Degree-19 Maximal-Transitive ($d = 6$), and Unsymmetrized $9$-Bit ($d = 4$) Degree–Sensitivity Obstructions

Self-contained, zero-dependency, pure-integer verification package certifying three degree–sensitivity obstruction theorems:
- **Theorem 1 (Degree-24 Primitive Elimination at Degree $7$):** Eliminates all `5/5` primitive permutation groups of degree $24$ ($\operatorname{PSL}(2,23)$, $\operatorname{PGL}(2,23)$, $M_{24}$, $A_{24}$, $S_{24}$) at the minimal beat-Kushilevitz threshold $(24, 7)$ via constructive Golay-$G_{24}$ invariance + `1,432` hockey-stick/GCD constraints + `90`-leaf exact integer Farkas tree.
- **Theorem 2 (Degree-19 Maximal-Transitive Elimination at Degree $6$):** Eliminates all three maximal transitive groups of degree $19$ ($\operatorname{AGL}(1,19)$, $A_{19}$, $S_{19}$) at $(19, 6)$ via exhaustive $32$-case symmetric check + `1,882` constraints + `283`-leaf exact integer Farkas tree.
- **Theorem 3 (Unsymmetrized $9$-Bit Degree-$4$ Sharp Bound $z_2(f) \le 1$):** Proves with zero symmetry assumption that any $9$-bit degree-$\le 4$ Boolean function with $s(f, 0) = 9$ has at most $1$ missing degree-$4$ coordinate pair via two depth-$0$ single-leaf integer LP duals over $[0,1]^{502}$ (`two_disj_pairs`: `297` eqs, `243` nnz; `path_2`: `292` eqs, `258` nnz), plus exact sharpness witness $H_9$.

## Contents

- `data/deg24_primitive_theorem/` — `g24_psl2_23.txt`, `24_7_g24_psl2_23.opb`, `24_7_g24_psl2_23.cert.json`.
- `data/deg19_agl18_theorem/` — `g19_agl1_19_18.txt`, `19_6_g19_agl1_19_18.opb`, `19_6_g19_agl1_19_18.cert.json`.
- `data/deg4_z2_theorem/` — `two_disj_pairs.{opb,cert.json}`, `path_2.{opb,cert.json}`, `h9_sharpness_witness.json`.
- `verify_c37a_deg24_deg19_and_z2.py` — standalone Python 3.10+ pure-integer verifier (zero floats, zero external dependencies; includes `5/5` hostile tamper controls).
- `Proof Note.md` — complete self-contained proof note with explicit scope fences and CFSG/O'Nan–Scott/Burnside attribution.
- `Manifest SHA256.json` — SHA-256 digests of every file and verified `x86_64-linux` $\equiv$ `aarch64-linux` cold replay receipts.

## Quick Reproduction (`< 5 s`, zero dependencies)

```bash
python3 -B verify_c37a_deg24_deg19_and_z2.py
```

Expected canonical SHA-256: `e81d1f03c21acde81e7db38f8d462b1a0f8c73e84177f5842579dc9d43ca3081` (`ALL_C37A_DEG24_DEG19_Z2_CERTIFIED: true`).
