# Complete Degree-19 Transitive Elimination, External `lrat-check` & Lean 4.35.0 Archive for `C_37a` (`v3.0.0`)

Complete degree-19 transitive elimination (`8/8` transitive permutation groups at `(n, d) = (19, 6)`), degree-14 transitive elimination (`7/7` transitive groups at `(14, 5)`), degree-24 primitive elimination (`2/2` primitive groups at `(24, 7)`), and exact unsymmetrized 9-bit degree-4 `Z_2` sharpness (`B_4 = 9`) for the Boolean degree-sensitivity exponent `C_37a`.

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Preprint PDF:** [`C37a Complete Degree 19 Transitive Elimination and Lean 4 v3.pdf`](C37a%20Complete%20Degree%2019%20Transitive%20Elimination%20and%20Lean%204%20v3.pdf)
- **Companion Zenodo Archive:** Concept DOI [`10.5281/zenodo.25226537`](https://doi.org/10.5281/zenodo.25226537) (`v3.0.0` supersedes `v2.0.0` [`10.5281/zenodo.25313935`](https://doi.org/10.5281/zenodo.25313935))
- **Prior Work Credited:** `teorth/optimizationproblems` PR `#816` (`exusiaiwei`: `13 <= B_5 <= 14`, `B_6 <= 20`, `B_7 <= 28`, `B_8 <= 36`, `B_9 <= 46`)
- **License:** Apache-2.0 (code & Lean formalization); CC-BY-4.0 (manuscript & verification archive)

## Summary of Certified Results (`v3.0.0`)

| Component | Scope | Verification |
|---|---|---|
| **Lean 4.35.0 (`lean/R4C37a/`)** | `34/34` audited theorems (zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) | `lake build` + `AuditAxioms.lean` |
| **Degree-19 `C_19` / `D_19` (`deg19_c19_lrat/`)** | Completes all `8/8` transitive groups at `(19, 6)` | Zero-float Stages 0–2 (`x86_64 ≡ aarch64`) + `72,311 / 72,311` standalone DIMACS+LRAT UNSAT proofs verified by unmodified `lrat-check` (`886.15 GiB` ASCII LRAT, `0` failures) + `7/7` hostile tamper rejections |
| **Degree-19 `C_19 ⋊ C_3` & `B_4` (`deg19_order57_and_b4/`)** | Order-57 transitive elimination & exact `B_4 = 9` | Pure-stdlib zero-float Farkas/certificate verifier (`2649ed26...`) |
| **Degree-14 Transitive (`deg14_transitive/`)** | All `7/7` transitive groups at `(14, 5)` | Pure-stdlib zero-float Farkas verifier (`1a1d3586...`) + Lean 4 kernel checks |
| **Degree-24 Primitive & `AGL(1,19)` (`deg24_prim_deg19_agl18/`)** | `PSL(2,23)`, `M_24` at `(24, 7)`, `AGL(1,19)` at `(19, 6)`, unsymmetrized `Z_2` `H_9` sharpness | Pure-stdlib zero-float verifier (`e81d1f03...`) |

## Quick Reproduction

```bash
# 1. Zero-float Python verifiers (all preserved v2.0.0 + new v3.0.0 Stages 0-2)
(cd deg14_transitive && python3 -I -B -W error verify_deg14_transitive.py)
(cd deg24_prim_deg19_agl18 && python3 -I -B -W error verify_c37a_deg24_deg19_and_z2.py)
(cd deg19_order57_and_b4 && python3 -I -B -W error verify_deg19_order57_and_deg4_n10.py)
(cd deg19_c19_lrat && python3 -I -B -W error verify_c19_stages012.py)

# 2. Standalone zero-Mathlib Lean 4.35.0 formalization (34 theorems)
(cd lean && lake build && lake env lean AuditAxioms.lean | diff -u - LEAN_AXIOMS.txt)
```

### Curated Compressed LRAT Witnesses & Tamper Suite (`v3.0.0` Release Asset)

To keep `git clone` fast (~23 MB), the 7 curated compressed `.cnf.gz` / `.lrat.gz` witnesses (`~271 MB`) and complete `v3.0.0` verification zip (`284 MB`) are attached to the [`v3.0.0` GitHub Release](https://github.com/mrsoarer-rgb/c37a-deg19-transitive-lean4/releases/tag/v3.0.0) (and mirrored on Zenodo). After downloading and extracting `curated_witnesses/` into `deg19_c19_lrat/`:

```bash
(cd deg19_c19_lrat && gcc -O3 lrat-check.c -o lrat-check && python3 -I -B -W error verify_lrat_tamper_suite.py ./lrat-check ./curated_witnesses)
```
