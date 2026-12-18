# Zero-Float Farkas Certificates, Exact Krawtchouk Bounds & Standalone Lean 4.35.0 Archive for `C_37a` (`v4.0.0`)

Large-scale zero-float integer Farkas certificates, exact universal Krawtchouk layer bounds, and standalone zero-Mathlib Lean 4.35.0 formalizations across the three primary Boolean degree–sensitivity frontiers beating Kushilevitz's record exponent $\log_3 6 \approx 1.63093$:

- **`v4.0.0` (New in `v4_deg14_deg24/`):** Degree-24 imprimitive wreath eliminations at `(n, d) = (24, 7)` ($\log_7 24 \approx 1.63315$) and degree-14 intransitive / partial-symmetry eliminations at `(n, d) = (14, 5)` ($\log_5 14 \approx 1.63974$), backed by `61` standalone zero-Mathlib Lean 4.35.0 modules (`v4_deg14_deg24/lean_v4/C37aV4/`) and `30` zero-float JSON certificate bundles.
- **`v3.0.0` (Preserved unchanged at root):** Complete `8/8` transitive degree-19 elimination at `(19, 6)` (`72,311 / 72,311` external `lrat-check` UNSAT proofs + `34` zero-`native_decide` Lean 4.35.0 theorems), transitive degree-14 elimination, primitive degree-24 elimination, and exact unsymmetrized 9-bit degree-4 $\mathbb{Z}_2$ sharpness (`B_4 = 9`).

- **Author:** Reid Ryo Kawane (R4 Industries Kauaʻi LLC · ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Preprint PDF (`v4.0.0`):** [`C37a Degree 14 and Degree 24 Structural Eliminations and Lean 4 v4.pdf`](C37a%20Degree%2014%20and%20Degree%2024%20Structural%20Eliminations%20and%20Lean%204%20v4.pdf)
- **Previous Preprint PDF (`v3.0.0`, preserved):** [`C37a Complete Degree 19 Transitive Elimination and Lean 4 v3.pdf`](C37a%20Complete%20Degree%2019%20Transitive%20Elimination%20and%20Lean%204%20v3.pdf)
- **Companion Zenodo Archive:** Concept DOI [`10.5281/zenodo.25226537`](https://doi.org/10.5281/zenodo.25226537) (`v4.0.0` supersedes `v3.0.0` [`10.5281/zenodo.25323371`](https://doi.org/10.5281/zenodo.25323371))
- **Prior Work Credited:** Kushilevitz (1995), Nisan–Szegedy (1994), Chiarelli–Hatami–Saks (2020), Huang (2019), and `teorth/optimizationproblems` PR `#816` (`exusiaiwei`: `13 <= B_5 <= 14`, `B_6 <= 20`, `B_7 <= 28`, `B_8 <= 36`, `B_9 <= 46`)
- **License:** Apache-2.0 (code & Lean formalization); CC-BY-4.0 (manuscript & verification archive)

---

## Headline Certified Results Added in `v4.0.0` (`v4_deg14_deg24/`)

| Frontier / Suite | Certified Coverage | Verification & Lean 4.35.0 Status |
|---|---|---|
| **Exact Universal `(24, 7)` Krawtchouk Layer Bounds** | All `14` nontrivial exact rational layer inequalities ($n_2 \ge 218$, $n_3 \in [630, 1494]$, $n_4 \in [85, 5944]$, $n_5 \le 23739$, $n_6 \le 93518$, $n_7 \in [2418, 301898]$, $n_8 \in [34258, 731829]$, $n_9 \ge 95076$, $n_{10} \ge 127964$, $n_{11} \ge 78769$) | Pure-kernel Lean 4 soundness (`C37aV4.Deg24KrawtchoukBounds.krawtchouk_lower_sound`, `0` `native_decide`) + zero-float `verify_deg24_krawtchouk_bounds.py` (`x86_64` & two independent `aarch64` hosts) + hostile tamper rejection |
| **`(24, 7)` Complete Block-System Wreath Families (`4 / 6`)** | **`12×2` (`1/1`)**, **`8×3` (`2/2`)**, **`6×4` (`5/5`)**, **`4×6` (`16/16`)** — **`24 / 24` transitive top groups** | Zero-float Farkas trees + `7` Lean 4.35.0 modules (`Deg24_S12wrC2`, `S8wrC3`, `S6wrC4`, `S6wrV4`, `S4wrC6`, `S4wrS3`, `S4wrS6`) |
| **`(24, 7)` `3×8` Wreaths ($C_3 \wr H_8 = S_3 \wr H_8$)** | **ALL `45 / 50` non-regular transitive top groups of $S_8$** via all `11 / 11` minimal order-$\ge 16$ subgroups (`T(8,6..14)`, `T(8,21)`, `AGL(1,8)`); only the `5` regular order-8 groups (`C_8, C_4×C_2, C_2^3, D_8, Q_8`) remain open | `15` Lean 4.35.0 modules (`Deg24_C3wr*`) + zero-float `verify_deg24_farkas.py` across `x86_64` and `aarch64` + GAP lattice closure |
| **`(24, 7)` `2×12` Wreaths ($S_2 \wr H_{12}$)** | **ALL `6 / 6` primitive** (`PSL(2,11)` + `M_11`) + **`87 / 301` transitive top groups of $S_{12}$** (`7 / 17` minimal transitive subgroups `T(12, 34, 40, 46, 47, 162, 166, 246)` + nested wreaths) | `16` Lean 4.35.0 modules (`Deg24_S2wr*`) + zero-float `verify_deg24_farkas.py` + `verify_extra_certs.py` + GAP transitive DAG closure |
| **`(14, 5)` Prime Divisors & Conjugacy Classes** | **`13 ∤ |Aut(f)|`** (unique Profile #28, `830` Farkas leaves), **`11 ∤ |Aut(f)|`** (`0`-LP), **`63 / 63` transitive groups** (`(7,7)` witnesses), **`20` zero-float certified $S_{14}$ conjugacy classes** | `Deg14Krawtchouk` (`all_29_profiles_valid` pure kernel), `Deg14_C13_*` (`830` leaves), `Deg14_Cycle*` (`3` modules) + zero-float Python verification across all `30/30` JSON bundles |
| **`(14, 5)` Partial-Symmetry Subgroups** | **`9` Lean 4.35.0 certified intransitive subgroups**, led by **`A_9 × 1^5 = S_9 × 1^5`** (`118` leaves — universal 9-variable symmetry threshold), `C_7 × S_5 × 1^2`, `C_7 × C_5 × 1^2`, `A_4^3 × 1^2`, `(S_5 wr C_2) × 1^4`, `A_5 × A_4^2 × 1`, `A_5 × A_4 × S_3 × S_2`, `(S_3 wr S_4) × 1^2`, `(S_3 wr S_3) × S_5` | `9` Lean 4.35.0 modules + zero-float `verify_deg14_subgroups.py` across `x86_64` and `aarch64` |

### Transparent Axiom Audit (`v4_deg14_deg24/lean_v4/LEAN_AXIOMS.txt`)
- **Pure kernel soundness (`0` `sorry`, `0` `native_decide`, `0` Mathlib):** `C37aV4.Soundness.binary_branch_unsat` uses `[]` (zero axioms); `farkas_leaf_unsat`, `bounded_farkas_leaf_unsat`, `Deg24KrawtchoukBounds.krawtchouk_lower_sound`, and `Deg14Krawtchouk.all_29_profiles_valid` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Certificate replay modules (`54` concrete elimination modules):** Evaluate arbitrary-precision integer Farkas trees via `native_decide` (`Lean.ofReduceBool`), with every single underlying JSON certificate independently re-verified from scratch with **zero floating-point operations** and mandatory hostile tamper rejection via `v4_deg14_deg24/verifiers/verify_v4_all.py`.

## Quick Reproduction (`v4.0.0`)

```bash
# 1. Pure-stdlib zero-float verification + hostile tamper suite across ALL 30/30 JSON bundles (Python 3.9+, 0 third-party deps):
python3 v4_deg14_deg24/verifiers/verify_v4_all.py

# 2. Standalone zero-Mathlib Lean 4.35.0 build (61 modules under C37aV4/ + root, 64 jobs, 0 sorry, 0 downloads):
(cd v4_deg14_deg24/lean_v4 && lake build)
```

---

## Preserved `v3.0.0` Summary & Reproduction (Unchanged)

| Component | Scope | Verification |
|---|---|---|
| **Lean 4.35.0 (`lean/R4C37a/`)** | `34/34` audited theorems (zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) | `lake build` + `AuditAxioms.lean` |
| **Degree-19 `C_19` / `D_19` (`deg19_c19_lrat/`)** | Completes all `8/8` transitive groups at `(19, 6)` | Zero-float Stages 0–2 (`x86_64 ≡ aarch64`) + `72,311 / 72,311` standalone DIMACS+LRAT UNSAT proofs verified by unmodified `lrat-check` (`886.15 GiB` ASCII LRAT, `0` failures) + `7/7` hostile tamper rejections |
| **Degree-19 `C_19 ⋊ C_3` & `B_4` (`deg19_order57_and_b4/`)** | Order-57 transitive elimination & exact `B_4 = 9` | Pure-stdlib zero-float Farkas/certificate verifier (`2649ed26...`) |
| **Degree-14 Transitive (`deg14_transitive/`)** | Transitive elimination at `(14, 5)` | Pure-stdlib zero-float Farkas verifier (`1a1d3586...`) + Lean 4 kernel checks |
| **Degree-24 Primitive & `AGL(1,19)` (`deg24_prim_deg19_agl18/`)** | `PSL(2,23)`, `M_24` at `(24, 7)`, `AGL(1,19)` at `(19, 6)`, unsymmetrized `Z_2` `H_9` sharpness | Pure-stdlib zero-float verifier (`e81d1f03...`) |

```bash
# Preserved v3.0.0 zero-float Python verifiers & 34-theorem zero-native_decide Lean 4.35.0 suite:
(cd deg14_transitive && python3 -I -B -W error verify_deg14_transitive.py)
(cd deg24_prim_deg19_agl18 && python3 -I -B -W error verify_c37a_deg24_deg19_and_z2.py)
(cd deg19_order57_and_b4 && python3 -I -B -W error verify_deg19_order57_and_deg4_n10.py)
(cd deg19_c19_lrat && python3 -I -B -W error verify_c19_stages012.py)
(cd lean && lake build && lake env lean AuditAxioms.lean | diff -u - LEAN_AXIOMS.txt)
```

### Curated Compressed LRAT Witnesses (`v3.0.0` Release Asset)

To keep `git clone` fast, the 7 curated compressed `.cnf.gz` / `.lrat.gz` witnesses (`~271 MB`) and complete `v3.0.0` verification zip (`284 MB`) remain attached to the [`v3.0.0` GitHub Release](https://github.com/mrsoarer-rgb/c37a-deg19-transitive-lean4/releases/tag/v3.0.0) (and mirrored on Zenodo).
