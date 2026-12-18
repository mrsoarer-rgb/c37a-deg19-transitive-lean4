# C_37a v4.0.0 — Degree-14 and Degree-24 Zero-Float Farkas & Lean 4.35.0 Structural Eliminations

**Author:** Reid Ryo Kawane (R4 Industries Kauaʻi LLC) · ORCID: `0009-0001-5616-7112`  
**Supersedes:** `v3.0.0` (DOI: `10.5281/zenodo.25323371`, Concept DOI: `10.5281/zenodo.25226537`)  
**Lean Toolchain:** Standalone zero-Mathlib `leanprover/lean4:v4.35.0` (`61` modules in `lean_v4/C37aV4/` + root `C37aV4.lean`, `0` `sorry`, `0` errors)

## Headline Verified Theorems Added in v4.0.0

1. **Universal Exact Rational `(24, 7)` Krawtchouk Layer Bounds (`C37aV4.Deg24KrawtchoukBounds` + `C37aV4.Soundness`):**  
   Pure-kernel soundness proofs (`0` `sorry`, `0` `native_decide`; `binary_branch_unsat` uses `0` axioms, and `farkas_leaf_unsat`, `bounded_farkas_leaf_unsat`, `krawtchouk_lower_sound` depend only on standard `[propext, Classical.choice, Quot.sound]`) plus all `14` nontrivial exact integer-dual `(24, 7)` Krawtchouk layer inequalities ($n_2 \ge 218$, $n_3 \in [630, 1494]$, $n_4 \in [85, 5944]$, $n_5 \le 23739$, $n_6 \le 93518$, $n_7 \in [2418, 301898]$, $n_8 \in [34258, 731829]$, $n_9 \ge 95076$, $n_{10} \ge 127964$, $n_{11} \ge 78769$).

2. **Degree-24 (`n = 24, d = 7`, $\log_7 24 \approx 1.63315 > \log_3 6$) Imprimitive Wreath Eliminations:**
   - **All `4 / 6` complete block-system families (`24 / 24` transitive top groups):** `12×2` (`1/1`), `8×3` (`2/2`), `6×4` (`5/5`), and **`4×6` (`16/16` via `S_4 wr C_6` + `S_4 wr S_3`)** — 100% zero-float `Z`-Farkas + Lean 4.35.0.
   - **`3×8` wreath family ($C_3 \wr H_8 = A_3 \wr H_8 = S_3 \wr H_8$): ALL `45 / 50` non-regular transitive top groups of degree 8 eliminated** via all `11 / 11` minimal transitive subgroups of order $\ge 16$ (`T(8,6..14)`, `T(8,21)`, `T(8,25) = AGL(1,8)`), verified by exact GAP lattice containment; only the `5` regular order-8 groups (`C_8, C_4×C_2, C_2^3, D_8, Q_8`) remain open.
   - **`2×12` wreath family ($S_2 \wr H_{12}$): ALL `6 / 6` primitive top groups of degree 12 eliminated** (`S_2 wr PSL(2,11)` + `S_2 wr M_11`) plus **`7 / 17` minimal transitive subgroups of $S_{12}$** (`T(12, 34, 40, 46, 47, 162, 166, 246)`) and nested wreaths, eliminating **`87 / 301`** transitive top groups of degree 12 (exact GAP transitive DAG closure).

3. **Degree-14 (`n = 14, d = 5`, $\log_5 14 \approx 1.63974 > \log_3 6$) Intransitive & Partial-Symmetry Eliminations:**
   - **Prime automorphism divisors:** `13 ∤ |Aut(f)|` (`(13, 1)` unique Profile #28, `830` zero-float Farkas leaves, Lean 4.35.0) and `11 ∤ |Aut(f)|` (`0`-LP, Lean 4.35.0).
   - **`20` conjugacy classes of $S_{14}$ zero-float certified** (`7` zero-LP in `Deg14Krawtchouk`, `(13, 1)` in `Deg14_C13_*`, `(10,3,1)`, `(9,4,1)`, `(7,3,3,1)` in Lean 4, and `9` additional cycle classes in zero-float JSON certificates).
   - **`9` partial subset-symmetry & wreath subgroups Lean 4.35.0 certified**, led by **`A_9 × 1^5 (= S_9 × 1^5)`** (`118` leaves), `C_7 × S_5 × 1^2`, `C_7 × C_5 × 1^2`, `A_4^3 × 1^2`, `S_5 wr C_2 × 1^4`, `A_5 × A_4^2 × 1`, `A_5 × A_4 × S_3 × S_2`, `(S_3 wr S_4) × 1^2`, and `(S_3 wr S_3) × S_5`.

4. **All `v3.0.0` Theorems Preserved Unchanged:** Complete `8 / 8` transitive degree-19 elimination at `(19, 6)` (`72,311 / 72,311` external `lrat-check` UNSAT proofs + `34` zero-`native_decide` Lean 4.35.0 theorems), all `63 / 63` transitive degree-14 groups, all `5 / 5` primitive degree-24 groups, and exact $B_4 = 9$.

## Independent Zero-Float Verification & Lean 4.35.0 Replay

```bash
# 1. Pure-stdlib zero-float verification + hostile tamper rejection (requires Python 3.9+, 0 third-party packages):
python3 verifiers/verify_v4_all.py

# 2. Standalone zero-Mathlib Lean 4.35.0 build (61 C37aV4 modules + root, 0 sorry, 0 downloads):
cd lean_v4 && lake build
```
