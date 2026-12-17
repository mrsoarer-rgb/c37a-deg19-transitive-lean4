# Degree–Sensitivity Obstructions for Boolean Functions: Degree-24 Primitive Elimination ($d = 7$), Degree-19 Maximal-Transitive Elimination ($d = 6$), and Sharp Unsymmetrized $9$-Bit Extremality ($d = 4$)

This note certifies three exact, zero-floating-point obstruction theorems for the Boolean degree–sensitivity exponent $C_{37a} = \sup \log(s(f)) / \log(\deg(f))$ (Kushilevitz barrier $\log_3 6 \approx 1.63093$). Recent Lean-formalized general upper bounds (`exusiaiwei/degree-sensitivity-lean`, `teorth/optimizationproblems` PR `#816`) establish $13 \le B_5 \le 14$, $B_6 \le 20$, $B_7 \le 28$, $B_8 \le 36$, and $B_9 \le 46$; the theorems below target strictly the open Kushilevitz-beating thresholds $(24, 7)$ and $(19, 6)$ plus the sharp structural extremality of $9$-bit degree-$4$ master functions.

---

## 1. Theorem 1: Complete Degree-24 Primitive Elimination at Degree $7$

**Theorem 1.** *There does not exist a Boolean function $f : \{0,1\}^{24} \to \{0,1\}$ invariant under any primitive permutation group $G \le S_{24}$ such that $f(0) = 0$, $f(e_i) = 1$ for all $1 \le i \le 24$ ($s(f, 0) = 24$), and real multilinear degree $\deg(f) \le 7$.*

- **Significance & Scope Fence:** Because $7^{\log_3 6} \approx 23.9134 < 24$, $(24, 7)$ is the minimal degree-7 sensitivity strictly exceeding Kushilevitz's barrier. Theorem 1 eliminates all **5/5 primitive permutation groups** of degree $24$; imprimitive transitive groups of degree $24$ and non-transitive functions remain outside scope.
- **Part 1 (Group Reduction to $\operatorname{PSL}(2, 23)$):** By O'Nan–Scott and the classification of primitive permutation groups of degree $24$ (Sims 1970; Dixon & Mortimer 1996, Appendix B; Roney-Dougal & Unger 2003), the only primitive groups of degree $24$ up to $S_{24}$-conjugacy are $\operatorname{PSL}(2, 23)$, $\operatorname{PGL}(2, 23)$, $M_{24}$, $A_{24}$, and $S_{24}$. On $\mathbb{P}^1(\mathbb{F}_{23}) = \{0,\dots,22,\infty\}$ ($\infty = 23$), the three explicit generators $g_0(z) = z + 1$, $g_1(z) = 2z$, $g_2(z) = -1/z$ (`data/deg24_primitive_theorem/g24_psl2_23.txt`) generate $H = \operatorname{PSL}(2, 23)$ of exact order $6{,}072$, act $2$-transitively ($552/552$) and $3$-homogeneously ($2{,}024/2{,}024$), are even permutations ($H \le A_{24} \le S_{24}$), satisfy $H \trianglelefteq \operatorname{PGL}(2, 23)$, and preserve the $12$-dimensional extended binary Golay code $G_{24}$ ($4{,}096$ codewords, weight distribution $\{0:1, 8:759, 12:2{,}576, 16:759, 24:1\}$), hence $H \le \operatorname{Aut}(G_{24}) = M_{24}$.
- **Part 2 (Hockey-Stick Interpolation & Exact Farkas Tree):** Under $H$, the $536{,}130$ subsets of weights $2 \dots 7$ partition into $105$ orbits (`[1, 1, 5, 7, 34, 57]`). Exact degree-7 alternating binomial interpolation $f(S) = c_1(k) + \sum_{T \subseteq S, 2 \le |T| \le 7} (-1)^{7-|T|} \binom{k-|T|-1}{7-|T|} x_{\operatorname{orb}(T)} \in \{0, 1\}$ (with GCD-forced equality reduction when $g = \gcd(\text{coeffs}) \ge 2$) across weights $k \in \{8, 9, 10\}$ yields all `1,432` rows (`6` `=`, `1,426` `>=`) of `data/deg24_primitive_theorem/24_7_g24_psl2_23.opb`. The exact arbitrary-precision integer Farkas branch-and-bound certificate `24_7_g24_psl2_23.cert.json` (`90` leaves, max depth `17`, min strict gap $R - U = 27 \ge 1$) proves infeasibility over $\{0,1\}^{105}$ with zero floats. $\blacksquare$

---

## 2. Theorem 2: Degree-19 Maximal-Transitive Elimination at Degree $6$

**Theorem 2.** *There does not exist a Boolean function $f : \{0,1\}^{19} \to \{0,1\}$ invariant under any maximal transitive permutation group of degree $19$—namely $\operatorname{AGL}(1, 19)$, $A_{19}$, or $S_{19}$—such that $f(0) = 0$, $f(e_i) = 1$ for all $1 \le i \le 19$, and $\deg(f) \le 6$.*

- **Significance & Scope Fence:** Because $6^{\log_3 6} \approx 18.5974 < 19$, $(19, 6)$ is the minimal degree-6 beat-Kushilevitz threshold. By Burnside's prime-degree theorem and CFSG, every transitive group of degree $19$ is either $A_{19}$, $S_{19}$, or a subgroup of $\operatorname{AGL}(1, 19) \cong C_{19} \rtimes C_{18}$ (order $342$). Theorem 2 eliminates all three maximal transitive groups; the proper affine subgroups $C_{19} \rtimes C_k$ ($k \in \{1, 2, 3, 6, 9\}$) and non-transitive functions remain outside scope.
- **Proof Summary:**
  1. *$A_{19}$ and $S_{19}$:* Any $A_{19}$-invariant function depends only on Hamming weight; exhaustive exact-integer degree-6 interpolation over all $2^5 = 32$ Boolean assignments to $(P(2), \dots, P(6))$ yields $0/32$ valid functions on $w \in \{0, \dots, 19\}$.
  2. *$\operatorname{AGL}(1, 19)$:* Generators $z \mapsto z + 1$ and $z \mapsto 2z \pmod{19}$ (`data/deg19_agl18_theorem/g19_agl1_19_18.txt`) generate a sharply $2$-transitive group of order $342$ partitioning the $43{,}776$ subsets of weights $2 \dots 6$ into $141$ orbits (`[1, 4, 14, 36, 86]`). Degree-6 interpolation across weights $k \in \{7, 8, 9, 10\}$ yields all `1,882` rows (`2` `=`, `1,880` `>=`) of `19_6_g19_agl1_19_18.opb`. The exact integer Farkas certificate `19_6_g19_agl1_19_18.cert.json` (`283` leaves, max depth `24`, min strict gap $R - U = 6 \ge 1$) proves infeasibility over $\{0,1\}^{141}$. $\blacksquare$

---

## 3. Theorem 3: Unsymmetrized $9$-Bit Degree-$4$ Missing-Pair Extremality ($z_2(f) \le 1$)

**Theorem 3.** *Let $f : \{0,1\}^9 \to \{0,1\}$ be ANY Boolean function (with NO symmetry assumption) satisfying $f(0) = 0$, $f(e_i) = 1$ for all $i \in \{0, \dots, 8\}$, and $\deg(f) \le 4$. Let $z_2(f)$ be the number of unordered coordinate pairs $\{i, j\} \in \binom{[9]}{2}$ that appear in zero degree-$4$ multilinear monomials of $f$. Then $z_2(f) \le 1$, and this bound is sharp (attained by $H_9$ with unique missing pair $\{0, 1\}$).*

- **Proof (Depth-0 Single-Leaf Pure-Integer LP Dual over $[0, 1]^{502}$):** Every pair of distinct edges among the $\binom{36}{2} = 630$ unordered pairs in $K_9$ is $S_9$-conjugate either to disjoint pairs $\{\{0,1\}, \{2,3\}\}$ (`378` pairs) or adjacent pairs $\{\{0,1\}, \{1,2\}\}$ (`252` pairs). Setting $x_T = f(T) \in [0, 1]$ for the $502$ subsets of size $\ge 2$, the exact Möbius equations $c_S(f) = 0$ for all $|S| \ge 5$ (`256` equations) plus all $4$-subsets containing either missing pair give `297` equations (`two_disj_pairs.opb`) and `292` equations (`path_2.opb`). Each system is refuted directly over the continuous hypercube $[0, 1]^{502}$ by a single depth-$0$ sparse integer dual vector (`two_disj_pairs.cert.json`: `243` nonzeros, $\max |Y_r| = 958$, $R - U = 894$; `path_2.cert.json`: `258` nonzeros, $\max |Y_r| = 1{,}172$, $R - U = 204$) with zero branching. Sharpness is certified by `h9_sharpness_witness.json` (Hamming weight `224`, degree `4`, `126` nonzero monomials, `29` degree-4 monomials, unique missing pair `[[0, 1]]`, Walsh $|W|$ spectrum `{0: 460, 64: 48, 128: 4}`). $\blacksquare$

---

## 4. Independent Zero-Float Verification

Running `python3 -B verify_c37a_deg24_deg19_and_z2.py` independently rebuilds all permutation groups, the Golay code $G_{24}$, all orbit partitions, every OPB row constructively from explicit subset witnesses, every Farkas leaf in exact Python `int`, the `H_9` Möbius/Walsh audit, and `5/5` hostile tamper controls.
