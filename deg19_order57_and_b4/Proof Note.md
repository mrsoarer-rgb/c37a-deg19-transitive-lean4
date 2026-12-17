# Degree-19 Order-$\ge 57$ Transitive Elimination Theorem for $C_{37a}$ at $(n, d) = (19, 6)$

## Main Theorem and Scope

**Theorem (Elimination of 6 of All 8 Transitive Groups of Degree 19 at Degree 6).**
*There does not exist a Boolean function $f : \{0, 1\}^{19} \to \{0, 1\}$ invariant under any transitive permutation group $G \le S_{19}$ of order $|G| \ge 57$—namely $C_{19} \rtimes C_3$ (order $57$), $C_{19} \rtimes C_6$ (order $114$), $C_{19} \rtimes C_9$ (order $171$), $\operatorname{AGL}(1, 19) = C_{19} \rtimes C_{18}$ (order $342$), $A_{19}$, or $S_{19}$—such that $f(0) = 0$, $f(e_i) = 1$ for all $i \in \{0, \dots, 18\}$ ($s(f, 0) = 19$), and real multilinear degree $\deg(f) \le 6$.*

**Universal $C_{19}$ Structural Corollary (Applies to All Remaining Transitive Groups $D_{19}$ and $C_{19}$).**
*Any $C_{19}$-invariant Boolean function $f : \{0, 1\}^{19} \to \{0, 1\}$ with $f(0) = 0, f(e_i) = 1, \deg(f) \le 6$ necessarily satisfies:*
1. *$f(T) = 1$ for every subset $|T| \in \{1, 2, 17, 18\}$ and $f(\mathbf{1}_{19}) = 0$,*
2. *its exact layer sums $s_w = \frac{1}{19} \sum_{|T|=w} f(T)$ for $w = 2, \dots, 6$ are one of exactly two palindromic profiles: $(9, 33, 61, 66, 130)$ ($\operatorname{hw}(f) = 19 \cdot 2^{13}$, Parseval budget $45$) or $(9, 34, 74, 144, 416)$ ($\operatorname{hw}(f) = 38 \cdot 2^{13}$, Parseval budget $52$), and*
3. *in both profiles, the quantized Walsh coefficients $a_S := 2^{-13} \hat{f}(S) \in \mathbb{Z}$ have total Parseval excess slack $\sum_{\mathcal{O}} (a_{\mathcal{O}}^2 - \varepsilon_{|\mathcal{O}|} a_{\mathcal{O}}) = 6$ across all $2{,}304$ $C_{19}$-orbits of weights $2 \dots 6$.*

### Context, Prior-Art Attribution, and Scope Fence
- **Kushilevitz Barrier at Degree 6:** $6^{\log_3 6} \approx 18.5974 < 19$, so $(19, 6)$ is the minimal degree-6 sensitivity beating Kushilevitz's $\log_3 6 \approx 1.63093$ barrier ($\log_6 19 \approx 1.64331$). Known fixed-degree bounds include $B_6 \ge 18$ ($g \circ h$) and $B_6 \le 20$ (along with $13 \le B_5 \le 14, B_7 \le 28, B_8 \le 36, B_9 \le 46$ established in `exusiaiwei/degree-sensitivity-lean`, cited in `teorth/optimizationproblems` PR `#816`).
- **Complete Prime-Degree Classification:** Since $19$ is prime, Burnside's Theorem (1900) + CFSG (verified independently via GAP `TransGrp`: `NrTransitiveGroups(19) = 8`) yields exactly eight transitive groups of degree $19$: $C_{19}$ ($19$), $D_{19} = C_{19} \rtimes C_2$ ($38$), $C_{19} \rtimes C_3$ ($57$), $C_{19} \rtimes C_6$ ($114$), $C_{19} \rtimes C_9$ ($171$), $C_{19} \rtimes C_{18}$ ($342$), $A_{19}$, and $S_{19}$. Since $C_{19} \rtimes C_3$ is a subgroup of $C_{19} \rtimes C_6$, $C_{19} \rtimes C_9$, and $\operatorname{AGL}(1, 19)$, eliminating $A_{19}$ and $C_{19} \rtimes C_3$ eliminates all six groups of order $\ge 57$ (strictly strengthening our earlier maximal-transitive `deg19_agl18_theorem` and Frobenius-congruence elimination of $C_{19} \rtimes C_9$, and closing $C_{19} \rtimes C_6$ and $C_{19} \rtimes C_3$, both of which timed out at $> 3{,}600\text{ s}$ in truth-table MILP).
- **Scope Fence:** Only the two smallest transitive groups ($D_{19}$ of order $38$ and $C_{19}$ of order $19$) and non-transitive $19$-bit functions remain open at $(19, 6)$.

---

## Complete Zero-Float Proof Pipeline

1. **Almost-Simple Groups ($A_{19}, S_{19}$):** $A_{19}$ is $17$-transitive, hence $k$-homogeneous for all $0 \le k \le 19$. Exact integer hockey-stick interpolation over all $2^5 = 32$ Boolean assignments to $(P(2), \dots, P(6))$ with $P(0)=0, P(1)=1$ leaves $0/32$ valid degree-$\le 6$ functions.

2. **Exact $C_{19}$ Layer-Sum Classification (Zero Floats):** Since $19$ is prime, every $C_{19}$-orbit on $\binom{[19]}{w}$ ($1 \le w \le 18$) has size $19$, so $S_w = \sum_{|T|=w} f(T) = 19 s_w$. Exact degree-6 hockey-stick interpolation gives
   $$S_w = \sum_{t=1}^{6} (-1)^{6-t} \binom{w - t - 1}{6 - t} \binom{19 - t}{w - t} S_t \qquad (7 \le w \le 19).$$
   At $w = 19$, $19 \mid S_{19} = f(\mathbf{1}_{19}) \in \{0, 1\}$ forces $f(\mathbf{1}_{19}) = 0$ and $s_6 = 6188 - 1820 s_2 + 455 s_3 - 91 s_4 + 13 s_5$. Exhaustive exact-integer enumeration across all $10 \times 52 \times 205 = 106{,}600$ integer triples $(s_2, s_3, s_4)$ leaves **exact three** integer layer-sum profiles:
   - **Profile 1:** $(8, 23, 21, 1, 195)$ ($a_\emptyset = 38$, Parseval budget $52$, Krawtchouk sums $A_2 = -10, A_4 = 30, A_6 = -22$).
   - **Profile 2:** $(9, 33, 61, 66, 130)$ ($a_\emptyset = 19$, Parseval budget $45$, $A_2 = -3, A_4 = 19, A_6 = -17$).
   - **Profile 3:** $(9, 34, 74, 144, 416)$ ($a_\emptyset = 38$, Parseval budget $52$, $A_2 = -6, A_4 = 22, A_6 = -18$).

3. **Walsh–Hadamard Quantization, Universal Elimination of Profile 1, and Excess Slack $= 6$:**
   Since $\deg(f) \le 6$, $\hat{f}(S) = \sum_{x} f(x)(-1)^{x \cdot S} = 0$ for $|S| \ge 7$ and $\hat{f}(S) = 2^{13} a_S$ ($a_S \in \mathbb{Z}$) for $|S| \le 6$, satisfying the exact Walsh-to-Möbius identity
   $$\sum_{X \subseteq S,\, |S| \le 6} a_S = (-1)^{|X|} 2^{6 - |X|} c_X(f) \qquad (\forall |X| \le 6)$$
   and Parseval's identity $a_\emptyset^2 + 19 \sum_{\mathcal{O}} a_{\mathcal{O}}^2 = 64 a_\emptyset$.
   - In **Profile 1**, $\sum_{\mathcal{O}} a_{\mathcal{O}}^2 \ge \sum_t |A_t| = 10 + 30 + 22 = 62 > 52$ — an immediate **zero-computer contradiction for ALL $C_{19}$** (and independently $3 \nmid s_2 = 8$ for $C_{19} \rtimes C_3$).
   - In **Profiles 2 and 3**, $S_2 = S_{17} = 171$ and $S_{18} = 19$ force $f(T) = 1$ for all $|T| \in \{1, 2, 17, 18\}$ and $f(0) = f(\mathbf{1}_{19}) = 0$, while $A_1 = A_3 = A_5 = 0$. Defining signs $\varepsilon_2 = -1, \varepsilon_3 = 0, \varepsilon_4 = +1, \varepsilon_5 = 0, \varepsilon_6 = -1$, every integer $a$ satisfies $a^2 - \varepsilon_t a \ge 0$, and the global excess slack equals
     $$\sum_{\mathcal{O} \in \text{orbits}(2\dots 6)} m_{\mathcal{O}} \big(a_{\mathcal{O}}^2 - \varepsilon_{|\mathcal{O}|} a_{\mathcal{O}}\big) = 6 \qquad (m_{\mathcal{O}} := |\mathcal{O}| / 19).$$

4. **Exact Odd-Part Annihilation ($a_S = 0$ for all odd $|S|$) on $C_{19} \rtimes C_3$:**
   Let $h(x) := f(x) - f(\mathbf{1}_{19} - x) \in \{-1, 0, +1\}$. Then $\hat{h}(S) = 2^{14} a_S$ for odd $|S|$ ($0$ for even $|S|$), $\deg(h) \le 5$, $h(x) = 0$ for all $|x| \le 2$, and Parseval gives $\sum_x h(x)^2 = 512 \cdot 19 \sum_{\mathcal{O}\text{ odd}} m_{\mathcal{O}} a_{\mathcal{O}}^2 \le 58{,}368$. Any nonzero real polynomial on $\{0, 1\}^{19}$ of degree $r$ has support $\ge 2^{19 - r}$ (elementary induction on $n$); for $r \le 3$, $2^{16} = 65{,}536 > 58{,}368$, so $h \not\equiv 0$ forces $\deg(h) = 5$. Under $C_{19} \rtimes C_3$, every weight-5 orbit has $m_{\mathcal{O}} = 3$ (all $204$ orbits). Since $A_5 = 0$ and total slack is $6$, $h \not\equiv 0$ forces **exact two** nonzero weight-5 orbits ($\mathcal{O}_+$ with $+1$, $\mathcal{O}_-$ with $-1$, using $3 + 3 = 6$ slack and forcing $a_3 \equiv 0$). Exact Walsh-to-Möbius inversion on $h$ then requires $\#\{S \in \mathcal{O}_+ : Y \subset S\} \equiv \#\{S \in \mathcal{O}_- : Y \subset S\} \pmod 2$ for every $4$-subset $Y$ and $\#\{S \in \mathcal{O}_+ : X \subset S\} - \#\{S \in \mathcal{O}_- : X \subset S\} \in \{-4, 0, +4\}$ for every $3$-subset $X$. Exhaustive check over all $204$ weight-5 orbits finds $15$ mod-2 pairs and **$0/15$** surviving the weight-3 test. Hence $h \equiv 0$ and $a_S = 0$ for all odd $|S|$.

5. **Normalizer Weight-2 Classification, $m_{\mathcal{O}} \in \{1, 3\}$ Split, and 6 Exact Zero-Float Farkas Trees ($442$ Leaves Total):**
   The normalizer generator $z \mapsto 2z \pmod{19}$ of $C_{19} \rtimes C_3$ acts transitively on its $3$ weight-2 orbits (each $m_{\mathcal{O}} = 3$). Exhaustive check of $\sum_{i=0}^2 3(a_i^2 + a_i) \le 6$ gives:
   - **Profile 2 ($a_0 + a_1 + a_2 = -1$):** WLOG either $(+1, -1, -1)$ (uses all $6$ units of excess) or $(-1, 0, 0)$ (excess $0$, split exhaustively into `m3zero` where all $m_{\mathcal{O}} = 3$ orbits have excess $0$, vs. `m1zero` where all $m_{\mathcal{O}} = 1$ orbits have excess $0$).
   - **Profile 3 ($a_0 + a_1 + a_2 = -2$):** WLOG either $(-2, 0, 0)$ (uses all $6$ units of excess) or $(-1, -1, 0)$ (excess $0$, split exhaustively into `m3zero` vs. `m1zero`).

   Rebuilding the exact Walsh-to-Möbius equalities for weights $2, 3, 4$ together with exact layer sums and Parseval excess $= 6$ yields $6$ exact integer linear systems, each refuted with **zero floating-point arithmetic** by an explicit integer Farkas branch-and-bound tree:

| Subcase | Profile | Weight-2 Fix | Excess Mode | Vars | Rows | Exact Farkas Leaves | Max Depth | Certificate File |
|---|---|---|---:|---:|---:|---:|---:|---|
| `c19_c3_sol2_b` | Profile 2 | $(+1, -1, -1)$ | `w2_only_exc` | 660 | 105 | **18** | 7 | `c19_c3_sol2_b.cert.json` |
| `c19_c3_sol2_m3zero` | Profile 2 | $(-1, 0, 0)$ | `m3zero` | 738 | 123 | **54** | 9 | `c19_c3_sol2_m3zero.cert.json` |
| `c19_c3_sol2_m1zero` | Profile 2 | $(-1, 0, 0)$ | `m1zero` | 1734 | 642 | **77** | 10 | `c19_c3_sol2_m1zero.cert.json` |
| `c19_c3_sol3_b_compact` | Profile 3 | $(-2, 0, 0)$ | `w2_only_exc` | 660 | 105 | **38** | 10 | `c19_c3_sol3_b_compact.cert.json` |
| `c19_c3_sol3a_m3zero` | Profile 3 | $(-1, -1, 0)$ | `m3zero` | 738 | 123 | **111** | 12 | `c19_c3_sol3a_m3zero.cert.json` |
| `c19_c3_sol3a_m1zero` | Profile 3 | $(-1, -1, 0)$ | `m1zero` | 1734 | 642 | **144** | 11 | `c19_c3_sol3a_m1zero.cert.json` |
| **Total** | | | | | | **442** | **12** | |

## Independent Verification (`verify_deg19_order57_and_deg4_n10.py`)
Run `python3 -B -W error verify_deg19_order57_and_deg4_n10.py` (pure Python standard library, zero floats, zero external dependencies): independently verifies all 6 stages above from `data/deg19_order57_theorem/g19_agl1_19_3.txt` alone, checks the Walsh-to-Möbius positive control, and confirms 5/5 hostile tamper controls are cleanly rejected. $\square$

---

# Unsymmetrized 10-Bit Degree-4 Impossibility ($B_4 = 9$): Three Depth-0 Exact Integer Farkas Identities

## Main Theorem and Attribution

**Theorem (Zero-Symmetry, Zero-Branching Proof of $(10, 4)$ Impossibility).**
*There does not exist a Boolean function $f : \{0, 1\}^{10} \to \{0, 1\}$ (with NO symmetry assumption) such that $f(0) = 0$, $f(e_i) = 1$ for all $i \in \{0, \dots, 9\}$ ($s(f, 0) = 10$), and real multilinear degree $\deg(f) \le 4$. Combined with $g \circ g$ and $H_9$ ($s = 9, \deg = 4$), this gives $B_4 = 9$.*

**Prior-Art Attribution & Scope:** The impossibility of $(n, d) = (10, 4)$ (and hence $B_4 = 9$) was previously proved in `[Kos2026]`. The contribution here is a completely independent, elementary, zero-branching, zero-float, Lean-ready proof requiring **zero** SAT/MILP solver trust: the entire refutation reduces to **three single-leaf (depth-0) exact arbitrary-precision integer linear identities** directly over the raw unconstrained Möbius system $c_S(f) = 0$ ($|S| \ge 5$, $638$ equalities in $1{,}013$ variables on $[0, 1]^{1013}$).

---

## Structural Intuition (Why Three Depth-0 Identities Suffice)

Symmetrizing any degree-$\le 4$ polynomial $f : \{0, 1\}^{10} \to [0, 1]$ with $f(0) = 0, f(e_i) = 1$ over $S_{10}$ forces its layer averages $P(w) = \binom{10}{w}^{-1} \sum_{|T|=w} f(T)$ to coincide uniquely with the palindromic quartic
$$P(w) = \frac{w(10 - w)(w - 5)^2}{144},$$
which forces $f(T) = 1$ on weights $2, 8, 9$, $f(T) = 0$ on weights $5, 10$, and $\sum_{|T|=4} f(T) = 35$. Fixing any single $4$-subset $T_0$ with $f(T_0) = 1$ further forces via LP duality an exact overlap-distribution identity on the remaining $4$-subsets:
$$\sum_{|T|=4,\, |T \cap T_0| = 3} f(T) = 4, \quad \sum_{|T \cap T_0| = 2} f(T) = 10, \quad \sum_{|T \cap T_0| = 1} f(T) = 20, \quad \sum_{|T \cap T_0| = 0} f(T) = 0.$$
Yet any two $4$-subsets $T_0, T_1$ overlapping in $3$ coordinates with $f(T_0) = f(T_1) = 1$ are immediately LP-infeasible over $[0, 1]^{1013}$.

---

## Complete Three-Step Zero-Branching Proof

Let $x_T = f(T) \in \{0, 1\} \subset [0, 1]$ for all $1{,}013$ subsets $T \subseteq \{0, \dots, 9\}$ with $|T| \ge 2$. The condition $\deg(f) \le 4$ with $f(0) = 0$ and $f(e_i) = 1$ is equivalent to the $638$ exact linear equalities
$$\sum_{\substack{T \subseteq S \\ |T| \ge 2}} (-1)^{|S| - |T|} x_T = (-1)^{|S|} |S| \qquad (\forall S \subseteq \{0, \dots, 9\},\; |S| \ge 5).$$

1. **Step 1 — Existence of a Weight-4 Point (`cert1_no_wt4.json`, depth 0):**
   Setting $x_T = 0$ for all $210$ subsets of weight $4$ yields an explicit integer multiplier vector $Y^{(1)} \in \mathbb{Z}^{638}$ ($\max |Y^{(1)}_r| = 1{,}000$) proving the exact integer contradiction
   $$U_1 = 4{,}849 < 7{,}185 = R_1 \qquad (\text{gap } 2{,}336)$$
   over $x \in [0, 1]^{1013}$. Hence there exists at least one $4$-subset $T_0$ with $f(T_0) = 1$. Since the problem is invariant under coordinate permutation in $S_{10}$ (no symmetry is assumed on $f$), relabeling coordinates places $T_0 = \{0, 1, 2, 3\}$ without loss of generality.

2. **Step 2 — Existence of an Overlap-3 Weight-4 Neighbor (`cert2_f0123_no_ov3.json`, depth 0):**
   Setting $x_{\{0,1,2,3\}} = 1$ and $x_T = 0$ for all $24$ subsets $T$ of weight $4$ satisfying $|T \cap \{0,1,2,3\}| = 3$ yields an explicit integer multiplier vector $Y^{(2)} \in \mathbb{Z}^{638}$ ($632$ nonzeros, $\max |Y^{(2)}_r| = 5{,}000$) proving
   $$U_2 = 96{,}700 < 99{,}286 = R_2 \qquad (\text{gap } 2{,}586)$$
   over $x \in [0, 1]^{1013}$. Hence there exists a $4$-subset $T_1$ with $|T_1 \cap \{0,1,2,3\}| = 3$ and $f(T_1) = 1$. Relabeling within $S_4 \times S_6$ (preserving $\{0,1,2,3\}$) places $T_1 = \{0, 1, 2, 4\}$ without loss of generality.

3. **Step 3 — Direct Contradiction (`cert3_f0123_f0124.json`, depth 0):**
   Setting $x_{\{0,1,2,3\}} = 1$ and $x_{\{0,1,2,4\}} = 1$ yields an explicit integer multiplier vector $Y^{(3)} \in \mathbb{Z}^{638}$ ($\max |Y^{(3)}_r| = 10{,}000{,}000$) proving
   $$U_3 = 292{,}573{,}944 < 292{,}651{,}286 = R_3 \qquad (\text{gap } 77{,}342)$$
   directly over $x \in [0, 1]^{1013}$. Contradiction. $\square$

---

## Independent Verification (`verify_deg19_order57_and_deg4_n10.py`)

Run `python3 -B -W error verify_deg19_order57_and_deg4_n10.py` (pure Python standard library, zero floats, `< 0.1 s`):
- Rebuilds all $638$ exact Möbius equalities directly from the definition $c_S(f) = 0$ ($|S| \ge 5$).
- Verifies all $3$ depth-0 certificates in exact arbitrary-precision `int` arithmetic.
- Runs positive control on the $9$-bit degree-4 function $H_9$ ($256/256$ Möbius equations satisfied) and rejects $5/5$ hostile tamper controls.
