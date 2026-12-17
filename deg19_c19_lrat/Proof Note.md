# Complete Elimination of All Transitive Degree-19 Permutation Groups at $(n, d) = (19, 6)$ for $C_{37a}$ via Krawtchouk–Parseval Partitioning, Lean 4.35.0, and External `lrat-check` Proofs

## Main Theorem and Scope

**Theorem (Complete Degree-19 Transitive Elimination at Degree 6).**
*There does not exist a Boolean function $f : \{0, 1\}^{19} \to \{0, 1\}$ invariant under any transitive permutation group $G \le S_{19}$—namely any of the $8/8$ conjugacy classes of transitive permutation groups of degree $19$ ($C_{19}$, $D_{19}$, $C_{19} \rtimes C_3$, $C_{19} \rtimes C_6$, $C_{19} \rtimes C_9$, $\operatorname{AGL}(1, 19)$, $A_{19}$, $S_{19}$)—such that $f(0) = 0$, $f(e_i) = 1$ for all $i \in \{0, \dots, 18\}$ ($s(f, 0) = 19$), and real multilinear degree $\deg(f) \le 6$.*

### Group-Theoretic Reduction & Scope Fence
- Because $19$ is prime, every transitive permutation group $G \le S_{19}$ has order divisible by $19$ and therefore contains a Sylow $19$-subgroup conjugate to the cyclic shift group $C_{19} = \langle (0\;1\;\dots\;18) \rangle$ (Cauchy's theorem; independently verified via Burnside's theorem / CFSG classification of all $8$ transitive groups of degree $19$).
- Consequently, proving nonexistence for $C_{19}$-invariant functions eliminates **all $8/8$ transitive groups of degree $19$** simultaneously, closing the final two groups ($D_{19}$ of order $38$ and $C_{19}$ of order $19$) left open after the order-$\ge 57$ elimination in `v2.0.0`.
- **Scope Fence:** This theorem rules out all transitive $19$-bit degree-$\le 6$ candidates at sensitivity $19$; it does not alter the global asymptotic bound on $C_{37a}$ (intransitive $19$-bit functions at degree $6$ remain open; known unconditional bounds include $18 \le B_6 \le 20$ and $13 \le B_5 \le 14$, crediting `exusiaiwei/degree-sensitivity-lean` and `teorth/optimizationproblems` PR `#816`).

---

## Complete Five-Stage Proof Architecture

### Stage 0: Unconditional Krawtchouk–Parseval Profile Classification (Lean 4.35.0 + Zero-Float Python)
Let $f : \{0, 1\}^{19} \to \{0, 1\}$ be $C_{19}$-invariant with $\deg(f) \le 6$, $f(0) = 0$, and $f(e_i) = 1$ for all $i \in \mathbb{Z}_{19}$.
1. **Granularity:** Writing $f(x) = \sum_{|T| \le 6} c_T x^T$ ($c_T \in \mathbb{Z}$), the Walsh transform $\hat{f}(S) = \sum_x f(x)(-1)^{S \cdot x} = \sum_{S \subseteq T, |T| \le 6} c_T (-1)^{|S|} 2^{19 - |T|}$ satisfies $2^{13} \mid \hat{f}(S)$ for all $S$ and $\hat{f}(S) = 0$ for $|S| \ge 7$. Define $a_S := \hat{f}(S) / 2^{13} \in \mathbb{Z}$, constant on each $C_{19}$-orbit $\mathcal{O}$, and let $A_t := \sum_{\mathcal{O} \in \mathcal{O}_t} a_{\mathcal{O}}$ for $1 \le t \le 6$.
2. **All-Ones Vanishing & Parseval Box:** Since $19$ is prime, every orbit of weight $1 \le w \le 18$ has size $19$. Evaluating $64 f(0) = 0$ gives $a_\emptyset = -19 \sum_{t=1}^6 A_t =: 19 k$ ($k \in \mathbb{Z}_{\ge 1}$). Evaluating $64 f(\mathbf{1}_{19}) = 19(k + \sum_{t=1}^6 (-1)^t A_t)$ with $\gcd(64, 19) = 1$ and $f(\mathbf{1}_{19}) \in \{0, 1\}$ forces $f(\mathbf{1}_{19}) = 0$ (`R4C37a.c19_f_all_ones_zero`), hence $A_1 + A_3 + A_5 = 0$ and $A_2 + A_4 + A_6 = -k$. Parseval gives
   $$\sum_{w=1}^6 \sum_{\mathcal{O} \in \mathcal{O}_w} a_{\mathcal{O}}^2 = 64 k - 19 k^2 \ge 0 \implies k \in \{1, 2, 3\},\quad \sum_{\mathcal{O}} a_{\mathcal{O}}^2 \le 52$$
   (`R4C37a.c19_k_in_123`), so $|A_t| \le 52$ unconditionally for every $t$.
3. **Exact Two-Profile Uniqueness:** With $s_1 = 1$ and $s_{18} \in \{0, 1\}$, Krawtchouk inversion expresses every layer orbit count $s_w = \frac{1}{64}(k \binom{19}{w} + \sum_{t=1}^6 A_t K_w(t; 19)) \in [0, \binom{19}{w}/19]$. Exhaustive kernel-checked evaluation over the entire unconditional box $k \in \{1, 2, 3\}, s_{18} \in \{0, 1\}, A_6, A_5 \in [-52, 52]$ (`R4C37a.c19_krawtchouk_only_two_profiles` + `verify_c19_stages012.py`) leaves **exactly two** surviving profiles:
   - **Profile 2 ($k=1, a_\emptyset=19$):** $(A_1, \dots, A_6) = (0, -3, 0, 19, 0, -17)$, $(s_1, \dots, s_6) = (1, 9, 33, 61, 66, 130)$, Parseval budget $45$.
   - **Profile 3 ($k=2, a_\emptyset=38$):** $(A_1, \dots, A_6) = (0, -6, 0, 22, 0, -18)$, $(s_1, \dots, s_6) = (1, 9, 34, 74, 144, 416)$, Parseval budget $52$.
4. **Global Excess-Slack Identity:** Setting $\varepsilon_2 = -1, \varepsilon_3 = 0, \varepsilon_4 = +1, \varepsilon_5 = 0, \varepsilon_6 = -1$, every integer satisfies $a^2 - \varepsilon_w a \ge 0$ (`R4C37a.c19_parseval_excess_nonneg_even`), and in **both** Profile 2 and Profile 3:
   $$\sum_{w=1}^6 \sum_{\mathcal{O} \in \mathcal{O}_w} \bigl(a_{\mathcal{O}}^2 - \varepsilon_w a_{\mathcal{O}}\bigr) = 6.$$

### Stage 1: Odd Walsh Vanishing Lemma ($f(\bar{x}) = f(x)$ Antipodality — Zero-Float Python + Lean 4)
Let $g(x) := f(x) - f(\bar{x}) \in \{-1, 0, +1\}$. Because $(-1)^{S \cdot \bar{x}} = (-1)^{|S|}(-1)^{S \cdot x}$, even weights cancel and odd weights double:
$$32 g(x) = \sum_{|S| \in \{1, 3, 5\}} a_S (-1)^{S \cdot x}.$$
Evaluating at $x = 0$ with $g(0) = f(0) - f(\mathbf{1}_{19}) = 0$ and $A_3 = A_5 = 0$ gives $19 a_1 = 0 \implies a_1 = 0$. Expanding $(-1)^{S \cdot x} = \sum_{T \subseteq S} (-2)^{|T|} x^T$, divisibility of every multilinear coefficient of $32 g(x)$ by $32$ gives:
- $|T| = 4$: $\sum_{S \supset T, |S|=5} a_S \equiv 0 \pmod 2$ for all $204$ weight-4 orbits;
- $|T| = 3$: $a_T + \sum_{S \supset T, |S|=5} a_S \equiv 0 \pmod 4$ for all $51$ weight-3 orbits.

Let $N_5 := \#\{\mathcal{O} \in \mathcal{O}_5 : a_{\mathcal{O}} \text{ is odd}\}$. Since $A_5 = 0$ and $\sum_{\mathcal{O}_3 \cup \mathcal{O}_5} a_{\mathcal{O}}^2 \le 6$, $N_5 \in \{0, 2, 4, 6\}$.
- Exhaustive check over all $612$ weight-5 orbits (`verify_c19_stages012.py`, after verifying exact double-counting symmetry `row_sub == col_inc` on all $612 \times 204$ and $612 \times 51$ pairs): all $612$ weight-5 mod-2 boundary masks on weight 4 are nonzero and pairwise distinct, and no triple sums to $0 \pmod 2$. This unconditionally eliminates $N_5 = 2$.
- If $N_5 = 0$: every $a_5$ is even; $\sum a_5 = 0$ and $\sum a_5^2 \le 6$ forces $a_5 \equiv 0$ (`R4C37a.c19_odd_vanishing_even_and_mod4`), and then $a_T \equiv 0 \pmod 4$ with $a_T^2 \le 6$ forces $a_3 \equiv 0$.
- If $N_5 = 4$: all $4$ odd entries must be $\pm 1$ (two $+1$, two $-1$), leaving slack $\le 2$ on weight 3. Exhaustive search finds exactly $9$ size-4 zero-boundary sets on weight 4; all $9 \times 6 = 54$ balanced sign patterns require $\sum_{\mathcal{O}_3} a_T^2 \ge 6 > 2$ to satisfy the $|T|=3 \pmod 4$ congruence.
- If $N_5 = 6$: all $6$ entries must be $\pm 1$ (three $+1$, three $-1$), exhausting all $6$ slack units and forcing $a_3 \equiv 0$. Exhaustive backtracking over all $612$ orbits (zero symmetry assumptions) finds exactly $1{,}464$ size-6 zero-boundary sets; all $1{,}464 \times 10$ balanced sign patterns violate $\sum_{S \supset T} a_S \equiv 0 \pmod 4$ on at least $6$ weight-3 orbits.

Therefore $a_1 = a_3 = a_5 = 0$ identically, so $f(\bar{x}) = f(x)$ (antipodal).

### Stage 2: Weight-6 Support Partition, Weight-12 Walsh Convolution, and $|P| = 0$ Elimination
Let $P := \{\mathcal{O} \in \mathcal{O}_6 : a_{\mathcal{O}} > 0\}$ and $N := \{\mathcal{O} \in \mathcal{O}_6 : a_{\mathcal{O}} < 0\}$. From `R4C37a.c19_p_card_and_n_bounds`, excess $= 6$ and $A_6 \in \{-17, -18\}$ enforce $|P| \in \{0, 1, 2, 3\}$ with exact cardinality bounds on $|N|$:
- $|P| = 0$: $\operatorname{supp}(a_6) = N$ has size $14$ or $15$ (with at most $3$ entries equal to $-2$ or $1$ equal to $-3$).
- $|P| = 1$: $16 \le |N| \le 20$, and $|N| = 16$ occurs only when $a_p = +1$, $A_6 = -17$, and exactly two entries in $N$ equal $-2$.
- $|P| = 2$: both positive entries equal $+1$ and $18 \le |N| \le 20$.
- $|P| = 3$: all three positive entries equal $+1$, all negative entries equal $-1$ ($20 \le |N| \le 21$), and zero Parseval excess remains on weights $2$ and $4$ ($a_2 \in \{-1, 0\}^9$, $a_4 \in \{0, 1\}^{204}$).

Because $f(x)^2 = f(x)$ and $\hat{f}(S) = 0$ for $|S| \ge 7$, Walsh convolution at every weight-12 subset $S$ ($2{,}652$ $C_{19}$-orbits) gives:
$$\sum_{\substack{T \subseteq S \\ |T| = 6}} a_T a_{S \setminus T} = 0.$$
For $|P| = 0$, every term $a_T a_{S \setminus T} \ge 0$, so $\operatorname{supp}(a_6)$ must be a mutually intersecting family of $C_{19}$-orbits of $6$-sets on $\mathbb{Z}_{19}$. Exact pivoted Bron–Kerbosch over all $573$ self-intersecting weight-6 orbits (`verify_c19_stages012.py`) proves maximum clique size $15$, with exactly $36$ maximal $15$-cliques and $0$ maximal $14$-cliques. Testing all $36 \times \sum_{r=0}^4 \binom{15}{r} = 69{,}876$ subsets (allowing up to $4$ even/omitted entries) against the weight-5 boundary $B_{(5,6)} u_6 \equiv 0 \pmod 2$ yields $0$ hits, eliminating $|P| = 0$.

### Stages 3–5: Complete External `lrat-check` Certified Elimination of $|P| \in \{1, 2, 3\}$
Partitioning all $1{,}428$ weight-6 orbits into $86$ canonical $C_{18} = \mathbb{Z}_{19}^*$ symmetry classes (ordered with all $52$ non-self-intersecting classes first as `cid 0..51`, followed by all $34$ self-intersecting classes as `cid 52..85`), every remaining case is reduced to standalone DIMACS CNF instances solved by CaDiCaL 2.1.3 with ASCII LRAT proof emission and independently verified by Marijn Heule's external `lrat-check` binary (exact receipt counts and SHA-256 digests are recorded in `c19_lrat_receipts_complete.jsonl.gz` and `c19_lrat_summary.json`):
- **Stage 3 ($|P| = 1$, $86$ classes $\times 2$ cardinality regimes = $172$ LRAT proofs):** Two-way weight-12 sign-balance CNF proves UNSAT for $17 \le |N| \le 20$ on all $86/86$ classes and for $|N| = 16$ on $81/86$ classes. On the remaining $5$ classes ($p \in \{78, 84, 95, 130, 268\}$), exhaustive model enumeration yields exactly $6$ models ($1, 1, 1, 1, 2$); each model is deterministically refuted by the weight-5 mod-2 boundary across all $\binom{16}{0}+\binom{16}{1}+\binom{16}{2}$ removals of up to two $-2$ entries, and adding the exact blocking clauses yields an external `lrat-check`-verified UNSAT proof certifying no further $|N| = 16$ model exists.
- **Stage 4 ($|P| = 2$, $52$ non-SI class proofs + $9{,}557$ SI pair proofs = $9{,}609$ LRAT proofs):** By $C_{18}$ symmetry, WLOG $\operatorname{cid}(p_1) \le \operatorname{cid}(p_2)$ and $p_1 = \operatorname{rep}(\operatorname{cid}(p_1))$. All $52/52$ non-self-intersecting classes (`p2` free) are UNSAT under forward weight-12 sign balance. Across all $9{,}557$ self-intersecting pairs (`cid 52..85`), $9{,}552$ are UNSAT under forward sign balance and the $5$ forward-SAT pairs $(62,1226), (62,1231), (72,307), (72,880), (137,799)$ are all UNSAT under two-way sign balance.
- **Stage 5 ($|P| = 3$, $62{,}530$ `(p1, p2)` pair proofs with `p3` free):** By $C_{18}$ symmetry, WLOG $\operatorname{cid}(p_1) \le \operatorname{cid}(p_2) \le \operatorname{cid}(p_3)$ and $p_1 = \operatorname{rep}(\operatorname{cid}(p_1))$. Because all $6$ units of excess are exhausted, every $a_{\mathcal{O}}$ on weight 6 is odd ($\pm 1$), every $a_4 \in \{0, 1\}$, and $20 \le |N| \le 21$. Combining weight-12 forward sign balance with zero-slack weight-5 no-singleton clauses and weight-4 mod-4 no-singleton clauses (`R4C37a.c19_w4_zero_slack_mod4`) yields `lrat-check`-verified UNSAT proofs for all $62{,}530 / 62{,}530$ pairs with $0$ failures. $\square$
