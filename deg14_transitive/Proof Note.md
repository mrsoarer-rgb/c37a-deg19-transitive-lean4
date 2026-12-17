# No Transitive Degree-5 Boolean Function Has Sensitivity 14

## 1. Theorem Statement

**Theorem.** Let $f : \{0,1\}^{14} \to \{0,1\}$ be a Boolean function satisfying $f(0) = 0$ and $f(e_i) = 1$ for all $1 \le i \le 14$ (so the sensitivity at $0$ is $s(f, 0) = 14$). If $f$ is invariant under **any** transitive permutation group $G \le S_{14}$ (covering all $63$ conjugacy classes of transitive permutation groups of degree $14$), then its real polynomial degree satisfies $\deg(f) \ge 6$.

**Scope Boundary.** This theorem completely eliminates all transitive permutation symmetries at $(n, d) = (14, 5)$, where a witness would surpass the Kushilevitz sensitivity-degree exponent $\log_3 6 \approx 1.63093$ via $\log_5 14 \approx 1.63974$. Non-transitive / asymmetric functions at $(14, 5)$ and transitive functions at larger $(n, d)$ pairs remain outside the scope of this result.

---

## 2. Part 1: Complete Group-Theoretic Reduction to 6 Minimal Transitive Subgroups of $S_{14}$

If $f$ is $G$-invariant and $H \le G$ is transitive on $[14]$, then $f$ is $H$-invariant. It therefore suffices to classify every **minimal transitive** subgroup $G \le S_{14}$ up to conjugacy in $S_{14}$.

1. **Case 1 ($G$ primitive of degree $14$):**
   The only primitive permutation groups of degree $14$ are $\mathrm{PSL}(2,13)$, $\mathrm{PGL}(2,13)$, $A_{14}$, and $S_{14}$ (Sims 1970; Butler–McKay 1983). Every one contains `m14_psl2_13` ($\mathrm{PSL}(2,13)$, order $1092$).

2. **Case 2 ($G$ imprimitive with $2$ blocks of size $7$, $G \le S_7 \wr S_2$):**
   Let $K \triangleleft G$ be the index-$2$ block stabilizer. Since $G$ is transitive on $14$ points, $7 \mid |K|$, so a Sylow $7$-subgroup $P \in \operatorname{Syl}_7(K)$ has $|P| \in \{7, 49\}$. Moreover, for any $t \in G \setminus K$ swapping $B_0 \leftrightarrow B_1$, $t P t^{-1} \in \operatorname{Syl}_7(K)$ is $K$-conjugate to $P$ (Sylow's theorem), so $P$ has the same orbit sizes on $B_0$ and $B_1$ and therefore acts transitively on **both** blocks $B_0, B_1$ even when $|P| = 7$. By the Frattini argument $G = K \cdot N_G(P)$, so $N_G(P) \not\le K$; choosing a Sylow $2$-subgroup of $N_G(P)$ yields a $2$-element $t \in N_G(P) \setminus K$ swapping $B_0 \leftrightarrow B_1$. Then $H = P \rtimes \langle t \rangle \le G$ is transitive on $[14]$.
   Since $t$ normalizes $C_7 \times C_7$ and swaps the blocks, in standard coordinates $t(0,i) = (1, a i + c)$ and $t(1,j) = (0, b j + d)$ with $a, b \in \mathbb{F}_7^\times$. Then $t^2 \in N_{S_7}(C_7)^2 \cong \mathrm{AGL}(1,7)^2$ is a $2$-element, so its order divides $2$ and $ab \equiv \pm 1 \pmod 7$:
   - **Subcase 2a ($|P| = 7$):** $P = \langle (g_0, g_1) \rangle \cong C_7$. Normalization $t P t^{-1} = P$ forces $a = b$; since $-1$ is a quadratic non-residue mod $7$, $a^2 \equiv 1 \implies a = b \in \{+1, -1\}$ and $t^2$ is a $2$-element in $C_7 \times C_7$, hence $t^2 = 1$. Thus $H$ is conjugate to `m14_c14` ($C_{14}$, order $14$, $a = +1$) or `m14_d7_reg` (regular $D_7$, order $14$, $a = -1$).
   - **Subcase 2b ($|P| = 49$):** $P = C_7 \times C_7$.
     - If $ab \equiv +1 \pmod 7$, then $t$ centralizes the diagonal $C_7$-subgroup $\langle (g_0, g_1^a) \rangle$ and $t^2 = 1$, giving a transitive $C_{14}$ subgroup (Subcase 2a).
     - If $ab \equiv -1 \pmod 7$, then $t^2(0, i) = (0, -i + bc + d)$ has a unique fixed point $i_0 = (bc + d)/2 \pmod 7$ (and $j_0 = a i_0 + c$ satisfies $t(0, i_0) = (1, j_0)$ and $t(1, j_0) = (0, i_0)$); conjugating by origin shift and rescaling block $1$ by $a^{-1}$ puts $H$ identically into `m14_c7c7_c4` ($(C_7 \times C_7) \rtimes C_4$, order $196$).

3. **Case 3 ($G$ imprimitive with $7$ blocks of size $2$, $G \le C_2 \wr S_7$):**
   Let $N = G \cap C_2^7 \triangleleft G$ be the block kernel and $\bar{G} = G/N \le S_7$ be transitive of prime degree $7$.
   - **Subcase 3a ($N \ne \{1\}$):** Since $7 \mid |\bar{G}|$ and $\gcd(7, 2^7) = 1$, $G$ contains a $7$-element $g$ cycling the $7$ blocks. Then $N \le \mathbb{F}_2^7$ is a nonzero $g$-invariant $\mathbb{F}_2$-subspace. Over $\mathbb{F}_2$, $x^7 - 1 = (x + 1)(x^3 + x + 1)(x^3 + x^2 + 1)$, so $N$ contains either:
     - the $1$-dimensional repetition code $\langle 1^7 \rangle \implies \langle g, 1^7 \rangle \cong$ `m14_c14` ($C_{14}$), or
     - one of the two $3$-dimensional $[7,3,4]$ cyclic simplex codes $\implies \langle g, N_3 \rangle \cong$ `m14_c2_3_c7` or `m14_c2_3_c7_dual` ($C_2^3 \rtimes C_7$, order $56$; explicitly verified conjugate in $S_{14}$ via block inversion $b \mapsto -b \pmod 7$; both certified independently).
     In every case, any nonzero codeword flips at least one block, merging the two $7$-orbits of $\langle g \rangle$ into a single $14$-orbit, so $\langle g, N_0 \rangle$ is transitive.
   - **Subcase 3b ($N = \{1\}$):** Then $G \cong \bar{G} \le S_7$ is transitive of degree $7$, and the point stabilizer $G_0$ is an index-$2$ subgroup of the block stabilizer $\bar{G}_0$ (index $7$ in $\bar{G}$). Exhausting all $7$ transitive groups of degree $7$:
     - $C_7$ ($7$) and $F_{21}$ ($21$): odd order, impossible.
     - $A_7$ ($2520$): $\bar{G}_0 \cong A_6$ is simple, no index-$2$ subgroup.
     - $D_7$ ($14$): $G_0 = 1 \implies$ regular `m14_d7_reg`.
     - $\mathrm{AGL}(1,7)$ ($42$): contains $D_7$ ($14$) trivially intersecting $G_0 \cong C_3$ ($\gcd(14,3)=1$), hence transitive regular `m14_d7_reg`.
     - $\mathrm{PSL}(2,7)$ ($168$): $\bar{G}_0 \cong S_4$ has unique index-$2$ subgroup $G_0 \cong A_4 \implies$ `m14_psl2_7_a4` (order $168$, coset action on $14$ cosets of $A_4$).
     - $S_7$ ($5040$): $\bar{G}_0 \cong S_6$ has unique index-$2$ subgroup $G_0 \cong A_6 \le A_7 \triangleleft S_7$; hence $A_7$ has index $2$ in $G$ with two $7$-orbits, reducing to Case 2. $\blacksquare$

---

## 3. Part 2: Exact Zero-Float Integer Farkas Certificates (26 + 6 Leaves)

For any real multilinear polynomial $f : \{0,1\}^{14} \to \{0,1\}$ of degree $\le 5$ with $f(\emptyset) = 0$ and $f(\{i\}) = 1$, Möbius inversion on the Boolean lattice determines $f(S)$ uniquely for every subset $S \subseteq [14]$ of weight $w = |S| \in \{6, \dots, 14\}$ from the values on weights $2 \dots 5$:
$$f(S) = w\binom{w-2}{4} + \sum_{t=2}^{5} (-1)^{5-t}\binom{w-t-1}{5-t} \sum_{\substack{T \subseteq S \\ |T|=t}} f(T) \in \{0, 1\}.$$
Under $G$-invariance, $f(T) = x_j \in \{0,1\}$ depends only on the $G$-orbit $\mathcal{O}_j$ of $T$, giving integer linear constraints $c_S + \sum_j a_{S,j} x_j \in \{0, 1\}$. Whenever $g = \gcd_j(|a_{S,j}|) \ge 2$ and $c_S \bmod g \in \{0, 1\}$, $f(S)$ is forced uniquely to $c_S \bmod g$, yielding the exact GCD-tightened integer equality $\sum_j (a_{S,j}/g) x_j = ((c_S \bmod g) - c_S)/g$.

Each `data/*.cert.json` file stores a complete binary branch-and-bound tree over Boolean orbit variables (`var_index_base = 0`). At every leaf, integer multipliers $Y_r \in \mathbb{Z}$ ($Y_r \ge 0$ on `>=` rows, unrestricted sign on `=` rows) produce an exact integer combination $\sum_j C_j x_j \ge R$ whose maximum $U = \sum_{j \in \text{fixed}} C_j x_j + \sum_{j \notin \text{fixed}} \max(0, C_j)$ satisfies strictly **$U < R$** ($R - U \ge 1$) in exact arbitrary-precision integer arithmetic:

| Minimal Group | Order | Vars | OPB Rows (`>=` / `=`) | Leaves | Max Depth | Min Margin ($R - U$) |
|---|---:|---:|---:|---:|---:|---:|
| `m14_psl2_13` ($\mathrm{PSL}(2,13)$) | 1092 | 12 | 70 (66 / 4) | **1** | 0 | 3,662 |
| `m14_psl2_7_a4` ($\mathrm{PSL}(2,7)/A_4$) | 168 | 36 | 231 (226 / 5) | **1** | 0 | 84,366 |
| `m14_c7c7_c4` ($(C_7\times C_7)\rtimes C_4$) | 196 | 44 | 246 (242 / 4) | **1** | 0 | 110 |
| `m14_c2_3_c7` ($C_2^3 \rtimes C_7$) | 56 | 95 | 649 (644 / 5) | **4** | 3 | 234 |
| `m14_c2_3_c7_dual` ($C_2^3 \rtimes C_7$ dual) | 56 | 95 | 649 (644 / 5) | **6** | 3 | 2,116 |
| `m14_c14` ($C_{14}$) | 14 | 249 | 1858 (1854 / 4) | **9** | 5 | 8,394 |
| `m14_d7_reg` ($D_7$ regular) | 14 | 261 | 1944 (1942 / 2) | **10** | 4 | 3,950 |
| **Total (6 non-isomorphic classes)** | — | — | **4,998** | **26** | **5** | **110** |
| **Total (all 7 explicit files)** | — | — | **5,647** | **32** | **5** | **110** |

---

## 4. Independent Zero-Float Verification & Controls

Running `python3 -B verify_deg14_transitive.py` performs the entire audit from scratch using only Python standard library integers (`0` floats, `0` external dependencies):
- Rebuilds every group from `data/*.txt` alone, confirms transitivity on $\{0,\dots,13\}$, exact orders, and explicit $S_{14}$-conjugacy between `m14_c2_3_c7` and `m14_c2_3_c7_dual`.
- Rebuilds all weight $2 \dots 5$ orbits and all weight $6 \dots 14$ Möbius + GCD constraints from scratch and confirms `5,647 / 5,647` OPB rows match verbatim.
- Verifies all `32 / 32` Farkas leaves (`26` across the 6 non-isomorphic minimal classes) with strict integer margins $R - U \ge 110$.
- **Positive control:** Exact Kushilevitz $(n=6, d=3)$ hemi-icosahedron Boolean function satisfies `44 / 44` generated Möbius constraints.
- **Hostile negative controls (`5 / 5` rejected):** sign-flipped `>=` multiplier, truncated multiplier list, relaxed RHS, dropped split branch, and perturbed OPB coefficient.

See `Manifest SHA256.json` for file hashes and cross-architecture (`x86_64-linux` $\equiv$ `aarch64-linux`) canonical replay digests.
