# Degree-19 Order->=57 Transitive Elimination at Degree 6 and Unsymmetrized (10, 4) Depth-0 Farkas Proof (B_4 = 9)

Standalone, zero-dependency, zero-float verification bundle certifying two results on the Boolean sensitivity-degree problem:

1. **Degree-19 Order-$\ge 57$ Transitive Elimination (`6/8` of all transitive groups of degree $19$ at degree $\le 6$):**
   - Universal $C_{19}$ layer-sum classification over all $106{,}600$ triples $(s_2, s_3, s_4)$ + Parseval elimination of Profile 1 (`62 > 52`), forcing $f(T) = 1$ on weights $1, 2, 17, 18$ and global excess slack $= 6$ for ALL remaining $C_{19}$-invariant functions.
   - Odd-part annihilation ($a_S = 0$ for all odd $|S|$) on $C_{19} \rtimes C_3$ (`65,536 > 58,368` support bound + exhaustive `204`-orbit weight-5/weight-3 elimination).
   - Normalizer $z \mapsto 2z$ classification + exhaustive $m_{\mathcal{O}} \in \{1, 3\}$ excess split refuted across **442 exact zero-float integer Farkas leaves** (`max_depth = 12`).
2. **Unsymmetrized `(10, 4)` Three-Identity Depth-0 Proof ($B_4 = 9$):**
   - Independent zero-symmetry, zero-branching proof directly over the raw `638 x 1,013` Möbius system on $[0, 1]^{1013}$ via 3 single-leaf exact integer Farkas certificates (explicitly crediting `[Kos2026]`).

## Quick Verification
```bash
python3 -B -W error verify_deg19_order57_and_deg4_n10.py
```
