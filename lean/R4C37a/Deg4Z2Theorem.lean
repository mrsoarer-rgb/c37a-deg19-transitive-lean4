/-
  R4C37a.Deg4Z2Theorem — zero-Mathlib, Lean 4.35.0 core only.

  End-to-end formalization of the Unsymmetrized 9-Bit Degree-4 Missing-Pair
  Extremality Theorem (#144 Theorem 3):

    "For EVERY Boolean function f : {0,1}^9 -> {0,1} (with NO symmetry assumption!)
     satisfying f(0) = 0, f(e_i) = 1 for all i in {0..8}, and multilinear degree <= 4,
     at most ONE unordered pair {i, j} subset {0..8} is absent from all degree-4
     multilinear monomials of f (i.e., z_2(f) <= 1).
     Moreover, z_2 = 1 is sharp, attained by H_9."

  Proof architecture (zero floats, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero trust in external .opb files):
  1. Complete binary tree (`BTree Int n`) Möbius/Zeta algebra:
     * `BTree.mobiusDown_zetaDown`: exact two-sided inverse between multilinear evaluation
       (`zetaDown`) and signed Möbius transform (`mobiusDown`).
     * `BTree.dot_mobius_adj`: exact adjoint identity `dot y (mobiusDown x) = dot (mobiusUp y) x`.
     * `BTree.zetaDown_get`: exact equivalence between `BTree.zetaDown` and `finSumInt` over `isSubmaskN`.
     * `BTree.dot_le_ubTree`: for any `{0,1}`-valued tree with `f(0)=0, f(e_i)=1`,
       `dot c x <= ubTree 0 c`.
  2. Canonical case refutations (depth-0, single-leaf exact integer duals):
     * `cert_disjoint_01_23` / `refute_disjoint_01_23`: `ubTree 0 (mobiusUp dualY_disjoint) = -894 < 0`.
     * `cert_adjacent_01_12` / `refute_adjacent_01_12`: `ubTree 0 (mobiusUp dualY_adjacent) = -204 < 0`.
  3. Symbolic `S_9` coordinate-swap symmetry (pure bitwise XOR, zero `Fin 512` enumeration):
     * Single transposition `swapBit9 p q` preserves `f(0)=0`, `f(e_i)=1`, `{0,1}`-valuedness,
       `popcountN 9`, `isSubmaskN 9`, and permutes multilinear coefficients `coef`.
     * Composing at most 4 swaps maps any two distinct unordered pairs `{a,b} != {c,d}` in `Fin 9`
       to either `({0,1}, {2,3})` (disjoint) or `({0,1}, {1,2})` (adjacent).
     * Main Theorem `deg4_m9_z2_le_one_poly`: pure mathematical statement with zero BTree internals.
  4. Sharpness witness (`h9TruthTable`) & hostile tamper controls:
     * `h9_sharpness_certified`: `H_9` has `f(0)=0`, `f(e_i)=1`, `deg=4`, `hw=224`, `nnz=126`,
       `deg4=29`, exact unique missing pair `{0,1}` (`z_2 = 1`), and Walsh `|W|` spectrum
       `{(0, 460), (64, 48), (128, 4)}`.
     * `control_deg4_z2_tamper_rejected`: negated dual, single-pair restricted dual, and
       wrong-pair support check are all rejected.
-/

import R4C37a.MobiusAndFarkas
import R4C37a.Deg4Z2Data
import R4C37a.Deg4Z2AuxData

namespace R4C37a

/-! ## Section 1: Complete Binary Tree (`BTree`) Möbius / Zeta / Adjoint Algebra -/

/-- Construct a `BTree α n` from a function `f : Nat → α` on `[0, 2^n)`. -/
def BTree.ofFn {α : Type} : (n : Nat) → (Nat → α) → BTree α n
  | 0, f     => .leaf (f 0)
  | n + 1, f => .node (BTree.ofFn n f) (BTree.ofFn n (fun m => f (m + 2 ^ n)))

/-- Index into a `BTree α n` by MSB-first subset mask `m < 2^n`. -/
def BTree.get {α : Type} : {n : Nat} → BTree α n → Nat → α
  | 0, .leaf a, _     => a
  | n + 1, .node l r, m =>
      if m < 2 ^ n then l.get m else r.get (m - 2 ^ n)

theorem BTree.get_ofFn {α : Type} : ∀ (n : Nat) (f : Nat → α) (m : Nat),
    m < 2 ^ n → (BTree.ofFn n f).get m = f m
  | 0, f, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; rfl
  | n + 1, f, m, hm => by
    simp only [BTree.ofFn, BTree.get]
    by_cases hlt : m < 2 ^ n
    · rw [ite_eq_left hlt]
      exact BTree.get_ofFn n f m hlt
    · rw [ite_eq_right hlt]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have hsub : m - 2 ^ n < 2 ^ n := by omega
      rw [BTree.get_ofFn n (fun k => f (k + 2 ^ n)) (m - 2 ^ n) hsub]
      have heq : m - 2 ^ n + 2 ^ n = m := by omega
      rw [heq]

theorem BTree.ext {α : Type} : ∀ {n : Nat} {t1 t2 : BTree α n},
    (∀ m < 2 ^ n, t1.get m = t2.get m) → t1 = t2
  | 0, .leaf a, .leaf b, h => by
    have := h 0 (by decide)
    exact congrArg BTree.leaf this
  | n + 1, .node l1 r1, .node l2 r2, h => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hl : l1 = l2 := BTree.ext fun m hm => by
      have hm' := h m (by omega)
      simp only [BTree.get, ite_eq_left hm] at hm'
      exact hm'
    have hr : r1 = r2 := BTree.ext fun m hm => by
      have hm' := h (m + 2 ^ n) (by omega)
      have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
      simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at hm'
      exact hm'
    rw [hl, hr]

/-- Pointwise addition of integer `BTree`s. -/
def BTree.add : {n : Nat} → BTree Int n → BTree Int n → BTree Int n
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (BTree.add l1 l2) (BTree.add r1 r2)

/-- Pointwise subtraction of integer `BTree`s. -/
def BTree.sub : {n : Nat} → BTree Int n → BTree Int n → BTree Int n
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (BTree.sub l1 l2) (BTree.sub r1 r2)

/-- Exact integer inner product on `BTree Int n`. -/
def BTree.dot : {n : Nat} → BTree Int n → BTree Int n → Int
  | 0, .leaf a, .leaf b => a * b
  | _ + 1, .node l1 r1, .node l2 r2 => BTree.dot l1 l2 + BTree.dot r1 r2

/-- Fast downward Zeta transform: `(zetaDown c)[x] = ∑_{S ⊆ x} c[S]`. -/
def BTree.zetaDown : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf a => .leaf a
  | _ + 1, .node c0 c1 =>
      let z0 := BTree.zetaDown c0
      let z1 := BTree.zetaDown c1
      .node z0 (BTree.add z0 z1)

/-- Fast downward signed Möbius transform (strictly linear top-down, `O(n 2^n)` kernel steps):
`(mobiusDown x)[S] = ∑_{T ⊆ S} (-1)^{|S|-|T|} x[T]`. -/
def BTree.mobiusDown : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf a => .leaf a
  | _ + 1, .node x0 x1 =>
      .node (BTree.mobiusDown x0) (BTree.mobiusDown (BTree.sub x1 x0))

/-- Exact transpose (upward signed Möbius transform):
`(mobiusUp y)[T] = ∑_{S ⊇ T} (-1)^{|S|-|T|} y[S]`. -/
def BTree.mobiusUp : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf a => .leaf a
  | _ + 1, .node y0 y1 =>
      .node (BTree.mobiusUp (BTree.sub y0 y1)) (BTree.mobiusUp y1)

theorem BTree.get_add : ∀ {n : Nat} (a b : BTree Int n) (m : Nat),
    (BTree.add a b).get m = a.get m + b.get m
  | 0, .leaf _, .leaf _, _ => rfl
  | n + 1, .node l1 r1, .node l2 r2, m => by
    simp only [BTree.add, BTree.get]
    split
    · exact BTree.get_add l1 l2 m
    · exact BTree.get_add r1 r2 (m - 2 ^ n)

theorem BTree.get_sub : ∀ {n : Nat} (a b : BTree Int n) (m : Nat),
    (BTree.sub a b).get m = a.get m - b.get m
  | 0, .leaf _, .leaf _, _ => rfl
  | n + 1, .node l1 r1, .node l2 r2, m => by
    simp only [BTree.sub, BTree.get]
    split
    · exact BTree.get_sub l1 l2 m
    · exact BTree.get_sub r1 r2 (m - 2 ^ n)

theorem BTree.dot_sub_right : ∀ {n : Nat} (y a b : BTree Int n),
    BTree.dot y (BTree.sub a b) = BTree.dot y a - BTree.dot y b
  | 0, .leaf y, .leaf a, .leaf b => by simp only [BTree.dot, BTree.sub, Int.mul_sub]
  | _ + 1, .node yl yr, .node al ar, .node bl br => by
    simp only [BTree.dot, BTree.sub, BTree.dot_sub_right yl al bl, BTree.dot_sub_right yr ar br]
    omega

theorem BTree.dot_sub_left : ∀ {n : Nat} (a b x : BTree Int n),
    BTree.dot (BTree.sub a b) x = BTree.dot a x - BTree.dot b x
  | 0, .leaf a, .leaf b, .leaf x => by simp only [BTree.dot, BTree.sub, Int.sub_mul]
  | _ + 1, .node al ar, .node bl br, .node xl xr => by
    simp only [BTree.dot, BTree.sub, BTree.dot_sub_left al bl xl, BTree.dot_sub_left ar br xr]
    omega

theorem BTree.sub_sub_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.sub (BTree.sub a b) (BTree.sub c d) = BTree.sub (BTree.sub a c) (BTree.sub b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.sub]; congr 1; omega
  | _ + 1, .node al ar, .node bl br, .node cl cr, .node dl dr => by
    simp only [BTree.sub, BTree.sub_sub_distrib al bl cl dl, BTree.sub_sub_distrib ar br cr dr]

theorem BTree.mobiusUp_sub : ∀ {n : Nat} (a b : BTree Int n),
    BTree.mobiusUp (BTree.sub a b) = BTree.sub (BTree.mobiusUp a) (BTree.mobiusUp b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.mobiusUp, BTree.sub_sub_distrib,
               BTree.mobiusUp_sub (BTree.sub a0 a1) (BTree.sub b0 b1), BTree.mobiusUp_sub a1 b1]

/-- Exact linear-algebraic adjoint theorem for `mobiusDown` / `mobiusUp` on ALL `n : Nat`. -/
theorem BTree.dot_mobius_adj : ∀ {n : Nat} (y x : BTree Int n),
    BTree.dot y (BTree.mobiusDown x) = BTree.dot (BTree.mobiusUp y) x
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node y0 y1, .node x0 x1 => by
    simp only [BTree.mobiusDown, BTree.mobiusUp, BTree.dot,
               BTree.dot_mobius_adj y0 x0, BTree.dot_mobius_adj y1 (BTree.sub x1 x0),
               BTree.dot_sub_right, BTree.mobiusUp_sub, BTree.dot_sub_left]
    omega

theorem BTree.sub_add_cancel_left : ∀ {n : Nat} (a b : BTree Int n),
    BTree.sub (BTree.add a b) a = b
  | 0, .leaf a, .leaf b => by simp only [BTree.sub, BTree.add]; congr 1; omega
  | _ + 1, .node al ar, .node bl br => by
    simp only [BTree.sub, BTree.add, BTree.sub_add_cancel_left al bl, BTree.sub_add_cancel_left ar br]

/-- Exact Möbius inversion: `mobiusDown (zetaDown c) = c` for ALL `n : Nat`. -/
theorem BTree.mobiusDown_zetaDown : ∀ {n : Nat} (c : BTree Int n),
    BTree.mobiusDown (BTree.zetaDown c) = c
  | 0, .leaf _ => rfl
  | _ + 1, .node c0 c1 => by
    simp only [BTree.zetaDown, BTree.mobiusDown, BTree.sub_add_cancel_left,
               BTree.mobiusDown_zetaDown c0, BTree.mobiusDown_zetaDown c1]

/-! ## Section 2: Bitmask / `finSumInt` Bridge to Multilinear Evaluation -/

private theorem finSumInt_cast {p q : Nat} (h : p = q) (u : Fin p → Int) (v : Fin q → Int)
    (huv : ∀ i (hi : i < p), u ⟨i, hi⟩ = v ⟨i, h ▸ hi⟩) :
    finSumInt u = finSumInt v := by
  subst h
  exact finSumInt_congr fun i => huv i.val i.isLt

private theorem finSumInt_split_add : ∀ (a b : Nat) (g : Fin (a + b) → Int),
    finSumInt g =
      finSumInt (fun i : Fin a => g ⟨i.val, by omega⟩) +
      finSumInt (fun j : Fin b => g ⟨a + j.val, by omega⟩)
  | 0, b, g => by
    have h0 : finSumInt (fun i : Fin 0 => g ⟨i.val, by omega⟩) = 0 := rfl
    rw [h0, Int.zero_add]
    exact finSumInt_cast (Nat.zero_add b) g (fun j => g ⟨0 + j.val, by omega⟩) (fun i hi => by
      congr 1; apply Fin.ext; dsimp; omega)
  | a + 1, b, g => by
    have hstep : a + 1 + b = (a + b) + 1 := by omega
    have hlhs : finSumInt g =
        g ⟨0, by omega⟩ + finSumInt (fun i : Fin (a + b) => g ⟨i.val + 1, by omega⟩) := by
      rw [finSumInt_cast hstep g (fun i : Fin ((a + b) + 1) => g ⟨i.val, by omega⟩) (fun _ _ => rfl)]
      rfl
    rw [hlhs, finSumInt_split_add a b (fun i : Fin (a + b) => g ⟨i.val + 1, by omega⟩)]
    have h1 : finSumInt (fun i : Fin (a + 1) => g ⟨i.val, by omega⟩) =
        g ⟨0, by omega⟩ + finSumInt (fun i : Fin a => g ⟨i.val + 1, by omega⟩) := rfl
    have h1' : finSumInt (fun i : Fin a => g ⟨(⟨i.val, by omega⟩ : Fin (a + b)).val + 1, by omega⟩) =
        finSumInt (fun i : Fin a => g ⟨i.val + 1, by omega⟩) :=
      finSumInt_congr fun _ => rfl
    have h2 : finSumInt (fun j : Fin b => g ⟨(⟨a + j.val, by omega⟩ : Fin (a + b)).val + 1, by omega⟩) =
        finSumInt (fun j : Fin b => g ⟨a + 1 + j.val, by omega⟩) :=
      finSumInt_congr fun j => congrArg g (Fin.ext (by dsimp; omega))
    rw [h1, h1', h2]; omega

theorem isSubmaskN_iff_testBit : ∀ (n s x : Nat),
    isSubmaskN n s x = true ↔ ∀ i : Nat, i < n → s.testBit i = true → x.testBit i = true
  | 0, _, _ => by simp [isSubmaskN]
  | n + 1, s, x => by
    simp only [isSubmaskN, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               beq_iff_eq, beq_eq_false_iff_ne, isSubmaskN_iff_testBit n (s / 2) (x / 2)]
    constructor
    · rintro ⟨h0, hrest⟩ i hi hsi
      cases i with
      | zero =>
        rw [Nat.testBit_zero] at hsi ⊢
        have hs1 : s % 2 = 1 := by simpa using hsi
        rcases h0 with hne | hx1
        · exact (hne hs1).elim
        · simp [hx1]
      | succ i' =>
        rw [Nat.testBit_succ] at hsi ⊢
        exact hrest i' (by omega) hsi
    · intro hall
      refine ⟨?_, fun i hi hsi => ?_⟩
      · by_cases hs1 : s % 2 = 1
        · right
          have h := hall 0 (by omega) (by rw [Nat.testBit_zero]; simp [hs1])
          rw [Nat.testBit_zero] at h
          simpa using h
        · exact Or.inl hs1
      · have h := hall (i + 1) (by omega) (by rw [Nat.testBit_succ]; exact hsi)
        rw [Nat.testBit_succ] at h
        exact h

private theorem testBit_eq_div_mod (m i : Nat) :
    m.testBit i = decide ((m / 2 ^ i) % 2 = 1) := by
  have h1 : m.testBit i = (m / 2 ^ i).testBit 0 := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  rw [h1, Nat.testBit_zero]

private theorem testBit_add_two_pow_lt {n m i : Nat} (_hm : m < 2 ^ n) (hi : i < n) :
    (m + 2 ^ n).testBit i = m.testBit i := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod]
  have hmul : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv : (m + 2 ^ n) / 2 ^ i = m / 2 ^ i + 2 ^ (n - i) := by
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have heven : 2 ^ (n - i) % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    rw [hk, Nat.pow_succ]; omega
  rw [hdiv]
  have hmod : (m / 2 ^ i + 2 ^ (n - i)) % 2 = (m / 2 ^ i) % 2 := by omega
  rw [hmod]

private theorem testBit_add_two_pow_self {n m : Nat} (hm : m < 2 ^ n) :
    (m + 2 ^ n).testBit n = true := by
  rw [testBit_eq_div_mod]
  have hdiv : (m + 2 ^ n) / 2 ^ n = 1 := by
    rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hm]
  rw [hdiv]; rfl

private theorem testBit_lt_two_pow_self {n m : Nat} (hm : m < 2 ^ n) :
    m.testBit n = false := by
  rw [testBit_eq_div_mod, Nat.div_eq_of_lt hm]; rfl

private theorem isSubmaskN_msb_00 {n s x : Nat} (hs : s < 2 ^ n) (_hx : x < 2 ^ n) :
    isSubmaskN (n + 1) s x = isSubmaskN n s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi; exact h i (by omega) hsi
  · intro h i hi hsi
    by_cases hlt : i < n
    · exact h i hlt hsi
    · have heq : i = n := by omega
      subst heq
      rw [testBit_lt_two_pow_self hs] at hsi; exact absurd hsi (by decide)

private theorem isSubmaskN_msb_10 {n s x : Nat} (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    isSubmaskN (n + 1) (s + 2 ^ n) x = false := by
  cases h : isSubmaskN (n + 1) (s + 2 ^ n) x
  · rfl
  · rw [isSubmaskN_iff_testBit] at h
    have hx1 := h n (by omega) (testBit_add_two_pow_self hs)
    rw [testBit_lt_two_pow_self hx] at hx1
    exact absurd hx1 (by decide)

private theorem isSubmaskN_msb_01 {n s x : Nat} (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    isSubmaskN (n + 1) s (x + 2 ^ n) = isSubmaskN n s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi
    have := h i (by omega) hsi
    rwa [testBit_add_two_pow_lt hx hi] at this
  · intro h i hi hsi
    by_cases hlt : i < n
    · rw [testBit_add_two_pow_lt hx hlt]; exact h i hlt hsi
    · have heq : i = n := by omega
      subst heq
      rw [testBit_lt_two_pow_self hs] at hsi; exact absurd hsi (by decide)

private theorem isSubmaskN_msb_11 {n s x : Nat} (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    isSubmaskN (n + 1) (s + 2 ^ n) (x + 2 ^ n) = isSubmaskN n s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi
    have h1 : (s + 2 ^ n).testBit i = true := by rw [testBit_add_two_pow_lt hs hi]; exact hsi
    have h2 := h i (by omega) h1
    rwa [testBit_add_two_pow_lt hx hi] at h2
  · intro h i hi hsi
    by_cases hlt : i < n
    · rw [testBit_add_two_pow_lt hs hlt] at hsi
      rw [testBit_add_two_pow_lt hx hlt]; exact h i hlt hsi
    · have heq : i = n := by omega
      subst heq; exact testBit_add_two_pow_self hx

/-- Exact equivalence between `BTree.zetaDown` and `finSumInt` multilinear evaluation! -/
theorem BTree.zetaDown_get : ∀ {n : Nat} (c : BTree Int n) (x : Nat), x < 2 ^ n →
    (BTree.zetaDown c).get x =
      finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val x then c.get s.val else 0)
  | 0, .leaf a, x, hx => by
    have h0 : x = 0 := by omega
    subst h0
    simp [BTree.zetaDown, BTree.get, finSumInt, isSubmaskN]
  | n + 1, .node c0 c1, x, hx => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hsplit : ∀ (g : Fin (2 ^ (n + 1)) → Int),
        finSumInt g =
          finSumInt (fun s : Fin (2 ^ n) => g ⟨s.val, by omega⟩) +
          finSumInt (fun s : Fin (2 ^ n) => g ⟨2 ^ n + s.val, by omega⟩) := by
      intro g
      rw [finSumInt_cast hpow g (fun i : Fin (2 ^ n + 2 ^ n) => g ⟨i.val, by omega⟩) (fun _ _ => rfl),
          finSumInt_split_add]
    rw [hsplit]
    by_cases hlt : x < 2 ^ n
    · have hlhs : (BTree.zetaDown (.node c0 c1)).get x = (BTree.zetaDown c0).get x := by
        simp only [BTree.zetaDown, BTree.get, ite_eq_left hlt]
      rw [hlhs, BTree.zetaDown_get c0 x hlt]
      have hlo : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) s.val x then (BTree.node c0 c1).get s.val else 0) =
          finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val x then c0.get s.val else 0) :=
        finSumInt_congr fun s => by
          rw [isSubmaskN_msb_00 s.isLt hlt]; simp only [BTree.get, ite_eq_left s.isLt]
      have hhi : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 ^ n + s.val) x then (BTree.node c0 c1).get (2 ^ n + s.val) else 0) = 0 := by
        refine (finSumInt_congr fun s => ?_).trans finSumInt_zero
        have heq : 2 ^ n + s.val = s.val + 2 ^ n := Nat.add_comm _ _
        rw [heq, isSubmaskN_msb_10 s.isLt hlt]; rfl
      rw [hlo, hhi]; omega
    · have hlhs : (BTree.zetaDown (.node c0 c1)).get x =
          (BTree.zetaDown c0).get (x - 2 ^ n) + (BTree.zetaDown c1).get (x - 2 ^ n) := by
        simp only [BTree.zetaDown, BTree.get, ite_eq_right hlt, BTree.get_add]
      have hx' : x - 2 ^ n < 2 ^ n := by omega
      have hx_eq : x = (x - 2 ^ n) + 2 ^ n := by omega
      rw [hlhs, BTree.zetaDown_get c0 (x - 2 ^ n) hx', BTree.zetaDown_get c1 (x - 2 ^ n) hx']
      have hlo : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) s.val x then (BTree.node c0 c1).get s.val else 0) =
          finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val (x - 2 ^ n) then c0.get s.val else 0) :=
        finSumInt_congr fun s => by
          have hsm : isSubmaskN (n + 1) s.val x = isSubmaskN n s.val (x - 2 ^ n) := by
            conv => lhs; rw [hx_eq]
            exact isSubmaskN_msb_01 s.isLt hx'
          rw [hsm]; simp only [BTree.get, ite_eq_left s.isLt]
      have hhi : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 ^ n + s.val) x then (BTree.node c0 c1).get (2 ^ n + s.val) else 0) =
          finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val (x - 2 ^ n) then c1.get s.val else 0) :=
        finSumInt_congr fun s => by
          have heq : 2 ^ n + s.val = s.val + 2 ^ n := Nat.add_comm _ _
          have hnot : ¬ (s.val + 2 ^ n < 2 ^ n) := by omega
          have hsm : isSubmaskN (n + 1) (2 ^ n + s.val) x = isSubmaskN n s.val (x - 2 ^ n) := by
            conv => lhs; rw [heq, hx_eq]
            exact isSubmaskN_msb_11 s.isLt hx'
          rw [hsm, heq]; simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel]
      rw [hlo, hhi]

theorem popcountN_lt_pow : ∀ (n m : Nat), m < 2 ^ n → popcountN (n + 1) m = popcountN n m
  | 0, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; rfl
  | n + 1, m, hm => by
    have hdiv : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    conv => lhs; unfold popcountN
    conv => rhs; unfold popcountN
    rw [popcountN_lt_pow n (m / 2) hdiv]

theorem popcountN_add_pow : ∀ (n m : Nat), m < 2 ^ n →
    popcountN (n + 1) (m + 2 ^ n) = popcountN n m + 1
  | 0, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; rfl
  | n + 1, m, hm => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : m / 2 < 2 ^ n := by rw [hpow] at hm; omega
    have hmod : (m + 2 ^ (n + 1)) % 2 = m % 2 := by rw [hpow]; omega
    have hq : (m + 2 ^ (n + 1)) / 2 = m / 2 + 2 ^ n := by rw [hpow]; omega
    conv => lhs; unfold popcountN
    conv => rhs; unfold popcountN
    rw [hmod, hq, popcountN_add_pow n (m / 2) hdiv]
    omega

/-- Exact identity expressing `popcountN n m` as `finSumInt` of `m.testBit i`. -/
theorem popcountN_eq_finSumInt : ∀ (n m : Nat),
    (popcountN n m : Int) = finSumInt (fun i : Fin n => if m.testBit i.val then 1 else 0)
  | 0, _ => rfl
  | n + 1, m => by
    unfold popcountN
    simp only [finSumInt, Nat.testBit_zero]
    have ih := popcountN_eq_finSumInt n (m / 2)
    have htail : finSumInt (fun i : Fin n => if m.testBit i.succ.val then (1 : Int) else 0) =
        finSumInt (fun i : Fin n => if (m / 2).testBit i.val then 1 else 0) :=
      finSumInt_congr fun i => by simp only [Fin.val_succ, Nat.testBit_succ]
    rw [htail, ← ih]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega

/-! ## Section 3: Depth-0 Support & Upper-Bound Soundness on `BTree` -/

/-- Recursive check that every nonzero leaf of `y` lies in `{S | p S = true}`. -/
def BTree.checkSupport (p : Nat → Bool) : {n : Nat} → Nat → BTree Int n → Bool
  | 0, base, .leaf yv => (yv == 0) || p base
  | n + 1, base, .node l r =>
      BTree.checkSupport p base l && BTree.checkSupport p (base + 2 ^ n) r

theorem BTree.dot_eq_zero_of_checkSupport (p : Nat → Bool) :
    ∀ {n : Nat} (base : Nat) (y c : BTree Int n),
      BTree.checkSupport p base y = true →
      (∀ m < 2 ^ n, p (base + m) = true → c.get m = 0) →
      BTree.dot y c = 0
  | 0, base, .leaf yv, .leaf cv, hsupp, hc => by
    simp only [BTree.checkSupport, Bool.or_eq_true, beq_iff_eq] at hsupp
    simp only [BTree.dot]
    rcases hsupp with rfl | hp
    · simp
    · have h0 := hc 0 (by decide) (by simpa using hp)
      simp only [BTree.get] at h0
      rw [h0]; simp
  | n + 1, base, .node yl yr, .node cl cr, hsupp, hc => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [BTree.checkSupport, Bool.and_eq_true] at hsupp
    simp only [BTree.dot]
    have hL := BTree.dot_eq_zero_of_checkSupport p base yl cl hsupp.1 fun m hm hp => by
      have h := hc m (by omega) hp
      simp only [BTree.get, ite_eq_left hm] at h
      exact h
    have hR := BTree.dot_eq_zero_of_checkSupport p (base + 2 ^ n) yr cr hsupp.2 fun m hm hp => by
      have h := hc (m + 2 ^ n) (by omega) (by
        have heq : base + (m + 2 ^ n) = base + 2 ^ n + m := by omega
        rw [heq]; exact hp)
      have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
      simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h
      exact h
    rw [hL, hR]; rfl

/-- Exact upper bound on `dot c x` over all `x ∈ [0,1]^{2^n}` with `x(0)=0, x(e_i)=1`. -/
def BTree.ubTree : {n : Nat} → Nat → BTree Int n → Int
  | 0, wt, .leaf cv =>
      if wt == 0 then 0
      else if wt == 1 then cv
      else if 0 < cv then cv else 0
  | _ + 1, wt, .node l r =>
      BTree.ubTree wt l + BTree.ubTree (wt + 1) r

theorem BTree.dot_le_ubTree : ∀ {n : Nat} (wt : Nat) (c x : BTree Int n),
    (∀ m < 2 ^ n, wt + popcountN n m = 0 → x.get m = 0) →
    (∀ m < 2 ^ n, wt + popcountN n m = 1 → x.get m = 1) →
    (∀ m < 2 ^ n, 0 ≤ x.get m ∧ x.get m ≤ 1) →
    BTree.dot c x ≤ BTree.ubTree wt c
  | 0, wt, .leaf cv, .leaf xv, h0, h1, h01 => by
    simp only [BTree.dot, BTree.ubTree]
    by_cases hw0 : wt = 0
    · simp only [hw0, beq_self_eq_true, ↓reduceIte]
      have hx0 := h0 0 (by decide) (by simp [hw0, popcountN])
      simp only [BTree.get] at hx0
      rw [hx0]; simp
    · have hne0 : (wt == 0) = false := beq_false_of_ne hw0
      simp only [hne0]
      by_cases hw1 : wt = 1
      · simp only [hw1, beq_self_eq_true, ↓reduceIte]
        have hx1 := h1 0 (by decide) (by simp [hw1, popcountN])
        simp only [BTree.get] at hx1
        rw [hx1, Int.mul_one]; exact Int.le_refl _
      · have hne1 : (wt == 1) = false := beq_false_of_ne hw1
        simp only [hne1]
        have hb := h01 0 (by decide)
        simp only [BTree.get] at hb
        have hcase : xv = 0 ∨ xv = 1 := by omega
        rcases hcase with rfl | rfl
        · simp; split <;> omega
        · simp; split <;> omega
  | n + 1, wt, .node cl cr, .node xl xr, h0, h1, h01 => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [BTree.dot, BTree.ubTree]
    have hL := BTree.dot_le_ubTree wt cl xl
      (fun m hm hw => by
        have h := h0 m (by omega) (by rw [popcountN_lt_pow n m hm]; exact hw)
        simp only [BTree.get, ite_eq_left hm] at h; exact h)
      (fun m hm hw => by
        have h := h1 m (by omega) (by rw [popcountN_lt_pow n m hm]; exact hw)
        simp only [BTree.get, ite_eq_left hm] at h; exact h)
      (fun m hm => by
        have h := h01 m (by omega)
        simp only [BTree.get, ite_eq_left hm] at h; exact h)
    have hR := BTree.dot_le_ubTree (wt + 1) cr xr
      (fun m hm hw => by
        have h := h0 (m + 2 ^ n) (by omega) (by rw [popcountN_add_pow n m hm]; omega)
        have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
        simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h; exact h)
      (fun m hm hw => by
        have h := h1 (m + 2 ^ n) (by omega) (by rw [popcountN_add_pow n m hm]; omega)
        have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
        simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h; exact h)
      (fun m hm => by
        have h := h01 (m + 2 ^ n) (by omega)
        have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
        simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h; exact h)
    omega

/-! ## Section 4: Canonical Case Refutations (Disjoint `{0,1},{2,3}` & Adjacent `{0,1},{1,2}`) -/

/-- Support predicate for forbidden monomials: `|S| ≥ 5`, or `|S| = 4` containing pair `p1` or `p2`. -/
def isForbiddenMask9 (p1 p2 S : Nat) : Bool :=
  (5 ≤ popcountN 9 S) || ((popcountN 9 S == 4) && (isSubmaskN 9 p1 S || isSubmaskN 9 p2 S))

/-- Exact kernel verification of Case 1 (disjoint pairs `{0,1}` mask `3`, `{2,3}` mask `12`):
support matches forbidden rows and `ubTree 0 (mobiusUp dualY_disjoint) = -894 < 0`. -/
theorem cert_disjoint_01_23 :
    BTree.checkSupport (isForbiddenMask9 3 12) 0 dualY_disjoint = true ∧
    BTree.ubTree 0 (BTree.mobiusUp dualY_disjoint) = -894 := by
  decide

/-- Exact kernel verification of Case 2 (adjacent pairs `{0,1}` mask `3`, `{1,2}` mask `6`):
support matches forbidden rows and `ubTree 0 (mobiusUp dualY_adjacent) = -204 < 0`. -/
theorem cert_adjacent_01_12 :
    BTree.checkSupport (isForbiddenMask9 3 6) 0 dualY_adjacent = true ∧
    BTree.ubTree 0 (BTree.mobiusUp dualY_adjacent) = -204 := by
  decide

private theorem popcountN_eq_zero_iff : ∀ (n m : Nat), m < 2 ^ n → (popcountN n m = 0 ↔ m = 0)
  | 0, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; simp [popcountN]
  | n + 1, m, hm => by
    have hdiv : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    unfold popcountN
    have ih := popcountN_eq_zero_iff n (m / 2) hdiv
    constructor
    · intro h
      have h1 : m % 2 = 0 := by omega
      have h2 : popcountN n (m / 2) = 0 := by omega
      have h3 : m / 2 = 0 := ih.mp h2
      omega
    · intro h; subst h; simp [ih.mpr rfl]

private theorem popcountN_eq_one_imp : ∀ (n m : Nat), m < 2 ^ n → popcountN n m = 1 →
    ∃ i : Fin n, m = 2 ^ i.val
  | 0, m, hm, hp => by
    have h0 : m = 0 := by omega
    subst h0; simp [popcountN] at hp
  | n + 1, m, hm, hp => by
    have hdiv : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    unfold popcountN at hp
    by_cases hmod : m % 2 = 1
    · have h0 : popcountN n (m / 2) = 0 := by omega
      have hd0 : m / 2 = 0 := (popcountN_eq_zero_iff n (m / 2) hdiv).mp h0
      exact ⟨⟨0, Nat.zero_lt_succ n⟩, by simp; omega⟩
    · have hmod0 : m % 2 = 0 := by omega
      have h1 : popcountN n (m / 2) = 1 := by omega
      obtain ⟨i, hi⟩ := popcountN_eq_one_imp n (m / 2) hdiv h1
      exact ⟨i.succ, by simp only [Fin.succ, Nat.pow_succ]; omega⟩

/-- Core refutation engine: given any `dualY` certified on `(p1, p2)` with `ubTree < 0`,
no `{0,1}`-valued degree-`≤ 4` function with `f(0)=0, f(e_i)=1` can miss both `p1` and `p2`. -/
private theorem refute_canonical_pair
    (p1 p2 : Nat) (dualY : BTree Int 9)
    (hsupp : BTree.checkSupport (isForbiddenMask9 p1 p2) 0 dualY = true)
    (hub : BTree.ubTree 0 (BTree.mobiusUp dualY) < 0)
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (hforb : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        (isSubmaskN 9 p1 s.val = true ∨ isSubmaskN 9 p2 s.val = true) → coef s = 0) :
    False := by
  let xT : BTree Int 9 := BTree.ofFn 9 f
  let cT : BTree Int 9 := BTree.ofFn 9 (fun s => if h : s < 512 then coef ⟨s, h⟩ else 0)
  have hzeta : BTree.zetaDown cT = xT := by
    apply BTree.ext
    intro m hm
    rw [BTree.zetaDown_get cT m hm, BTree.get_ofFn 9 f m hm, heval m hm]
    apply finSumInt_congr
    intro s
    split
    · rw [BTree.get_ofFn 9 _ s.val s.isLt, dite_eq_left s.isLt]
    · rfl
  have hmob : BTree.mobiusDown xT = cT := by
    rw [← hzeta, BTree.mobiusDown_zetaDown]
  have hzero : BTree.dot dualY (BTree.mobiusDown xT) = 0 := by
    rw [hmob]
    apply BTree.dot_eq_zero_of_checkSupport (isForbiddenMask9 p1 p2) 0 dualY cT hsupp
    intro m hm hp
    simp only [Nat.zero_add, isForbiddenMask9, Bool.or_eq_true, Bool.and_eq_true,
               decide_eq_true_eq, beq_iff_eq] at hp
    rw [BTree.get_ofFn 9 _ m hm, dite_eq_left hm]
    rcases hp with h5 | ⟨h4, hp12⟩
    · exact hdeg ⟨m, hm⟩ (by dsimp only; omega)
    · exact hforb ⟨m, hm⟩ h4 hp12
  have hadj : BTree.dot (BTree.mobiusUp dualY) xT = 0 := by
    rw [← BTree.dot_mobius_adj, hzero]
  have hle : BTree.dot (BTree.mobiusUp dualY) xT ≤ BTree.ubTree 0 (BTree.mobiusUp dualY) := by
    apply BTree.dot_le_ubTree 0 (BTree.mobiusUp dualY) xT
    · intro m hm hw
      rw [Nat.zero_add] at hw
      have hm0 := (popcountN_eq_zero_iff 9 m hm).mp hw
      rw [BTree.get_ofFn 9 f m hm, hm0, hf0]
    · intro m hm hw
      rw [Nat.zero_add] at hw
      obtain ⟨i, rfl⟩ := popcountN_eq_one_imp 9 m hm hw
      rw [BTree.get_ofFn 9 f (2 ^ i.val) hm, hfe i]
    · intro m hm
      rw [BTree.get_ofFn 9 f m hm]
      rcases hbool m hm with h | h <;> omega
  omega

/-- Canonical Case 1 refutation: no degree-`≤ 4` full-sensitivity 9-bit Boolean function
can miss both `{0, 1}` and `{2, 3}` from its degree-4 monomials. -/
theorem refute_disjoint_01_23
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (hforb : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        (isSubmaskN 9 3 s.val = true ∨ isSubmaskN 9 12 s.val = true) → coef s = 0) :
    False :=
  refute_canonical_pair 3 12 dualY_disjoint cert_disjoint_01_23.1
    (by rw [cert_disjoint_01_23.2]; decide) f coef hbool hf0 hfe hdeg heval hforb

/-- Canonical Case 2 refutation: no degree-`≤ 4` full-sensitivity 9-bit Boolean function
can miss both `{0, 1}` and `{1, 2}` from its degree-4 monomials. -/
theorem refute_adjacent_01_12
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (hforb : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        (isSubmaskN 9 3 s.val = true ∨ isSubmaskN 9 6 s.val = true) → coef s = 0) :
    False :=
  refute_canonical_pair 3 6 dualY_adjacent cert_adjacent_01_12.1
    (by rw [cert_adjacent_01_12.2]; decide) f coef hbool hf0 hfe hdeg heval hforb

/-! ## Section 5: Symbolic `S_9` Coordinate-Swap Symmetry & Unsymmetrized Main Theorem -/

/-- Action of a transposition `swapFin9 p q` on `Fin 9`. -/
def swapFin9 (p q i : Fin 9) : Fin 9 :=
  if i == p then q else if i == q then p else i

/-- Swap coordinates `p` and `q` in a bitmask `m` via exact bitwise XOR. -/
def swapBit9 (p q : Fin 9) (m : Nat) : Nat :=
  if m.testBit p.val == m.testBit q.val then m
  else m ^^^ (2 ^ p.val ||| 2 ^ q.val)

private theorem swapFin9_self_inv (p q i : Fin 9) : swapFin9 p q (swapFin9 p q i) = i := by
  have h : ∀ (a b k : Fin 9), swapFin9 a b (swapFin9 a b k) = k := by decide
  exact h p q i

private theorem swapBit9_testBit_any (p q : Fin 9) (m i : Nat) :
    (swapBit9 p q m).testBit i =
      if i = p.val then m.testBit q.val
      else if i = q.val then m.testBit p.val
      else m.testBit i := by
  unfold swapBit9
  by_cases hsame : m.testBit p.val = m.testBit q.val
  · rw [ite_eq_left (beq_iff_eq.mpr hsame)]
    by_cases hp : i = p.val
    · rw [ite_eq_left hp, hp, hsame]
    · rw [ite_eq_right hp]
      by_cases hq : i = q.val
      · rw [ite_eq_left hq, hq, ← hsame]
      · rw [ite_eq_right hq]
  · have hne_b : (m.testBit p.val == m.testBit q.val) = false := beq_false_of_ne hsame
    rw [ite_eq_right (by simp [hne_b])]
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hp : i = p.val
    · rw [ite_eq_left hp, hp]
      simp only [decide_true, Bool.true_or]
      cases hpv : m.testBit p.val <;> cases hqv : m.testBit q.val <;> simp_all
    · rw [ite_eq_right hp]
      have hpf : decide (p.val = i) = false := decide_eq_false (Ne.symm hp)
      rw [hpf, Bool.false_or]
      by_cases hq : i = q.val
      · rw [ite_eq_left hq, hq]
        simp only [decide_true]
        cases hpv : m.testBit p.val <;> cases hqv : m.testBit q.val <;> simp_all
      · rw [ite_eq_right hq]
        have hqf : decide (q.val = i) = false := decide_eq_false (Ne.symm hq)
        rw [hqf, Bool.xor_false]

private theorem swapBit9_testBit_fin (p q i : Fin 9) (m : Nat) :
    (swapBit9 p q m).testBit i.val = m.testBit (swapFin9 p q i).val := by
  rw [swapBit9_testBit_any]
  by_cases hp : i = p
  · subst hp
    have hsw : swapFin9 i q i = q := by simp [swapFin9]
    rw [ite_eq_left rfl, hsw]
  · have hpv : i.val ≠ p.val := fun h => hp (Fin.ext h)
    rw [ite_eq_right hpv]
    by_cases hq : i = q
    · subst hq
      have hsw : swapFin9 p i i = p := by simp [swapFin9, beq_false_of_ne hp]
      rw [ite_eq_left rfl, hsw]
    · have hqv : i.val ≠ q.val := fun h => hq (Fin.ext h)
      have hsw : swapFin9 p q i = i := by simp [swapFin9, beq_false_of_ne hp, beq_false_of_ne hq]
      rw [ite_eq_right hqv, hsw]

private theorem swapBit9_lt (p q : Fin 9) (m : Fin 512) : swapBit9 p q m.val < 512 := by
  change swapBit9 p q m.val < 2 ^ 9
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [swapBit9_testBit_any]
  have hne1 : i ≠ p.val := by omega
  have hne2 : i ≠ q.val := by omega
  rw [ite_eq_right hne1, ite_eq_right hne2]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem swapBit9_invol (p q : Fin 9) (m : Nat) :
    swapBit9 p q (swapBit9 p q m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [swapBit9_testBit_any, swapBit9_testBit_any, swapBit9_testBit_any, swapBit9_testBit_any]
  by_cases hp : i = p.val
  · subst hp
    by_cases hpq : p.val = q.val
    · rw [← hpq]; simp
    · simp [Ne.symm hpq]
  · by_cases hq : i = q.val
    · subst hq
      simp [hp]
    · simp [hp, hq]

private theorem swapBit9_zero (p q : Fin 9) : swapBit9 p q 0 = 0 := by
  unfold swapBit9; simp [Nat.zero_testBit]

private theorem swapBit9_pow2 (p q i : Fin 9) :
    swapBit9 p q (2 ^ i.val) = 2 ^ (swapFin9 p q i).val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [swapBit9_testBit_any, Nat.testBit_two_pow, Nat.testBit_two_pow,
      Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hkp : k = p.val
  · subst hkp
    rw [ite_eq_left rfl]
    by_cases hiq : i = q
    · subst hiq
      have hsw : swapFin9 p i i = p := by
        dsimp only [swapFin9]
        by_cases h : i = p
        · subst h; simp
        · simp [beq_false_of_ne h]
      rw [hsw]; simp
    · have hne1 : i.val ≠ q.val := fun h => hiq (Fin.ext h)
      have hne2 : (swapFin9 p q i).val ≠ p.val := by
        intro h
        have heq : swapFin9 p q i = p := Fin.ext h
        have hback := congrArg (swapFin9 p q) heq
        rw [swapFin9_self_inv] at hback
        have hsp : swapFin9 p q p = q := by simp [swapFin9]
        rw [hsp] at hback
        exact hiq hback
      simp [hne1, hne2]
  · rw [ite_eq_right hkp]
    by_cases hkq : k = q.val
    · subst hkq
      rw [ite_eq_left rfl]
      by_cases hip : i = p
      · subst hip
        have hsw : swapFin9 i q i = q := by simp [swapFin9]
        rw [hsw]; simp
      · have hne1 : i.val ≠ p.val := fun h => hip (Fin.ext h)
        have hne2 : (swapFin9 p q i).val ≠ q.val := by
          intro h
          have heq : swapFin9 p q i = q := Fin.ext h
          have hback := congrArg (swapFin9 p q) heq
          rw [swapFin9_self_inv] at hback
          have hsq : swapFin9 p q q = p := by
            dsimp only [swapFin9]
            by_cases h : q = p
            · subst h; simp
            · simp [beq_false_of_ne h]
          rw [hsq] at hback
          exact hip hback
        simp [hne1, hne2]
    · rw [ite_eq_right hkq]
      by_cases hik : i.val = k
      · have hne1 : i ≠ p := fun h => hkp (by rw [← hik, h])
        have hne2 : i ≠ q := fun h => hkq (by rw [← hik, h])
        have hsw : swapFin9 p q i = i := by
          simp [swapFin9, beq_false_of_ne hne1, beq_false_of_ne hne2]
        rw [hsw, hik]
      · have hne2 : (swapFin9 p q i).val ≠ k := by
          intro h
          dsimp only [swapFin9] at h
          by_cases h1 : i = p
          · subst h1; simp at h; exact hkq h.symm
          · by_cases h2 : i = q
            · subst h2; simp [beq_false_of_ne h1] at h; exact hkp h.symm
            · simp [beq_false_of_ne h1, beq_false_of_ne h2] at h; exact hik h
        simp [hik, hne2]

/-- A transposition / involution on `Fin n` preserves `finSumInt`. -/
private theorem finSumInt_invol_perm {n : Nat} (σ : Fin n → Fin n)
    (hinvol : ∀ i, σ (σ i) = i) (g : Fin n → Int) :
    finSumInt (fun i => g (σ i)) = finSumInt g := by
  have hdelta : ∀ (m : Nat) (k : Fin m) (val : Int),
      finSumInt (fun i : Fin m => if i = k then val else 0) = val := by
    intro m
    induction m with
    | zero => intro k; exact Fin.elim0 k
    | succ m ih =>
      intro k val
      simp only [finSumInt]
      cases k using Fin.cases with
      | zero =>
        have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
        rw [ite_eq_left h0]
        have hz : finSumInt (fun i : Fin m => if i.succ = 0 then val else 0) = 0 := by
          refine (finSumInt_congr fun i => ?_).trans finSumInt_zero
          have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
          exact ite_eq_right hne
        rw [hz]; omega
      | succ k' =>
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := by
          intro h; exact Fin.succ_ne_zero k' h.symm
        rw [ite_eq_right hne]
        have hstep : finSumInt (fun i : Fin m => if i.succ = k'.succ then val else 0) =
            finSumInt (fun i : Fin m => if i = k' then val else 0) :=
          finSumInt_congr fun i => by
            by_cases h : i = k'
            · subst h; simp
            · have hs : i.succ ≠ k'.succ := fun heq => h (Fin.succ_inj.mp heq)
              simp [h, hs]
        rw [hstep, ih k' val]; omega
  calc finSumInt (fun i => g (σ i))
      = finSumInt (fun i => finSumInt (fun j => if j = σ i then g (σ i) else 0)) := by
          exact finSumInt_congr fun i => (hdelta n (σ i) (g (σ i))).symm
    _ = finSumInt (fun j => finSumInt (fun i => if j = σ i then g (σ i) else 0)) :=
          finSumInt_comm _
    _ = finSumInt (fun j => finSumInt (fun i => if i = σ j then g j else 0)) := by
          apply finSumInt_congr; intro j; apply finSumInt_congr; intro i
          by_cases h : i = σ j
          · subst h; rw [hinvol j]; simp
          · have h2 : j ≠ σ i := fun heq => h (by rw [heq, hinvol i])
            simp [h, h2]
    _ = finSumInt g := by
          exact finSumInt_congr fun j => hdelta n (σ j) (g j)

private theorem swapBit9_popcount (p q : Fin 9) (m : Nat) :
    popcountN 9 (swapBit9 p q m) = popcountN 9 m := by
  have hint : (popcountN 9 (swapBit9 p q m) : Int) = (popcountN 9 m : Int) := by
    rw [popcountN_eq_finSumInt, popcountN_eq_finSumInt]
    have hcongr : finSumInt (fun i : Fin 9 => if (swapBit9 p q m).testBit i.val then (1 : Int) else 0) =
        finSumInt (fun i : Fin 9 => if m.testBit (swapFin9 p q i).val then 1 else 0) :=
      finSumInt_congr fun i => by rw [swapBit9_testBit_fin]
    rw [hcongr]
    exact finSumInt_invol_perm (swapFin9 p q) (swapFin9_self_inv p q)
      (fun i : Fin 9 => if m.testBit i.val then 1 else 0)
  omega

private theorem swapBit9_submask (p q : Fin 9) (s x : Nat) :
    isSubmaskN 9 (swapBit9 p q s) (swapBit9 p q x) = isSubmaskN 9 s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi
    let fi : Fin 9 := ⟨i, hi⟩
    let gj : Fin 9 := swapFin9 p q fi
    have hs' : (swapBit9 p q s).testBit gj.val = true := by
      rw [swapBit9_testBit_fin, swapFin9_self_inv]; exact hsi
    have hx' := h gj.val gj.isLt hs'
    rwa [swapBit9_testBit_fin, swapFin9_self_inv] at hx'
  · intro h i hi hsi
    let fi : Fin 9 := ⟨i, hi⟩
    rw [swapBit9_testBit_fin p q fi s] at hsi
    rw [swapBit9_testBit_fin p q fi x]
    exact h (swapFin9 p q fi).val (swapFin9 p q fi).isLt hsi

/-- Helper: apply a coordinate swap `(p, q)` to `(f, coef)` preserving ALL hypotheses! -/
private theorem swap_preserves_model
    (p q : Fin 9) (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0)) :
    let f' : Nat → Int := fun m => f (swapBit9 p q m)
    let coef' : Fin 512 → Int := fun s => coef ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩
    (∀ m < 512, f' m = 0 ∨ f' m = 1) ∧
    (f' 0 = 0) ∧
    (∀ i : Fin 9, f' (2 ^ i.val) = 1) ∧
    (∀ s : Fin 512, 4 < popcountN 9 s.val → coef' s = 0) ∧
    (∀ x < 512, f' x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef' s else 0)) := by
  intro f' coef'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact hbool (swapBit9 p q m) (swapBit9_lt p q ⟨m, hm⟩)
  · dsimp only [f']; rw [swapBit9_zero]; exact hf0
  · intro i
    dsimp only [f']
    rw [swapBit9_pow2]
    exact hfe (swapFin9 p q i)
  · intro s hs
    dsimp only [coef']
    apply hdeg
    simpa [swapBit9_popcount] using hs
  · intro x hx
    dsimp only [f', coef']
    let xf : Fin 512 := ⟨x, hx⟩
    rw [heval (swapBit9 p q x) (swapBit9_lt p q xf)]
    let σ : Fin 512 → Fin 512 := fun s => ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩
    have hinvol : ∀ s : Fin 512, σ (σ s) = s := fun s => Fin.ext (swapBit9_invol p q s.val)
    rw [← finSumInt_invol_perm σ hinvol]
    apply finSumInt_congr
    intro s
    rw [swapBit9_submask p q s.val x]

private theorem pair_missing_after_swap
    (p q u v : Fin 9) (coef : Fin 512 → Int)
    (hmiss : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit u.val = true → s.val.testBit v.val = true → coef s = 0) :
    ∀ s : Fin 512, popcountN 9 s.val = 4 →
      s.val.testBit (swapFin9 p q u).val = true →
      s.val.testBit (swapFin9 p q v).val = true →
      coef ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩ = 0 := by
  intro s hs hu hv
  let s' : Fin 512 := ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩
  apply hmiss s'
  · exact swapBit9_popcount p q s.val ▸ hs
  · rw [swapBit9_testBit_fin]; exact hu
  · rw [swapBit9_testBit_fin]; exact hv

private theorem submask_pair_iff_testBit (u v : Fin 9) (huv : u ≠ v) (s : Nat) :
    isSubmaskN 9 (2 ^ u.val + 2 ^ v.val) s = true ↔
      s.testBit u.val = true ∧ s.testBit v.val = true := by
  have hbit : ∀ i : Nat, i < 9 →
      (2 ^ u.val + 2 ^ v.val).testBit i = (decide (i = u.val) || decide (i = v.val)) := by
    have hall : ∀ (a b c : Fin 9), a ≠ b →
        (2 ^ a.val + 2 ^ b.val).testBit c.val = (decide (c.val = a.val) || decide (c.val = b.val)) := by
      decide
    intro i hi
    exact hall u v ⟨i, hi⟩ huv
  rw [isSubmaskN_iff_testBit]
  constructor
  · intro h
    refine ⟨h u.val u.isLt ?_, h v.val v.isLt ?_⟩
    · rw [hbit u.val u.isLt]; simp
    · rw [hbit v.val v.isLt]; simp
  · rintro ⟨hu, hv⟩ i hi hbi
    rw [hbit i hi, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbi
    rcases hbi with rfl | rfl
    · exact hu
    · exact hv

private theorem swapFin9_inj (p q x y : Fin 9) (hxy : x ≠ y) : swapFin9 p q x ≠ swapFin9 p q y :=
  fun h => hxy (by have := congrArg (swapFin9 p q) h; rwa [swapFin9_self_inv, swapFin9_self_inv] at this)

private theorem swapFin9_fix {p q x : Fin 9} (h1 : x ≠ p) (h2 : x ≠ q) : swapFin9 p q x = x := by
  simp [swapFin9, beq_false_of_ne h1, beq_false_of_ne h2]

/-- Disjoint-pairs reduction: ANY 4 distinct coordinates `(a, b, c, d)` reduce via ≤ 4 swaps
to the canonical disjoint case `({0, 1}, {2, 3})`. -/
private theorem refute_any_disjoint
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (a b c d : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hmiss1 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit a.val = true → s.val.testBit b.val = true → coef s = 0)
    (hmiss2 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit c.val = true → s.val.testBit d.val = true → coef s = 0) :
    False := by
  -- Step 1: swap `a` to `0`
  have hm1 := swap_preserves_model a (0 : Fin 9) f coef hbool hf0 hfe hdeg heval
  let b1 := swapFin9 a 0 b
  let c1 := swapFin9 a 0 c
  let d1 := swapFin9 a 0 d
  have ha1 : swapFin9 a 0 a = (0 : Fin 9) := by simp [swapFin9]
  have h1_miss1 := pair_missing_after_swap a 0 a b coef hmiss1
  have h1_miss2 := pair_missing_after_swap a 0 c d coef hmiss2
  rw [ha1] at h1_miss1
  have hb1_ne0 : b1 ≠ 0 := ha1 ▸ swapFin9_inj a 0 b a hab.symm
  have hc1_ne0 : c1 ≠ 0 := ha1 ▸ swapFin9_inj a 0 c a hac.symm
  have hd1_ne0 : d1 ≠ 0 := ha1 ▸ swapFin9_inj a 0 d a had.symm
  have hbc1 : b1 ≠ c1 := swapFin9_inj a 0 b c hbc
  have hbd1 : b1 ≠ d1 := swapFin9_inj a 0 b d hbd
  have hcd1 : c1 ≠ d1 := swapFin9_inj a 0 c d hcd
  -- Step 2: swap `b1` to `1` (fixes `0`)
  let f1 := fun m => f (swapBit9 a 0 m)
  let coef1 : Fin 512 → Int := fun s => coef ⟨swapBit9 a 0 s.val, swapBit9_lt a 0 s⟩
  have hm2 := swap_preserves_model b1 1 f1 coef1 hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2.1 hm1.2.2.2.2
  have h0_fix2 : swapFin9 b1 1 0 = 0 := swapFin9_fix hb1_ne0.symm (by decide)
  have hb2 : swapFin9 b1 1 b1 = 1 := by simp [swapFin9]
  let c2 := swapFin9 b1 1 c1
  let d2 := swapFin9 b1 1 d1
  have h2_miss1 := pair_missing_after_swap b1 1 0 b1 coef1 h1_miss1
  have h2_miss2 := pair_missing_after_swap b1 1 c1 d1 coef1 h1_miss2
  rw [h0_fix2, hb2] at h2_miss1
  have hc2_ne0 : c2 ≠ 0 := h0_fix2 ▸ swapFin9_inj b1 1 c1 0 hc1_ne0
  have hd2_ne0 : d2 ≠ 0 := h0_fix2 ▸ swapFin9_inj b1 1 d1 0 hd1_ne0
  have hc2_ne1 : c2 ≠ 1 := hb2 ▸ swapFin9_inj b1 1 c1 b1 hbc1.symm
  have hd2_ne1 : d2 ≠ 1 := hb2 ▸ swapFin9_inj b1 1 d1 b1 hbd1.symm
  have hcd2 : c2 ≠ d2 := swapFin9_inj b1 1 c1 d1 hcd1
  -- Step 3: swap `c2` to `2` (fixes `0` and `1`)
  let f2 := fun m => f1 (swapBit9 b1 1 m)
  let coef2 : Fin 512 → Int := fun s => coef1 ⟨swapBit9 b1 1 s.val, swapBit9_lt b1 1 s⟩
  have hm3 := swap_preserves_model c2 2 f2 coef2 hm2.1 hm2.2.1 hm2.2.2.1 hm2.2.2.2.1 hm2.2.2.2.2
  have h0_fix3 : swapFin9 c2 2 0 = 0 := swapFin9_fix hc2_ne0.symm (by decide)
  have h1_fix3 : swapFin9 c2 2 1 = 1 := swapFin9_fix hc2_ne1.symm (by decide)
  have hc3 : swapFin9 c2 2 c2 = 2 := by simp [swapFin9]
  let d3 := swapFin9 c2 2 d2
  have h3_miss1 := pair_missing_after_swap c2 2 0 1 coef2 h2_miss1
  have h3_miss2 := pair_missing_after_swap c2 2 c2 d2 coef2 h2_miss2
  rw [h0_fix3, h1_fix3] at h3_miss1
  rw [hc3] at h3_miss2
  have hd3_ne0 : d3 ≠ 0 := h0_fix3 ▸ swapFin9_inj c2 2 d2 0 hd2_ne0
  have hd3_ne1 : d3 ≠ 1 := h1_fix3 ▸ swapFin9_inj c2 2 d2 1 hd2_ne1
  have hd3_ne2 : d3 ≠ 2 := hc3 ▸ swapFin9_inj c2 2 d2 c2 hcd2.symm
  -- Step 4: swap `d3` to `3` (fixes `0`, `1`, `2`)
  let f3 := fun m => f2 (swapBit9 c2 2 m)
  let coef3 : Fin 512 → Int := fun s => coef2 ⟨swapBit9 c2 2 s.val, swapBit9_lt c2 2 s⟩
  have hm4 := swap_preserves_model d3 3 f3 coef3 hm3.1 hm3.2.1 hm3.2.2.1 hm3.2.2.2.1 hm3.2.2.2.2
  have h0_fix4 : swapFin9 d3 3 0 = 0 := swapFin9_fix hd3_ne0.symm (by decide)
  have h1_fix4 : swapFin9 d3 3 1 = 1 := swapFin9_fix hd3_ne1.symm (by decide)
  have h2_fix4 : swapFin9 d3 3 2 = 2 := swapFin9_fix hd3_ne2.symm (by decide)
  have hd4 : swapFin9 d3 3 d3 = 3 := by simp [swapFin9]
  have h4_miss1 := pair_missing_after_swap d3 3 0 1 coef3 h3_miss1
  have h4_miss2 := pair_missing_after_swap d3 3 2 d3 coef3 h3_miss2
  rw [h0_fix4, h1_fix4] at h4_miss1
  rw [h2_fix4, hd4] at h4_miss2
  let f4 := fun m => f3 (swapBit9 d3 3 m)
  let coef4 : Fin 512 → Int := fun s => coef3 ⟨swapBit9 d3 3 s.val, swapBit9_lt d3 3 s⟩
  apply refute_disjoint_01_23 f4 coef4 hm4.1 hm4.2.1 hm4.2.2.1 hm4.2.2.2.1 hm4.2.2.2.2
  intro s hs hsub
  rcases hsub with h3 | h12
  · have htb := (submask_pair_iff_testBit (0 : Fin 9) 1 (by decide) s.val).mp h3
    exact h4_miss1 s hs htb.1 htb.2
  · have htb := (submask_pair_iff_testBit (2 : Fin 9) 3 (by decide) s.val).mp h12
    exact h4_miss2 s hs htb.1 htb.2

/-- Adjacent-pairs reduction: ANY 3 distinct coordinates `(u, v, w)` with missing pairs
`{u, v}` and `{v, w}` reduce via ≤ 3 swaps to the canonical adjacent case `({0, 1}, {1, 2})`. -/
private theorem refute_any_adjacent
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (u v w : Fin 9)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hmiss1 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit u.val = true → s.val.testBit v.val = true → coef s = 0)
    (hmiss2 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit v.val = true → s.val.testBit w.val = true → coef s = 0) :
    False := by
  -- Step 1: swap `u` to `0`
  have hm1 := swap_preserves_model u 0 f coef hbool hf0 hfe hdeg heval
  have hu1 : swapFin9 u 0 u = 0 := by simp [swapFin9]
  let v1 := swapFin9 u 0 v
  let w1 := swapFin9 u 0 w
  have h1_miss1 := pair_missing_after_swap u 0 u v coef hmiss1
  have h1_miss2 := pair_missing_after_swap u 0 v w coef hmiss2
  rw [hu1] at h1_miss1
  have hv1_ne0 : v1 ≠ 0 := hu1 ▸ swapFin9_inj u 0 v u huv.symm
  have hw1_ne0 : w1 ≠ 0 := hu1 ▸ swapFin9_inj u 0 w u huw.symm
  have hvw1 : v1 ≠ w1 := swapFin9_inj u 0 v w hvw
  -- Step 2: swap `v1` to `1` (fixes `0`)
  let f1 := fun m => f (swapBit9 u 0 m)
  let coef1 : Fin 512 → Int := fun s => coef ⟨swapBit9 u 0 s.val, swapBit9_lt u 0 s⟩
  have hm2 := swap_preserves_model v1 1 f1 coef1 hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2.1 hm1.2.2.2.2
  have h0_fix2 : swapFin9 v1 1 0 = 0 := swapFin9_fix hv1_ne0.symm (by decide)
  have hv2 : swapFin9 v1 1 v1 = 1 := by simp [swapFin9]
  let w2 := swapFin9 v1 1 w1
  have h2_miss1 := pair_missing_after_swap v1 1 0 v1 coef1 h1_miss1
  have h2_miss2 := pair_missing_after_swap v1 1 v1 w1 coef1 h1_miss2
  rw [h0_fix2, hv2] at h2_miss1
  rw [hv2] at h2_miss2
  have hw2_ne0 : w2 ≠ 0 := h0_fix2 ▸ swapFin9_inj v1 1 w1 0 hw1_ne0
  have hw2_ne1 : w2 ≠ 1 := hv2 ▸ swapFin9_inj v1 1 w1 v1 hvw1.symm
  -- Step 3: swap `w2` to `2` (fixes `0` and `1`)
  let f2 := fun m => f1 (swapBit9 v1 1 m)
  let coef2 : Fin 512 → Int := fun s => coef1 ⟨swapBit9 v1 1 s.val, swapBit9_lt v1 1 s⟩
  have hm3 := swap_preserves_model w2 2 f2 coef2 hm2.1 hm2.2.1 hm2.2.2.1 hm2.2.2.2.1 hm2.2.2.2.2
  have h0_fix3 : swapFin9 w2 2 0 = 0 := swapFin9_fix hw2_ne0.symm (by decide)
  have h1_fix3 : swapFin9 w2 2 1 = 1 := swapFin9_fix hw2_ne1.symm (by decide)
  have hw3 : swapFin9 w2 2 w2 = 2 := by simp [swapFin9]
  have h3_miss1 := pair_missing_after_swap w2 2 0 1 coef2 h2_miss1
  have h3_miss2 := pair_missing_after_swap w2 2 1 w2 coef2 h2_miss2
  rw [h0_fix3, h1_fix3] at h3_miss1
  rw [h1_fix3, hw3] at h3_miss2
  let f3 := fun m => f2 (swapBit9 w2 2 m)
  let coef3 : Fin 512 → Int := fun s => coef2 ⟨swapBit9 w2 2 s.val, swapBit9_lt w2 2 s⟩
  apply refute_adjacent_01_12 f3 coef3 hm3.1 hm3.2.1 hm3.2.2.1 hm3.2.2.2.1 hm3.2.2.2.2
  intro s hs hsub
  rcases hsub with h3 | h6
  · have htb := (submask_pair_iff_testBit (0 : Fin 9) 1 (by decide) s.val).mp h3
    exact h3_miss1 s hs htb.1 htb.2
  · have htb := (submask_pair_iff_testBit (1 : Fin 9) 2 (by decide) s.val).mp h6
    exact h3_miss2 s hs htb.1 htb.2

/-- **Main Unsymmetrized Theorem (`#144` Theorem 3, `z_2(f) ≤ 1` on `{0,1}^9`):**
For EVERY Boolean function `f : {0,1}^9 → {0,1}` (with NO symmetry assumption!) satisfying
`f(0) = 0`, `f(e_i) = 1` for all `i ∈ {0..8}`, and multilinear degree `≤ 4`, it is IMPOSSIBLE
for two distinct unordered coordinate pairs `{a, b} ≠ {c, d}` to both be absent from all
degree-4 multilinear monomials of `f`. -/
theorem deg4_m9_z2_le_one_poly
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (a b c d : Fin 9) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hmiss1 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit a.val = true → s.val.testBit b.val = true → coef s = 0)
    (hmiss2 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit c.val = true → s.val.testBit d.val = true → coef s = 0) :
    False := by
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne (Or.inl ⟨rfl, h⟩)
    exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval b a d hab.symm hbd hcd
      (fun s hs hb ha => hmiss1 s hs ha hb) hmiss2
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => hne (Or.inr ⟨rfl, h⟩)
      exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval b a c hab.symm hbc hcd.symm
        (fun s hs hb ha => hmiss1 s hs ha hb) (fun s hs ha hc => hmiss2 s hs hc ha)
    · by_cases hbc : b = c
      · subst hbc
        exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval a b d hab had hcd hmiss1 hmiss2
      · by_cases hbd : b = d
        · subst hbd
          exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval a b c hab hac hcd.symm
            hmiss1 (fun s hs hb hc => hmiss2 s hs hc hb)
        · exact refute_any_disjoint f coef hbool hf0 hfe hdeg heval a b c d
            hab hac had hbc hbd hcd hmiss1 hmiss2

/-! ## Section 6: Sharpness Witness `H_9` (`z_2(H_9) = 1`) & Hostile Tamper Controls -/

/-- Convert a Boolean `BTree` to a `{0,1}` integer `BTree`. -/
def BTree.boolToInt : {n : Nat} → BTree Bool n → BTree Int n
  | 0, .leaf b     => .leaf (if b then 1 else 0)
  | _ + 1, .node l r => .node (BTree.boolToInt l) (BTree.boolToInt r)

/-- Exact integer `BTree` of the sharpness witness `H_9`. -/
def h9IntTree : BTree Int 9 := BTree.boolToInt h9TruthTable

/-- Exact Möbius (multilinear monomial) coefficients of `H_9`. -/
def h9MobiusTree : BTree Int 9 := BTree.mobiusDown h9IntTree

/-- Count leaves satisfying a predicate `p : Nat → Int → Bool` across a `BTree Int n`. -/
def BTree.countLeaves (p : Nat → Int → Bool) : {n : Nat} → Nat → BTree Int n → Nat
  | 0, base, .leaf v => if p base v then 1 else 0
  | n + 1, base, .node l r =>
      BTree.countLeaves p base l + BTree.countLeaves p (base + 2 ^ n) r

/-- Single-pass bitmask of all unordered pairs `(i, j)` (`0 ≤ i < j < 9`) covered by some
nonzero degree-4 monomial in `c` (each pair encoded as bit `9 * i + j` in a `Nat`). -/
def deg4CoveredPairsMask : {n : Nat} → Nat → Nat → BTree Int n → Nat
  | 0, wt, base, .leaf v =>
      if (wt == 4) && (v != 0) then
        let rec addI : Nat → Nat → Nat
          | 0, acc => acc
          | i + 1, acc =>
              if base.testBit i then
                let rec addJ : Nat → Nat → Nat
                  | 0, acc2 => acc2
                  | j + 1, acc2 =>
                      let acc3 := if i < j && base.testBit j then acc2 ||| (1 <<< (9 * i + j)) else acc2
                      addJ j acc3
                addI i (addJ 9 acc)
              else addI i acc
        addI 9 0
      else 0
  | n + 1, wt, base, .node l r =>
      deg4CoveredPairsMask wt base l ||| deg4CoveredPairsMask (wt + 1) (base + 2 ^ n) r

/-- Bitmask of all `36` unordered pairs `(i, j)` with `0 ≤ i < j < 9` EXCEPT `(0, 1)`. -/
def allPairsExcept01 : Nat :=
  let rec goI : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
        let rec goJ : Nat → Nat → Nat
          | 0, acc2 => acc2
          | j + 1, acc2 =>
              let acc3 := if i < j && !(i == 0 && j == 1) then acc2 ||| (1 <<< (9 * i + j)) else acc2
              goJ j acc3
        goI i (goJ 9 acc)
  goI 9 0

/-- Convert a Boolean `BTree` to a `{+1, -1}` sign `BTree` (`false ↦ +1, true ↦ -1`). -/
def BTree.boolToSign : {n : Nat} → BTree Bool n → BTree Int n
  | 0, .leaf b     => .leaf (if b then -1 else 1)
  | _ + 1, .node l r => .node (BTree.boolToSign l) (BTree.boolToSign r)

/-- Fast linear-pass Walsh-Hadamard transform on `BTree Int n` (`O(n 2^n)` kernel steps). -/
def BTree.whtInt : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf v => .leaf v
  | _ + 1, .node l r =>
      .node (BTree.whtInt (BTree.add l r)) (BTree.whtInt (BTree.sub l r))

/-- Fast Walsh-Hadamard transform of `(-1)^f` on `BTree Bool n`. -/
def BTree.whtSign {n : Nat} (t : BTree Bool n) : BTree Int n :=
  BTree.whtInt (BTree.boolToSign t)

/-- Single-pass summary of `H_9`'s Möbius tree:
`(highDegCount, totalNnz, deg4Count, deg4CoveredPairsMask)`. -/
structure MobiusStats where
  hiDeg : Nat
  nnz : Nat
  deg4 : Nat
  pairs : Nat
  deriving DecidableEq

def MobiusStats.merge (a b : MobiusStats) : MobiusStats :=
  ⟨a.hiDeg + b.hiDeg, a.nnz + b.nnz, a.deg4 + b.deg4, a.pairs ||| b.pairs⟩

def collectMobiusStats : {n : Nat} → Nat → Nat → BTree Int n → MobiusStats
  | 0, wt, base, .leaf v =>
      if v == 0 then ⟨0, 0, 0, 0⟩
      else if 5 ≤ wt then ⟨1, 1, 0, 0⟩
      else if wt == 4 then
        let rec addI : Nat → Nat → Nat
          | 0, acc => acc
          | i + 1, acc =>
              if base.testBit i then
                let rec addJ : Nat → Nat → Nat
                  | 0, acc2 => acc2
                  | j + 1, acc2 =>
                      let acc3 := if i < j && base.testBit j then acc2 ||| (1 <<< (9 * i + j)) else acc2
                      addJ j acc3
                addI i (addJ 9 acc)
              else addI i acc
        ⟨0, 1, 1, addI 9 0⟩
      else ⟨0, 1, 0, 0⟩
  | n + 1, wt, base, .node l r =>
      MobiusStats.merge (collectMobiusStats wt base l)
        (collectMobiusStats (wt + 1) (base + 2 ^ n) r)

/-- Single-pass summary of Walsh-Hadamard `|W|` spectrum `(cnt0, cnt64, cnt128)`. -/
def collectWhtStats : {n : Nat} → BTree Int n → Nat × Nat × Nat
  | 0, .leaf v =>
      if v == 0 then (1, 0, 0)
      else if (v == 64) || (v == -64) then (0, 1, 0)
      else if (v == 128) || (v == -128) then (0, 0, 1)
      else (0, 0, 0)
  | _ + 1, .node l r =>
      let (a0, a64, a128) := collectWhtStats l
      let (b0, b64, b128) := collectWhtStats r
      (a0 + b0, a64 + b64, a128 + b128)

/-- Boolean structural equality on `BTree Int n`. -/
def BTree.beqInt : {n : Nat} → BTree Int n → BTree Int n → Bool
  | 0, .leaf a, .leaf b => a == b
  | _ + 1, .node l1 r1, .node l2 r2 => BTree.beqInt l1 l2 && BTree.beqInt r1 r2

theorem BTree.eq_of_beqInt : ∀ {n : Nat} {a b : BTree Int n},
    BTree.beqInt a b = true → a = b
  | 0, .leaf a, .leaf b, h => by
    simp only [BTree.beqInt, beq_iff_eq] at h; rw [h]
  | _ + 1, .node l1 r1, .node l2 r2, h => by
    simp only [BTree.beqInt, Bool.and_eq_true] at h
    rw [BTree.eq_of_beqInt h.1, BTree.eq_of_beqInt h.2]

/-- Apply a function `f` to every depth-`k` subtree at depth `m` below the root (`k + m`). -/
def BTree.mapSubtrees {α β : Type} (k : Nat) (f : BTree α k → BTree β k) :
    (m : Nat) → BTree α (k + m) → BTree β (k + m)
  | 0, t => f t
  | m + 1, .node l r => .node (BTree.mapSubtrees k f m l) (BTree.mapSubtrees k f m r)

/-- Apply only the top `m` levels of `mobiusDown` (leaving bottom `k` levels untouched). -/
def BTree.mobiusDownTop (k : Nat) : (m : Nat) → BTree Int (k + m) → BTree Int (k + m)
  | 0, t => t
  | m + 1, .node x0 x1 =>
      .node (BTree.mobiusDownTop k m x0) (BTree.mobiusDownTop k m (BTree.sub x1 x0))

/-- Apply only the top `m` levels of `whtInt` (leaving bottom `k` levels untouched). -/
def BTree.whtIntTop (k : Nat) : (m : Nat) → BTree Int (k + m) → BTree Int (k + m)
  | 0, t => t
  | m + 1, .node l r =>
      .node (BTree.whtIntTop k m (BTree.add l r)) (BTree.whtIntTop k m (BTree.sub l r))

private theorem BTree.mobiusDown_sub : ∀ {n : Nat} (a b : BTree Int n),
    BTree.mobiusDown (BTree.sub a b) = BTree.sub (BTree.mobiusDown a) (BTree.mobiusDown b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.mobiusDown, BTree.sub_sub_distrib,
               BTree.mobiusDown_sub a0 b0, BTree.mobiusDown_sub (BTree.sub a1 a0) (BTree.sub b1 b0)]

private theorem BTree.mapSubtrees_sub (k : Nat) {f : BTree Int k → BTree Int k}
    (hf : ∀ a b, f (BTree.sub a b) = BTree.sub (f a) (f b)) :
    ∀ (m : Nat) (a b : BTree Int (k + m)),
      BTree.mapSubtrees k f m (BTree.sub a b) =
        BTree.sub (BTree.mapSubtrees k f m a) (BTree.mapSubtrees k f m b)
  | 0, a, b => hf a b
  | m + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.mapSubtrees, BTree.mapSubtrees_sub k hf m a0 b0,
               BTree.mapSubtrees_sub k hf m a1 b1]

private theorem BTree.mapSubtrees_add (k : Nat) {f : BTree Int k → BTree Int k}
    (hf : ∀ a b, f (BTree.add a b) = BTree.add (f a) (f b)) :
    ∀ (m : Nat) (a b : BTree Int (k + m)),
      BTree.mapSubtrees k f m (BTree.add a b) =
        BTree.add (BTree.mapSubtrees k f m a) (BTree.mapSubtrees k f m b)
  | 0, a, b => hf a b
  | m + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.add, BTree.mapSubtrees, BTree.mapSubtrees_add k hf m a0 b0,
               BTree.mapSubtrees_add k hf m a1 b1]

theorem BTree.mobiusDown_split (k : Nat) :
    ∀ (m : Nat) (t : BTree Int (k + m)),
      BTree.mobiusDown t = BTree.mobiusDownTop k m (BTree.mapSubtrees k BTree.mobiusDown m t)
  | 0, _ => rfl
  | m + 1, .node x0 x1 => by
    simp only [BTree.mobiusDown, BTree.mapSubtrees, BTree.mobiusDownTop,
               BTree.mobiusDown_split k m x0, BTree.mobiusDown_split k m (BTree.sub x1 x0),
               BTree.mapSubtrees_sub k BTree.mobiusDown_sub]

private theorem BTree.add_add_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.add (BTree.add a b) (BTree.add c d) = BTree.add (BTree.add a c) (BTree.add b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.add]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1, .node c0 c1, .node d0 d1 => by
    simp only [BTree.add, BTree.add_add_distrib a0 b0 c0 d0, BTree.add_add_distrib a1 b1 c1 d1]

private theorem BTree.add_sub_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.sub (BTree.add a b) (BTree.add c d) = BTree.add (BTree.sub a c) (BTree.sub b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.add, BTree.sub]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1, .node c0 c1, .node d0 d1 => by
    simp only [BTree.add, BTree.sub, BTree.add_sub_distrib a0 b0 c0 d0, BTree.add_sub_distrib a1 b1 c1 d1]

private theorem BTree.sub_add_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.add (BTree.sub a b) (BTree.sub c d) = BTree.sub (BTree.add a c) (BTree.add b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.add, BTree.sub]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1, .node c0 c1, .node d0 d1 => by
    simp only [BTree.add, BTree.sub, BTree.sub_add_distrib a0 b0 c0 d0, BTree.sub_add_distrib a1 b1 c1 d1]

private theorem BTree.whtInt_add : ∀ {n : Nat} (a b : BTree Int n),
    BTree.whtInt (BTree.add a b) = BTree.add (BTree.whtInt a) (BTree.whtInt b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.add, BTree.whtInt, BTree.add_add_distrib, BTree.add_sub_distrib,
               BTree.whtInt_add (BTree.add a0 a1) (BTree.add b0 b1),
               BTree.whtInt_add (BTree.sub a0 a1) (BTree.sub b0 b1)]

private theorem BTree.whtInt_sub : ∀ {n : Nat} (a b : BTree Int n),
    BTree.whtInt (BTree.sub a b) = BTree.sub (BTree.whtInt a) (BTree.whtInt b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.whtInt, BTree.sub_add_distrib, BTree.sub_sub_distrib,
               BTree.whtInt_sub (BTree.add a0 a1) (BTree.add b0 b1),
               BTree.whtInt_sub (BTree.sub a0 a1) (BTree.sub b0 b1)]

theorem BTree.whtInt_split (k : Nat) :
    ∀ (m : Nat) (t : BTree Int (k + m)),
      BTree.whtInt t = BTree.whtIntTop k m (BTree.mapSubtrees k BTree.whtInt m t)
  | 0, _ => rfl
  | m + 1, .node l r => by
    simp only [BTree.whtInt, BTree.mapSubtrees, BTree.whtIntTop,
               BTree.whtInt_split k m (BTree.add l r), BTree.whtInt_split k m (BTree.sub l r),
               BTree.mapSubtrees_add k BTree.whtInt_add, BTree.mapSubtrees_sub k BTree.whtInt_sub]

private theorem h9_basic_ok :
    h9IntTree.get 0 = 0 ∧
    (∀ i : Fin 9, h9IntTree.get (2 ^ i.val) = 1) ∧
    BTree.countLeaves (fun _ v => v == 1) 0 h9IntTree = 224 := by
  decide

private theorem h9_mob_stage1 :
    BTree.mapSubtrees 5 BTree.mobiusDown 4 h9IntTree = h9MobiusMidLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_mob_stage2 :
    BTree.mobiusDownTop 5 4 h9MobiusMidLit = h9MobiusFullLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_mob_eq : h9MobiusTree = h9MobiusFullLit := by
  unfold h9MobiusTree
  rw [BTree.mobiusDown_split 5 4 h9IntTree, h9_mob_stage1, h9_mob_stage2]

private theorem h9_mobius_stats_lit :
    collectMobiusStats 0 0 h9MobiusFullLit = ⟨0, 126, 29, allPairsExcept01⟩ := by
  decide

private theorem h9_mobius_stats_ok :
    collectMobiusStats 0 0 h9MobiusTree = ⟨0, 126, 29, allPairsExcept01⟩ := by
  rw [h9_mob_eq]; exact h9_mobius_stats_lit

/-- **Sharpness Theorem Part 1 (`H_9` truth table, degree 4, counts, and unique missing pair `{0,1}`):** -/
theorem h9_sharpness_certified :
    h9IntTree.get 0 = 0 ∧
    (∀ i : Fin 9, h9IntTree.get (2 ^ i.val) = 1) ∧
    BTree.countLeaves (fun _ v => v == 1) 0 h9IntTree = 224 ∧
    collectMobiusStats 0 0 h9MobiusTree = ⟨0, 126, 29, allPairsExcept01⟩ :=
  ⟨h9_basic_ok.1, h9_basic_ok.2.1, h9_basic_ok.2.2, h9_mobius_stats_ok⟩

private theorem h9_wht_stage1 :
    BTree.mapSubtrees 5 BTree.whtInt 4 (BTree.boolToSign h9TruthTable) = h9WhtMidLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_wht_stage2 :
    BTree.whtIntTop 5 4 h9WhtMidLit = h9WhtFullLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_wht_eq : BTree.whtSign h9TruthTable = h9WhtFullLit := by
  unfold BTree.whtSign
  rw [BTree.whtInt_split 5 4, h9_wht_stage1, h9_wht_stage2]

private theorem h9_wht_stats_lit :
    collectWhtStats h9WhtFullLit = (460, 48, 4) := by
  decide

/-- **Sharpness Theorem Part 2 (`H_9` exact Walsh-Hadamard `|W|` spectrum `{(0,460),(64,48),(128,4)}`):** -/
theorem h9_walsh_spectrum_certified :
    collectWhtStats (BTree.whtSign h9TruthTable) = (460, 48, 4) := by
  rw [h9_wht_eq]; exact h9_wht_stats_lit

/-- Filter a `BTree Int n` keeping only leaves in the feasible single-pair `{0,1}` system
(`|S| ≥ 5`, or `|S| = 4` with `{0,1} ⊆ S`, tracked top-down in `O(2^n)` steps). -/
def BTree.filterSinglePair01 : {n : Nat} → Nat → Nat → BTree Int n → BTree Int n
  | 0, wt, base, .leaf v =>
      if (5 ≤ wt) || ((wt == 4) && (base % 4 == 3)) then .leaf v else .leaf 0
  | n + 1, wt, base, .node l r =>
      .node (BTree.filterSinglePair01 wt base l)
            (BTree.filterSinglePair01 (wt + 1) (base + 2 ^ n) r)

/-- Negate every leaf of a `BTree Int n`. -/
def BTree.neg : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf v => .leaf (-v)
  | _ + 1, .node l r => .node (BTree.neg l) (BTree.neg r)

private theorem control_tamper_neg_dual :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.neg dualY_disjoint)) := by
  decide

private theorem control_tamper_1pair_eq :
    BTree.filterSinglePair01 0 0 dualY_disjoint = dualY_disjoint_1pair_Lit :=
  BTree.eq_of_beqInt (by decide)

private theorem control_tamper_1pair_ub :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp dualY_disjoint_1pair_Lit) := by
  decide

private theorem control_tamper_1pair_feasible :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.filterSinglePair01 0 0 dualY_disjoint)) := by
  rw [control_tamper_1pair_eq]; exact control_tamper_1pair_ub

private theorem control_tamper_wrong_support :
    BTree.checkSupport (isForbiddenMask9 3 6) 0 dualY_disjoint = false := by
  decide

/-- **Hostile Tamper Controls (`Deg4Z2`):**
1. Negating `dualY_disjoint` yields `ubTree ≥ 0` (REJECTED!).
2. Restricting `dualY_disjoint` to the feasible single-pair `{0, 1}` system (which admits `H_9`)
   yields `ubTree ≥ 0` (REJECTED!).
3. Checking `dualY_disjoint` against the wrong pair support `({0,1}, {1,2})` fails `checkSupport = false`! -/
theorem control_deg4_z2_tamper_rejected :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.neg dualY_disjoint)) ∧
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.filterSinglePair01 0 0 dualY_disjoint)) ∧
    BTree.checkSupport (isForbiddenMask9 3 6) 0 dualY_disjoint = false :=
  ⟨control_tamper_neg_dual, control_tamper_1pair_feasible, control_tamper_wrong_support⟩

end R4C37a
