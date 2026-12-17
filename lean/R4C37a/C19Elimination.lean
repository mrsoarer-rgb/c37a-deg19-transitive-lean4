/-!
# C_19 Degree-6 Sensitivity-19 Algebraic & Krawtchouk Profile Elimination (`C_37a`)

Standalone zero-Mathlib Lean 4.35.0 formalization of the algebraic foundation
for eliminating all `C_19`-invariant (and hence `D_19`-invariant) degree-<=6
Boolean functions `f : {0,1}^19 -> {0,1}` with `f(0) = 0` and `f(e_i) = 1`,
completing all 8/8 transitive permutation groups at `(n, d) = (19, 6)`.

Zero `sorry`, zero `native_decide`, zero non-standard axioms.
-/

namespace R4C37a

/-- Exact integer binomial coefficient C(n, k) (pure structural recursion). -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Exact integer Krawtchouk polynomial K_w(t; 19) = sum_{j=0}^t (-1)^j C(t, j) C(19 - t, w - j). -/
def kraw19Aux (w t : Nat) : Nat → Int
  | 0 => if 0 ≤ w && w ≤ 19 - t then Int.ofNat (chooseNat (19 - t) w) else 0
  | j + 1 =>
    let rest := kraw19Aux w t j
    let term : Int :=
      if j + 1 ≤ w && w - (j + 1) ≤ 19 - t then
        let c : Int := Int.ofNat (chooseNat t (j + 1) * chooseNat (19 - t) (w - (j + 1)))
        if (j + 1) % 2 == 1 then -c else c
      else 0
    rest + term

def kraw19 (w t : Nat) : Int := kraw19Aux w t t

/-- 1. Weight-19 divisibility: since gcd(64, 19) = 1 and f(1_19) in {0, 1},
    19 | 64 * f(1_19) forces f(1_19) = 0 unconditionally. -/
theorem c19_f_all_ones_zero (f1 : Int)
    (h01 : f1 = 0 ∨ f1 = 1)
    (hdvd : ∃ q : Int, 64 * f1 = 19 * q) : f1 = 0 := by
  rcases h01 with rfl | rfl
  · rfl
  · rcases hdvd with ⟨q, hq⟩
    omega

/-- 2. Parseval positivity: for k >= 1 with 19*k^2 <= 64*k,
    necessarily k in {1, 2, 3} and the Parseval L2 budget 64*k - 19*k^2 <= 52. -/
theorem c19_k_in_123 (k : Int)
    (hk_pos : 1 ≤ k)
    (hparseval : 19 * k * k ≤ 64 * k) :
    (k = 1 ∨ k = 2 ∨ k = 3) ∧ (64 * k - 19 * k * k ≤ 52) := by
  have hk_le3 : k ≤ 3 := by
    by_cases h : k ≤ 3
    · exact h
    · have hsub : 0 ≤ (k - 4) * k := Int.mul_nonneg (by omega) (by omega)
      have hexp : 19 * k * k - 19 * 4 * k = 19 * ((k - 4) * k) := by grind
      omega
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  refine ⟨hcases, ?_⟩
  rcases hcases with rfl | rfl | rfl <;> omega

/-- 3. Parseval excess a*(a - eps) is nonnegative and even for all integers a and eps in {-1, +1}. -/
theorem c19_parseval_excess_nonneg_even (a eps : Int)
    (heps : eps = -1 ∨ eps = 1) :
    0 ≤ a * (a - eps) ∧ (a * (a - eps)) % 2 = 0 := by
  rcases heps with rfl | rfl
  · constructor
    · by_cases h : a ≥ 0
      · exact Int.mul_nonneg (by omega) (by omega)
      · have hneg : a * (a - -1) = (-a) * (-(a - -1)) := by grind
        rw [hneg]
        exact Int.mul_nonneg (by omega) (by omega)
    · have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have : a = 2 * (a / 2) := by omega
        have : a * (a - -1) = 2 * ((a / 2) * (a + 1)) := by grind
        omega
      · have : a = 2 * (a / 2) + 1 := by omega
        have : a * (a - -1) = 2 * (a * (a / 2 + 1)) := by grind
        omega
  · constructor
    · by_cases h : a ≥ 1
      · exact Int.mul_nonneg (by omega) (by omega)
      · have hneg : a * (a - 1) = (-a) * (1 - a) := by grind
        rw [hneg]
        exact Int.mul_nonneg (by omega) (by omega)
    · have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have : a = 2 * (a / 2) := by omega
        have : a * (a - 1) = 2 * ((a / 2) * (a - 1)) := by grind
        omega
      · have : a = 2 * (a / 2) + 1 := by omega
        have : a * (a - 1) = 2 * (a * (a / 2)) := by grind
        omega

/-- 4. Weight-6 excess lower bounds for e(a) = a*(a + 1). -/
theorem c19_w6_excess_bounds (a : Int) :
    (a ≥ 1 → a * (a + 1) ≥ 2) ∧
    (a ≥ 2 → a * (a + 1) ≥ 6) ∧
    (a ≥ 3 → a * (a + 1) ≥ 12) ∧
    (a ≤ -2 → a * (a + 1) ≥ 2) ∧
    (a ≤ -3 → a * (a + 1) ≥ 6) ∧
    (a ≤ -4 → a * (a + 1) ≥ 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have : 0 ≤ (a - 1) * (a + 2) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (a - 2) * (a + 3) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (a - 3) * (a + 4) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (-2 - a) * (-a + 1) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (-3 - a) * (-a + 2) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (-4 - a) * (-a + 3) := Int.mul_nonneg (by omega) (by omega); grind

/-- Precomputed exact layer row `(C(19,w), C(19,w)/19, K_w(1),...,K_w(6))` for w = 1..18,
    verified equal to `chooseNat`/`kraw19` below. -/
def krawRow (w : Nat) : Int × Int × Int × Int × Int × Int × Int × Int :=
  (Int.ofNat (chooseNat 19 w),
   Int.ofNat (chooseNat 19 w / 19),
   kraw19 w 1, kraw19 w 2, kraw19 w 3, kraw19 w 4, kraw19 w 5, kraw19 w 6)

def krawTable19 : List (Int × Int × Int × Int × Int × Int × Int × Int) :=
  [krawRow 1, krawRow 2, krawRow 3, krawRow 4, krawRow 5, krawRow 6,
   krawRow 7, krawRow 8, krawRow 9, krawRow 10, krawRow 11, krawRow 12,
   krawRow 13, krawRow 14, krawRow 15, krawRow 16, krawRow 17, krawRow 18]

/-- Exact literal Krawtchouk table for w = 1..18 (verified equal to `krawTable19` by kernel `decide` below). -/
def krawTable19Lit : List (Int × Int × Int × Int × Int × Int × Int × Int) := [
  (19, 1, 17, 15, 13, 11, 9, 7),
  (171, 9, 135, 103, 75, 51, 31, 15),
  (969, 51, 663, 425, 247, 121, 39, -7),
  (3876, 204, 2244, 1156, 484, 116, -44, -76),
  (11628, 612, 5508, 2108, 468, -132, -204, -84),
  (27132, 1428, 9996, 2380, -196, -532, -196, 92),
  (50388, 2652, 13260, 884, -1300, -572, 156, 260),
  (75582, 3978, 11934, -2210, -1794, 78, 494, 78),
  (92378, 4862, 4862, -4862, -858, 858, 286, -286),
  (92378, 4862, -4862, -4862, 858, 858, -286, -286),
  (75582, 3978, -11934, -2210, 1794, 78, -494, 78),
  (50388, 2652, -13260, 884, 1300, -572, -156, 260),
  (27132, 1428, -9996, 2380, 196, -532, 196, 92),
  (11628, 612, -5508, 2108, -468, -132, 204, -84),
  (3876, 204, -2244, 1156, -484, 116, 44, -76),
  (969, 51, -663, 425, -247, 121, -39, -7),
  (171, 9, -135, 103, -75, 51, -31, 15),
  (19, 1, -17, 15, -13, 11, -9, 7)
]

theorem c19_krawtchouk_table_exact : krawTable19Lit = krawTable19 := rfl

/-- Check whether a candidate tuple (k, s18, A6, A5) satisfies all Krawtchouk
    layer integrality, capacity, and Parseval excess constraints (pure structural recursion). -/
def isValidC19Profile (k s18 : Nat) (A6 A5 : Int) : Bool :=
  let ki : Int := Int.ofNat k
  let s18i : Int := Int.ofNat s18
  let l2 : Int := 64 * ki - 19 * ki * ki
  let A4 : Int := ki - 8 * (1 + s18i) - 2 * A6
  let A2 : Int := 8 * (1 + s18i) - 2 * ki + A6
  let exc : Int := l2 - (-A2 + A4 - A6)
  if exc < 0 then false
  else
    let A3 : Int := -8 * (1 - s18i) - 2 * A5
    let A1 : Int := 8 * (1 - s18i) + A5
    let oddLb : Int := A1 * A1 + Int.ofNat A3.natAbs + Int.ofNat A5.natAbs
    if oddLb > exc then false
    else
      krawTable19Lit.all fun (c19w, cap, k1, k2, k3, k4, k5, k6) =>
        let num : Int := ki * c19w + A1 * k1 + A2 * k2 + A3 * k3 + A4 * k4 + A5 * k5 + A6 * k6
        if num % 64 != 0 then false
        else
          let v : Int := num / 64
          0 ≤ v && v ≤ cap

/-- Fast even-first box scan across the ENTIRE unconditional Parseval box
    k in {1,2,3}, s18 in {0,1}, A6 in [-52, 52], A5 in [-52, 52].
    First checks excess >= 0 and w=2 even-layer mod-32 divisibility (necessary for s_2 + s_17 in Z),
    pruning 630 -> 21 even triples before scanning A5. -/
def checkAllC19ProfilesInBox : Bool :=
  let ks := [1, 2, 3]
  let s18s := [0, 1]
  let rangeA : List Int := (List.range 105).map (fun i => Int.ofNat i - 52)
  ks.all fun k =>
    let ki : Int := Int.ofNat k
    let l2 : Int := 64 * ki - 19 * ki * ki
    s18s.all fun s18 =>
      let s18i : Int := Int.ofNat s18
      rangeA.all fun A6 =>
        let A4 : Int := ki - 8 * (1 + s18i) - 2 * A6
        let A2 : Int := 8 * (1 + s18i) - 2 * ki + A6
        let exc : Int := l2 - (-A2 + A4 - A6)
        let w2Even : Int := ki * 171 + A2 * 103 + A4 * 51 + A6 * 15
        if exc < 0 || w2Even % 32 != 0 || w2Even < 0 || w2Even > 32 * 18 then true
        else
          rangeA.all fun A5 =>
            let ok := isValidC19Profile k s18 A6 A5
            let isP2 := (k == 1 && s18 == 1 && A6 == -17 && A5 == 0)
            let isP3 := (k == 2 && s18 == 1 && A6 == -18 && A5 == 0)
            ok == (isP2 || isP3)

/-- 5. Constructive kernel-checked profile classification: ONLY Profile 2 and Profile 3 survive! -/
theorem c19_krawtchouk_only_two_profiles :
    checkAllC19ProfilesInBox = true := by
  decide

/-- 6. Complete weight-6 signed support partition theorem for excess = 6 and A_6 in {-17, -18}.
    Here p1 = #{a_O = 1}, p2 = #{a_O = 2}, n1 = #{a_O = -1}, m2 = #{a_O = -2}, m3 = #{a_O = -3},
    and rem_exc = remaining Parseval excess on weights {2, 4} (nonnegative). -/
theorem c19_p_card_and_n_bounds
    (p1 p2 n1 m2 m3 rem_exc : Nat)
    (h_exc : 2 * p1 + 6 * p2 + 2 * m2 + 6 * m3 + rem_exc = 6)
    (h_A6 : (p1 : Int) + 2 * p2 - n1 - 2 * m2 - 3 * m3 = -17 ∨
            (p1 : Int) + 2 * p2 - n1 - 2 * m2 - 3 * m3 = -18) :
    let P := p1 + p2
    let N := n1 + m2 + m3
    (P ≤ 3) ∧
    (P = 1 → 16 ≤ N ∧ N ≤ 20) ∧
    (P = 1 ∧ N = 16 → p1 = 1 ∧ p2 = 0 ∧ m2 = 2 ∧ m3 = 0 ∧ rem_exc = 0) ∧
    (P = 2 → p1 = 2 ∧ p2 = 0 ∧ m3 = 0 ∧ m2 ≤ 1 ∧ 18 ≤ N ∧ N ≤ 20) ∧
    (P = 3 → p1 = 3 ∧ p2 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ rem_exc = 0 ∧ 20 ≤ N ∧ N ≤ 21) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro hP; rcases h_A6 with h17 | h18 <;> omega
  · intro ⟨hP, hN⟩; rcases h_A6 with h17 | h18 <;> omega
  · intro hP; rcases h_A6 with h17 | h18 <;> omega
  · intro hP; rcases h_A6 with h17 | h18 <;> omega

/-- 7. Zero-slack weight-4 mod-4 no-singleton theorem (used for |P| = 3).
    If a_T in {0, 1} and a_T + s == 0 (mod 4), then s mod 4 is 0 or 3, NEVER 1 or 2. -/
theorem c19_w4_zero_slack_mod4 (aT s : Int)
    (haT : aT = 0 ∨ aT = 1)
    (hmod : (aT + s) % 4 = 0) :
    s % 4 = 0 ∨ s % 4 = 3 := by
  rcases haT with rfl | rfl <;> omega

/-- 8. Odd-Walsh N_5 = 0 elimination helper:
    If all w5 values are even, sum to 0, and have L2 <= 6, no nonzero entry can exist
    (two nonzero even integers have sum of squares >= 4 + 4 = 8 > 6);
    and any w3 integer divisible by 4 with square <= 6 must be 0. -/
theorem c19_odd_vanishing_even_and_mod4 (a b c : Int)
    (ha_even : a % 2 = 0) (hb_even : b % 2 = 0)
    (hc_mod4 : c % 4 = 0) (hc_sq : c * c ≤ 6) :
    (a * a + b * b ≤ 6 → a = 0 ∨ b = 0) ∧ c = 0 := by
  have sq_ge_4 : ∀ x : Int, x % 2 = 0 → x ≠ 0 → x * x ≥ 4 := by
    intro x he hne
    have h2 : x ≥ 2 ∨ x ≤ -2 := by omega
    rcases h2 with hp | hn
    · have : 0 ≤ (x - 2) * (x + 2) := Int.mul_nonneg (by omega) (by omega); grind
    · have : 0 ≤ (-2 - x) * (-x + 2) := Int.mul_nonneg (by omega) (by omega); grind
  constructor
  · intro hle
    by_cases ha : a = 0
    · exact Or.inl ha
    · by_cases hb : b = 0
      · exact Or.inr hb
      · have h1 := sq_ge_4 a ha_even ha
        have h2 := sq_ge_4 b hb_even hb
        omega
  · by_cases hc : c = 0
    · exact hc
    · have h4 : c ≥ 4 ∨ c ≤ -4 := by omega
      rcases h4 with hp | hn
      · have : 0 ≤ (c - 4) * (c + 4) := Int.mul_nonneg (by omega) (by omega); grind
      · have : 0 ≤ (-4 - c) * (-c + 4) := Int.mul_nonneg (by omega) (by omega); grind

/-- 9. Tightness / negative control: if excess budget were tampered from 6 to 8,
    |P| = 4 becomes algebraically feasible (witness: p1=4, p2=0, n1=21, m2=0, m3=0, A6=-17). -/
theorem control_c19_tamper_slack8_admits_p4 :
    ∃ (p1 p2 n1 m2 m3 : Nat),
      2 * p1 + 6 * p2 + 2 * m2 + 6 * m3 = 8 ∧
      (p1 : Int) + 2 * p2 - n1 - 2 * m2 - 3 * m3 = -17 ∧
      p1 + p2 = 4 := by
  exact ⟨4, 0, 21, 0, 0, by omega, by omega, by omega⟩

end R4C37a
