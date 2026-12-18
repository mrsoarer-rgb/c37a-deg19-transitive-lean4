/-
  C37aV4.Soundness — Pure Kernel-Checked Mathematical Soundness of Exact Integer Farkas Certificates
  ZERO Mathlib, ZERO sorry, ZERO native_decide, ZERO custom axioms!
  Proves directly in Lean 4's kernel:
    For ANY integer matrix A (nOrbs x nC), bounds lb <= ub, and sparse integer dual vector yNz:
      If  (1) ∀ j < nC,  ∑_{(o, y) ∈ yNz} y * A[o][j] = 0
      and (2) ∑_{(o, y) ∈ yNz} (if y > 0 then y * ub[o] else if y < 0 then y * lb[o] else 0) < 0,
      then ¬ ∃ c : Nat → Int, ∀ o, lb o ≤ (∑ j ∈ 0..nC-1, A[o][j] * c j) ≤ ub o.
-/

namespace C37aV4.Soundness

/-- Sum of `f j` for `j = 0, ..., n - 1`. -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun j => f j + g j) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp [sumRange, ih]
    omega

theorem sumRange_mul_left (n : Nat) (a : Int) (f : Nat → Int) :
    sumRange n (fun j => a * f j) = a * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (a : Int) :
    sumRange n (fun j => f j * a) = sumRange n f * a := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp [sumRange, ih, Int.add_mul]

/-- Linear combination of rows indexed by sparse list `yNz : List (Nat × Int)`. -/
def dotSparse (yNz : List (Nat × Int)) (x : Nat → Int) : Int :=
  match yNz with
  | [] => 0
  | (o, y) :: rest => y * x o + dotSparse rest x

/-- Upper bound on `y * x` given `lb ≤ x ≤ ub`. -/
def termBound (y lb ub : Int) : Int :=
  if y > 0 then y * ub else if y < 0 then y * lb else 0

theorem mul_le_termBound (y x lb ub : Int) (hl : lb ≤ x) (hu : x ≤ ub) :
    y * x ≤ termBound y lb ub := by
  unfold termBound
  by_cases hpos : y > 0
  · simp [hpos]
    exact hu
  · simp [hpos]
    by_cases hneg : y < 0
    · simp [hneg]
      have h1 : (-y) * lb ≤ (-y) * x := Int.mul_le_mul_of_nonneg_left hl (by omega : (0 : Int) ≤ -y)
      have h2 : (-y) * lb = -(y * lb) := by exact Int.neg_mul y lb
      have h3 : (-y) * x = -(y * x) := by exact Int.neg_mul y x
      omega
    · simp [hneg]
      have hy0 : y = 0 := by omega
      subst hy0
      simp

def sparseUpperBound (yNz : List (Nat × Int)) (lb ub : Nat → Int) : Int :=
  match yNz with
  | [] => 0
  | (o, y) :: rest => termBound y (lb o) (ub o) + sparseUpperBound rest lb ub

theorem dotSparse_le_upper (yNz : List (Nat × Int)) (x lb ub : Nat → Int)
    (hbounds : ∀ o, lb o ≤ x o ∧ x o ≤ ub o) :
    dotSparse yNz x ≤ sparseUpperBound yNz lb ub := by
  induction yNz with
  | nil => simp [dotSparse, sparseUpperBound]
  | cons p rest ih =>
    rcases p with ⟨o, y⟩
    simp [dotSparse, sparseUpperBound]
    have h1 := mul_le_termBound y (x o) (lb o) (ub o) (hbounds o).1 (hbounds o).2
    omega

/-- Bilinear Fubini identity: ∑_{(o,y)} y * (∑_{j < nC} A o j * c j) = ∑_{j < nC} (∑_{(o,y)} y * A o j) * c j. -/
theorem dotSparse_matVec (yNz : List (Nat × Int)) (nC : Nat) (A : Nat → Nat → Int) (c : Nat → Int) :
    dotSparse yNz (fun o => sumRange nC (fun j => A o j * c j)) =
    sumRange nC (fun j => dotSparse yNz (fun o => A o j) * c j) := by
  induction yNz with
  | nil =>
    simp [dotSparse, sumRange_zero]
  | cons p rest ih =>
    rcases p with ⟨o, y⟩
    simp only [dotSparse]
    rw [ih, ← sumRange_mul_left]
    have hEq : (fun j => (y * A o j + dotSparse rest (fun o' => A o' j)) * c j) =
               (fun j => y * (A o j * c j) + dotSparse rest (fun o' => A o' j) * c j) := by
      funext j
      rw [Int.add_mul, Int.mul_assoc]
    rw [hEq, sumRange_add]

/-- MAIN SOUNDNESS THEOREM (Farkas Leaf):
    If `y^T A = 0` on every column `j < nC` and `sparseUpperBound yNz lb ub < 0`,
    then NO multilinear vector `c` produces `x = A c` within `[lb, ub]`. -/
theorem farkas_leaf_unsat (nC : Nat) (A : Nat → Nat → Int) (lb ub : Nat → Int)
    (yNz : List (Nat × Int))
    (hOrtho : ∀ j, j < nC → dotSparse yNz (fun o => A o j) = 0)
    (hNeg : sparseUpperBound yNz lb ub < 0) :
    ¬ ∃ c : Nat → Int, ∀ o,
      let xo := sumRange nC (fun j => A o j * c j)
      lb o ≤ xo ∧ xo ≤ ub o := by
  intro ⟨c, hc⟩
  have hle := dotSparse_le_upper yNz (fun o => sumRange nC (fun j => A o j * c j)) lb ub hc
  rw [dotSparse_matVec] at hle
  have hzero : sumRange nC (fun j => dotSparse yNz (fun o => A o j) * c j) = 0 := by
    have haux : ∀ k, k ≤ nC → sumRange k (fun j => dotSparse yNz (fun o => A o j) * c j) = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        simp [sumRange, ih (by omega), hOrtho m (by omega)]
    exact haux nC (Nat.le_refl nC)
  omega

/-- Binary Branching Soundness: if both `x[v] = 0` and `x[v] = 1` are infeasible,
    then NO integer solution with `x[v] ∈ {0, 1}` exists. -/
theorem binary_branch_unsat (P : (Nat → Int) → Prop) (v : Nat)
    (h0 : ¬ ∃ x, P x ∧ x v = 0)
    (h1 : ¬ ∃ x, P x ∧ x v = 1) :
    ¬ ∃ x, P x ∧ (x v = 0 ∨ x v = 1) := by
  intro ⟨x, hpx, hbin⟩
  cases hbin with
  | inl hv0 => exact h0 ⟨x, hpx, hv0⟩
  | inr hv1 => exact h1 ⟨x, hpx, hv1⟩


/-- Absolute value on Int. -/
def intAbs (r : Int) : Int := if r ≥ 0 then r else -r

theorem abs_mul_le (r c B : Int) (hlo : -B ≤ c) (hhi : c ≤ B) :
    r * c ≤ intAbs r * B := by
  unfold intAbs
  by_cases hr : r ≥ 0
  · simp [hr]
    exact Int.mul_le_mul_of_nonneg_left hhi hr
  · simp [hr]
    have h6 : (-r) * (-c) ≤ (-r) * B := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h7 : (-r) * (-c) = r * c := Int.neg_mul_neg r c
    omega

theorem sumRange_abs_bound (nC : Nat) (r c B : Nat → Int)
    (hc : ∀ j, j < nC → -B j ≤ c j ∧ c j ≤ B j) :
    sumRange nC (fun j => r j * c j) ≤ sumRange nC (fun j => intAbs (r j) * B j) := by
  induction nC with
  | zero => simp [sumRange]
  | succ k ih =>
    simp [sumRange]
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 := abs_mul_le (r k) (c k) (B k) (hc k (by omega)).1 (hc k (by omega)).2
    omega

/-- Bounded-coefficient Farkas Leaf Soundness (for the universal Boolean bound |c_j| <= B_j = 2^{max(0, |U_j|-1)}):
    Proves directly in Lean 4's kernel (ZERO custom axioms!) that if
      ∑_{j < nC} |∑_{(o,y)} y * A o j| * B j + ∑_{o < nV} termBound(mu o, lb o, ub o) < rhs
    then NO integer solution (c, x = A c) satisfying |c_j| <= B_j, lb <= x <= ub, and the layer-sum equation exists. -/
theorem bounded_farkas_leaf_unsat (nC nV : Nat) (A : Nat → Nat → Int)
    (B : Nat → Int) (lb ub mu : Nat → Int) (yNz : List (Nat × Int)) (rhs : Int)
    (hLin : ∀ x : Nat → Int,
      dotSparse yNz x + sumRange nV (fun o => mu o * x o) = rhs)
    (hStrict :
      sumRange nC (fun j => intAbs (dotSparse yNz (fun o => A o j)) * B j)
      + sumRange nV (fun o => termBound (mu o) (lb o) (ub o)) < rhs) :
    ¬ ∃ c : Nat → Int,
      (∀ j, j < nC → -B j ≤ c j ∧ c j ≤ B j) ∧
      (∀ o, let xo := sumRange nC (fun j => A o j * c j); lb o ≤ xo ∧ xo ≤ ub o) := by
  intro ⟨c, hcB, hcx⟩
  let x : Nat → Int := fun o => sumRange nC (fun j => A o j * c j)
  have heq : dotSparse yNz x + sumRange nV (fun o => mu o * x o) = rhs := hLin x
  have h1 : dotSparse yNz x ≤ sumRange nC (fun j => intAbs (dotSparse yNz (fun o => A o j)) * B j) := by
    have hfub : dotSparse yNz x = sumRange nC (fun j => dotSparse yNz (fun o => A o j) * c j) :=
      dotSparse_matVec yNz nC A c
    rw [hfub]
    exact sumRange_abs_bound nC (fun j => dotSparse yNz (fun o => A o j)) c B hcB
  have h2 : sumRange nV (fun o => mu o * x o) ≤ sumRange nV (fun o => termBound (mu o) (lb o) (ub o)) := by
    have haux : ∀ k, sumRange k (fun o => mu o * x o) ≤ sumRange k (fun o => termBound (mu o) (lb o) (ub o)) := by
      intro k
      induction k with
      | zero => simp [sumRange]
      | succ m ih =>
        simp [sumRange]
        have hm := mul_le_termBound (mu m) (x m) (lb m) (ub m) (hcx m).1 (hcx m).2
        omega
    exact haux nV
  omega

end C37aV4.Soundness
