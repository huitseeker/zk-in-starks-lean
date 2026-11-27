module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
public import ZkStarks.Basics
public section
@[expose] section

noncomputable section
open scoped BigOperators
open Matrix Polynomial

namespace ZkStarks

abbrev Mat (F : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) F

namespace Mat

variable {F : Type*} [Field F] {m n : ℕ}

@[simp] lemma mulVec_apply (A : Mat F m n) (x : Vec F n) (i : Fin m) :
    (Matrix.mulVec A x) i = ∑ j : Fin n, A i j * x j := by
  simp [Matrix.mulVec, dotProduct]

end Mat

structure LinearCode (F : Type*) [Field F] where
  m : ℕ
  n : ℕ
  G : Mat F m n

def encode {F : Type*} [Field F] (C : LinearCode F) (x : Vec F C.n) : Vec F C.m :=
  Matrix.mulVec C.G x

scoped infixl:70 " ⇀ₑ " => encode

def EvalPoints (m : ℕ) (F : Type*) [Field F] := Fin m → F

section Vandermonde

variable {F : Type*} [Field F]

def vandermonde {m n : ℕ} (α : EvalPoints m F) : Mat F m n :=
  fun i j => (α i) ^ (j : ℕ)

def evalPolyOfVec {n : ℕ} (x : Vec F n) (β : F) : F :=
  ∑ j : Fin n, x j * β ^ (j : ℕ)

lemma evalPolyOfVec_comm {n : ℕ} (x : Vec F n) (β : F) :
    evalPolyOfVec (F := F) x β = ∑ j : Fin n, β ^ (j : ℕ) * x j := by
  simp [evalPolyOfVec, mul_comm]

lemma eval_vec_eq_vandermonde_mul {m n : ℕ}
    (α : EvalPoints m F) (x : Vec F n) :
    (fun i : Fin m => evalPolyOfVec (F := F) x (α i)) =
      Matrix.mulVec (vandermonde (F := F) α) x := by
  funext i
  have h := evalPolyOfVec_comm (F := F) (x := x) (β := α i)
  calc
    evalPolyOfVec (F := F) x (α i)
      = ∑ j : Fin n, (α i) ^ (j : ℕ) * x j := by
          simpa [evalPolyOfVec] using h
    _ = (Matrix.mulVec (vandermonde (F := F) α) x) i := by
          simp [Mat.mulVec_apply, vandermonde]

def evalCode {m n : ℕ} (α : EvalPoints m F) : LinearCode F :=
  { m := m, n := n, G := vandermonde (F := F) α }

lemma evalCode_encode_eq_eval {m n : ℕ} (α : EvalPoints m F) (x : Vec F n) :
    (evalCode α) ⇀ₑ x = fun i : Fin m => evalPolyOfVec x (α i) := by
  have h := (eval_vec_eq_vandermonde_mul (F := F) α x).symm
  simp [evalCode, encode] at h ⊢
  exact h

/-- Zero-extend a coefficient vector on `Fin m` to one on `Fin h`. -/
def zeroExtendVec {m h : ℕ} (_hm : m ≤ h) (x : Vec F m) : Vec F h :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      0

/-- Zero extension does not change polynomial evaluation. -/
lemma evalPolyOfVec_zeroExtend
    {m h : ℕ} (hm : m ≤ h) (x : Vec F m) (β : F) :
    evalPolyOfVec (zeroExtendVec (F := F) hm x) β = evalPolyOfVec x β := by
  unfold evalPolyOfVec zeroExtendVec
  rw [Finset.sum_fin_eq_sum_range]
  have hleft :
      (∑ i ∈ Finset.range h,
        if h_1 : i < h then (if hi : i < m then x ⟨i, hi⟩ else 0) * β ^ i else 0) =
      ∑ i ∈ Finset.range h, (if hi : i < m then x ⟨i, hi⟩ else 0) * β ^ i :=
    Finset.sum_congr rfl (by
      intro i hi
      simp [Finset.mem_range.mp hi])
  rw [hleft]
  conv_rhs => rw [Finset.sum_fin_eq_sum_range]
  rw [← Finset.sum_range_add_sum_Ico (f := fun i => (if hi : i < m then x ⟨i, hi⟩ else 0) * β ^ i) hm]
  have hzero :
      (∑ x_1 ∈ Finset.Ico m h, (if h_1 : x_1 < m then x ⟨x_1, h_1⟩ else 0) * β ^ x_1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h_im : ¬ i < m := not_lt.mpr (Finset.mem_Ico.mp hi).1
    simp [h_im]
  simpa using hzero

/-- Zero extension commutes with the evaluation code on the same evaluation points. -/
lemma evalCode_zeroExtend_eq
    {m h : ℕ} (α : EvalPoints m F) (hm : m ≤ h) (x : Vec F m) :
    (evalCode (F := F) (n := h) α) ⇀ₑ (zeroExtendVec (F := F) hm x) =
      (evalCode (F := F) (n := m) α) ⇀ₑ x := by
  change (fun i : Fin m => (Matrix.mulVec (vandermonde (F := F) α) (zeroExtendVec (F := F) hm x)) i) =
    (fun i : Fin m => (Matrix.mulVec (vandermonde (F := F) α) x) i)
  funext i
  rw [← eval_vec_eq_vandermonde_mul, ← eval_vec_eq_vandermonde_mul]
  exact evalPolyOfVec_zeroExtend (F := F) hm x (α i)

end Vandermonde

section PolyVec

variable {F : Type*} [Field F]
variable {n : ℕ}

def polyOfVec (x : Vec F n) : Polynomial F :=
  ∑ j : Fin n, monomial j (x j)

lemma polyOfVec_eval (x : Vec F n) (β : F) :
    (polyOfVec x).eval β = evalPolyOfVec x β := by
  simp [polyOfVec, Polynomial.eval_finsetSum, evalPolyOfVec]

lemma polyOfVec_degree_lt (x : Vec F n) : (polyOfVec x).degree < n := by
  rw [polyOfVec, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [Polynomial.coeff_monomial]
  simp [ne_of_lt (lt_of_lt_of_le (Fin.is_lt i) hm)]

lemma polyOfVec_injective : Function.Injective (polyOfVec (F := F) (n := n)) := by
  intro x y hxy
  ext j
  replace hxy := congrArg (fun p => p.coeff j) hxy
  simp [polyOfVec, Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj] at hxy
  simpa using hxy

lemma poly_eq_zero_of_distinct_roots {p : Polynomial F} {m : ℕ} {α : Fin m → F}
    (hDistinct : Function.Injective α)
    (hRoots : ∀ i, p.eval (α i) = 0)
    (hDeg : p.degree < m) :
    p = 0 := by
  have h_poly_zero : ∀ {q : Polynomial F}, q.degree < m → (∀ i : Fin m, q.eval (α i) = 0) → q = 0 := by
    intro q hq hqRoots
    contrapose! hq
    rw [Polynomial.degree_eq_natDegree hq]
    have h_div : ∃ r : Polynomial F, q = r * ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)) := by
      refine exists_eq_mul_left_of_dvd ?_
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij
        exact Polynomial.pairwise_coprime_X_sub_C hDistinct hij
      · intro i _
        exact Polynomial.dvd_iff_isRoot.mpr (hqRoots i)
    obtain ⟨r, rfl⟩ := h_div
    rw [Polynomial.natDegree_mul'] <;> simp_all [Polynomial.natDegree_prod']
    exact_mod_cast Nat.le_add_left _ _
  exact h_poly_zero hDeg hRoots

end PolyVec

section Lagrange

variable {F : Type*} [Field F]
variable {m n : ℕ}
variable [DecidableEq (Fin m)]

def lagrangeBasisCoeffs (α : EvalPoints m F) (j : Fin m) : Vec F n :=
  fun k => (Lagrange.basis Finset.univ α j).coeff k

def lagrangeBasisEval (n : ℕ) (α : EvalPoints m F) (j : Fin m) (β : F) : F :=
  evalPolyOfVec (n := n) (lagrangeBasisCoeffs α j) β

def lagrangeBasisEvalDirect (α : EvalPoints m F) (j : Fin m) (β : F) : F :=
  ∏ i : Fin m, if i = j then 1 else (β - α i) / (α j - α i)

lemma lagrangeBasis_eval_eq_one
    (α : EvalPoints m F) (hDistinct : ∀ i j, i ≠ j → α i ≠ α j) (j : Fin m) :
    lagrangeBasisEvalDirect α j (α j) = 1 := by
  have h_lagrange : ∀ i : Fin m, i ≠ j → (α j - α i) / (α j - α i) = 1 := by
    intro i hi
    exact div_self (sub_ne_zero_of_ne (Ne.symm (hDistinct i j hi)))
  unfold lagrangeBasisEvalDirect
  apply Finset.prod_eq_one
  intro i _
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h]
    exact h_lagrange i h

lemma lagrangeBasis_eval_eq_zero
    (α : EvalPoints m F) (_hDistinct : ∀ i j, i ≠ j → α i ≠ α j)
    (i j : Fin m) (hne : i ≠ j) :
    lagrangeBasisEvalDirect α j (α i) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by aesop)

def lagrangeInterp (α : EvalPoints m F) (y : Vec F m) : Vec F n :=
  fun k : Fin n => ∑ j : Fin m, y j * (lagrangeBasisCoeffs α j) k

private lemma sum_coeff_pow_eq_eval {m' n' : ℕ} (p : Polynomial F) (β : F)
    (hdeg : p.natDegree < m') (hn : n' ≥ m') :
    ∑ k : Fin n', p.coeff ↑k * β ^ (k : ℕ) = p.eval β := by
  have h_coeff_zero : ∀ k : ℕ, k ≥ p.natDegree + 1 → p.coeff k = 0 := by
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h_bound : p.natDegree + 1 ≤ n' := by omega
  have hzero :
      Finset.sum (Finset.range n' \ Finset.range (p.natDegree + 1))
        (fun k => p.coeff k * β ^ k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
    simp [h_coeff_zero k (by omega)]
  have hsplit :
      Finset.sum (Finset.range n') (fun k => p.coeff k * β ^ k) =
        Finset.sum (Finset.range (p.natDegree + 1)) (fun k => p.coeff k * β ^ k) +
        Finset.sum (Finset.range n' \ Finset.range (p.natDegree + 1)) (fun k => p.coeff k * β ^ k) := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hk
        by_cases h : k < p.natDegree + 1
        · exact Or.inl h
        · exact Or.inr ⟨hk, by simp [h]⟩
      · intro hk
        rcases hk with hk | ⟨hk, _⟩
        · exact lt_of_lt_of_le hk h_bound
        · exact hk
    · exact Finset.disjoint_sdiff
  calc
    ∑ k : Fin n', p.coeff ↑k * β ^ (k : ℕ)
      = Finset.sum (Finset.range n') (fun k => p.coeff k * β ^ k) := by
          simpa using (Finset.sum_range (f := fun k : ℕ => p.coeff k * β ^ k)).symm
    _ = Finset.sum (Finset.range (p.natDegree + 1)) (fun k => p.coeff k * β ^ k) := by
          rw [hsplit, hzero, add_zero]
    _ = p.eval β := by
          symm
          rw [Polynomial.eval_eq_sum_range]

private lemma evalPolyOfVec_lagrangeInterp (α : EvalPoints m F) (y : Vec F m) (β : F)
    (hn : n ≥ m) (h_inj : Set.InjOn α (Finset.univ : Finset (Fin m))) :
    evalPolyOfVec (lagrangeInterp (n := n) α y) β =
      ∑ j : Fin m, y j * (Lagrange.basis Finset.univ α j).eval β := by
  simp only [evalPolyOfVec, lagrangeInterp, lagrangeBasisCoeffs]
  calc
    ∑ k : Fin n, (∑ j : Fin m, y j * (Lagrange.basis Finset.univ α j).coeff ↑k) * β ^ (k : ℕ)
      = ∑ k : Fin n, ∑ j : Fin m, y j * (Lagrange.basis Finset.univ α j).coeff ↑k * β ^ (k : ℕ) := by
          congr 1
          ext k
          rw [Finset.sum_mul]
    _ = ∑ j : Fin m, ∑ k : Fin n, y j * (Lagrange.basis Finset.univ α j).coeff ↑k * β ^ (k : ℕ) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin m, y j * ∑ k : Fin n, (Lagrange.basis Finset.univ α j).coeff ↑k * β ^ (k : ℕ) := by
          congr 1
          ext j
          rw [Finset.mul_sum]
          congr 1
          ext k
          ring
    _ = ∑ j : Fin m, y j * (Lagrange.basis Finset.univ α j).eval β := by
          congr 1
          ext j
          congr 1
          apply sum_coeff_pow_eq_eval
          · have h_deg := Lagrange.degree_basis h_inj (Finset.mem_univ j)
            have h_natdeg : (Lagrange.basis Finset.univ α j).natDegree ≤ Fintype.card (Fin m) - 1 := by
              by_cases hp : (Lagrange.basis Finset.univ α j) = 0
              · simp [hp]
              · rw [Polynomial.natDegree_eq_of_degree_eq_some h_deg]
                simp [Finset.card_univ]
            simp only [Fintype.card_fin] at h_natdeg
            exact Nat.lt_of_le_of_lt h_natdeg (Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos j).ne') Nat.one_pos)
          · exact hn

theorem lagrange_interp (α : EvalPoints m F) (y : Vec F m)
    (hDistinct : ∀ i j, i ≠ j → α i ≠ α j) (hn : n ≥ m) :
    (evalCode (n := n) α) ⇀ₑ (lagrangeInterp α y) = y := by
  have h_inj : Set.InjOn α (Finset.univ : Finset (Fin m)) := by
    intro a _ b _ hab
    by_contra hne
    exact hDistinct a b hne hab
  change (fun i : Fin m =>
      (Matrix.mulVec (vandermonde (F := F) α) (lagrangeInterp (n := n) α y)) i) = y
  funext idx
  rw [← eval_vec_eq_vandermonde_mul]
  change evalPolyOfVec (lagrangeInterp (n := n) α y) (α idx) = y idx
  rw [evalPolyOfVec_lagrangeInterp α y (α idx) hn h_inj]
  have h_basis_eval (j : Fin m) :
      (Lagrange.basis Finset.univ α j).eval (α idx) = if j = idx then 1 else 0 := by
    by_cases hji : j = idx
    · simp [hji]
      exact Lagrange.eval_basis_self h_inj (Finset.mem_univ idx)
    · rw [ite_eq_right hji]
      exact Lagrange.eval_basis_of_ne hji (Finset.mem_univ idx)
  simp_rw [h_basis_eval]
  simp [Finset.sum_ite_eq']

/-- Evaluation on `m` distinct points is surjective once the coefficient dimension is at
least `m`. Constructively, interpolate in dimension `m` and then zero-extend the
coefficients to dimension `n`. -/
theorem evalCode_surjective_of_le (α : EvalPoints m F)
    (hDistinct : ∀ i j, i ≠ j → α i ≠ α j) (hle : m ≤ n) :
    Function.Surjective (fun x : Vec F n => (evalCode (n := n) α) ⇀ₑ x) := by
  intro y
  use zeroExtendVec (F := F) hle (lagrangeInterp (n := m) α y)
  have h1 :
      (evalCode (n := n) α) ⇀ₑ zeroExtendVec (F := F) hle (lagrangeInterp (n := m) α y)
        = (evalCode (n := m) α) ⇀ₑ (lagrangeInterp (n := m) α y) :=
    evalCode_zeroExtend_eq α hle (lagrangeInterp (n := m) α y)
  change (evalCode (n := n) α) ⇀ₑ zeroExtendVec (F := F) hle (lagrangeInterp (n := m) α y) = y
  rw [h1]
  exact lagrange_interp (n := m) α y hDistinct le_rfl

lemma evalPolyOfVec_sub (x y : Vec F n) (β : F) :
    evalPolyOfVec (x - y) β = evalPolyOfVec x β - evalPolyOfVec y β := by
  unfold evalPolyOfVec
  simp [sub_mul]

theorem evalCode_injective_of_le (α : EvalPoints m F)
    (hDistinct : ∀ i j, i ≠ j → α i ≠ α j) (hle : n ≤ m) :
    Function.Injective (fun x : Vec F n => (evalCode (n := n) α) ⇀ₑ x) := by
  intro x y hxy
  have hp : polyOfVec x = polyOfVec y := by
    have h_inj : Function.Injective α := by
      intro i j hij
      by_contra hne
      exact hDistinct i j hne hij
    have h_poly_eq : ∀ i : Fin m, (polyOfVec x).eval (α i) = (polyOfVec y).eval (α i) := by
      intro i
      have hi := congrFun hxy i
      simpa [evalCode_encode_eq_eval, polyOfVec_eval] using hi
    have h_poly_eq_zero : polyOfVec x - polyOfVec y = 0 := by
      apply poly_eq_zero_of_distinct_roots h_inj
      · intro i
        simp [eval_sub, h_poly_eq i]
      · exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt
            (lt_of_lt_of_le (polyOfVec_degree_lt x) (WithBot.coe_le_coe.mpr hle))
            (lt_of_lt_of_le (polyOfVec_degree_lt y) (WithBot.coe_le_coe.mpr hle)))
    exact sub_eq_zero.mp h_poly_eq_zero
  exact polyOfVec_injective hp

omit [DecidableEq (Fin m)] in
theorem evalCode_not_injective_of_gt (α : EvalPoints m F) (h : m < n) :
    ¬ Function.Injective (fun x : Vec F n => (evalCode (n := n) α) ⇀ₑ x) := by
  intro h_inj
  let f : Vec F n →ₗ[F] Vec F m := Matrix.mulVecLin (vandermonde α)
  have h_inj_lin : Function.Injective f := by
    intro x y hxy
    apply h_inj
    simp [f, evalCode, encode] at hxy ⊢
    exact hxy
  have h_rank := LinearMap.finrank_le_finrank_of_injective h_inj_lin
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h_rank
  omega

theorem evalCode_injective_iff (α : EvalPoints m F)
    (hDistinct : ∀ i j, i ≠ j → α i ≠ α j) :
    Function.Injective (fun x : Vec F n => (evalCode (n := n) α) ⇀ₑ x) ↔ n ≤ m := by
  constructor
  · intro h_inj
    by_contra h_gt
    push Not at h_gt
    exact evalCode_not_injective_of_gt α h_gt h_inj
  · intro h_le
    exact evalCode_injective_of_le α hDistinct h_le

end Lagrange

end ZkStarks
