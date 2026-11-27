module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Field
public section
@[expose] section

noncomputable section
open scoped BigOperators

namespace ZkStarks

/-! # Appendix A: Permutation arguments

This file formalizes the constraint comparison in Appendix A of the paper. The
paper first states the grand-product identity, then explains why the original
running-product constraints can fail at critical points. The proofs below show
local acceptance of the muted equation at two boundary cases and equivalence
with the original equation at regular points. They do not prove global
completeness or statistical zero knowledge for a permutation protocol.
-/

section GrandProduct

variable {ι F : Type*} [Field F]

/-- The ratio in Equation (18), evaluated over a finite domain. -/
-- span: paper=e:grand:product
def grandProductRatio (H : Finset ι) (alpha : F) (w₁ w₂ : ι → F) : F :=
  ∏ x ∈ H, (alpha - w₁ x) / (alpha - w₂ x)

/-- Equal numerator and denominator products give Equation (18) whenever the
denominator product is nonzero. -/
theorem grandProductRatio_eq_one_of_products_eq
    (H : Finset ι) (alpha : F) (w₁ w₂ : ι → F)
    (h_products : (∏ x ∈ H, (alpha - w₁ x)) = ∏ x ∈ H, (alpha - w₂ x))
    (h_denominator : (∏ x ∈ H, (alpha - w₂ x)) ≠ 0) :
    grandProductRatio H alpha w₁ w₂ = 1 := by
  rw [grandProductRatio, Finset.prod_div_distrib, h_products,
    div_self h_denominator]

end GrandProduct

section RunningProductConstraints

variable {F : Type*} [Field F]

/-- Equation (19), with `L₁` placed first using commutativity. -/
-- span: paper=e:running:product:initial:constraint
def runningProductInitialConstraint (L₁ Z : F) : Prop :=
  L₁ * (Z - 1) = 0

/-- Equation (20), the original incremental running-product constraint. -/
-- span: paper=e:running:product:incremental:constraint
def runningProductIncrementalConstraint
    (alpha w₁ w₂ Z Znext : F) : Prop :=
  Znext * (alpha - w₂) = Z * (alpha - w₁)

/-- The complete incremental constraint proposed at the end of Appendix A. -/
def mutedRunningProductIncrementalConstraint
    (alpha w₁ w₂ Z Znext : F) : Prop :=
  (alpha - w₁) * (alpha - w₂) *
      (Znext * (alpha - w₂) - Z * (alpha - w₁)) = 0

/-- Every solution of the original incremental constraint satisfies the muted
constraint. -/
theorem mutedRunningProductIncrementalConstraint_of_incremental
    {alpha w₁ w₂ Z Znext : F}
    (h : runningProductIncrementalConstraint alpha w₁ w₂ Z Znext) :
    mutedRunningProductIncrementalConstraint alpha w₁ w₂ Z Znext := by
  unfold mutedRunningProductIncrementalConstraint
  rw [show Znext * (alpha - w₂) = Z * (alpha - w₁) from h]
  simp

/-- In the regular case, where neither witness value equals the challenge, the
muted constraint is equivalent to Equation (20). -/
theorem mutedRunningProductIncrementalConstraint_iff_of_regular
    {alpha w₁ w₂ Z Znext : F}
    (h₁ : alpha - w₁ ≠ 0)
    (h₂ : alpha - w₂ ≠ 0) :
    mutedRunningProductIncrementalConstraint alpha w₁ w₂ Z Znext ↔
      runningProductIncrementalConstraint alpha w₁ w₂ Z Znext := by
  rw [mutedRunningProductIncrementalConstraint,
    runningProductIncrementalConstraint, mul_eq_zero]
  simp only [mul_ne_zero h₁ h₂, false_or, sub_eq_zero]

/-- If both witness values equal the challenge, the original and muted
incremental constraints accept every pair of adjacent running-product values. -/
theorem runningProductConstraints_accept_double_critical_point
    (alpha Z Znext : F) :
    runningProductIncrementalConstraint alpha alpha alpha Z Znext ∧
      mutedRunningProductIncrementalConstraint alpha alpha alpha Z Znext := by
  simp [runningProductIncrementalConstraint,
    mutedRunningProductIncrementalConstraint]

/-- A backward critical point at the initial domain point makes Equations (19)
and (20) inconsistent when the other witness value differs from the challenge. -/
theorem originalRunningProduct_unsatisfiable_at_first_backward_critical_point
    (alpha w₁ : F) (h₁ : w₁ ≠ alpha) :
    ¬ ∃ Z Znext,
      runningProductInitialConstraint (1 : F) Z ∧
      runningProductIncrementalConstraint alpha w₁ alpha Z Znext := by
  rintro ⟨Z, Znext, h_initial, h_incremental⟩
  have hZ : Z = 1 := by
    apply sub_eq_zero.mp
    simpa [runningProductInitialConstraint] using h_initial
  have h_zero : alpha - w₁ = 0 := by
    simpa [runningProductIncrementalConstraint, hZ] using h_incremental.symm
  exact (sub_ne_zero.mpr h₁.symm) h_zero

/-- The muted system accepts the same first backward critical point with the
boundary value `Z = 1`. -/
theorem mutedRunningProduct_accepts_first_backward_critical_point
    (alpha w₁ Znext : F) :
    runningProductInitialConstraint (1 : F) 1 ∧
      mutedRunningProductIncrementalConstraint alpha w₁ alpha 1 Znext := by
  simp [runningProductInitialConstraint,
    mutedRunningProductIncrementalConstraint]

/-- A forward critical point at the last domain point is inconsistent with a
unit boundary value at the next cyclic point when the other witness value
differs from the challenge. -/
theorem originalRunningProduct_unsatisfiable_at_last_forward_critical_point
    (alpha w₂ : F) (h₂ : w₂ ≠ alpha) :
    ¬ ∃ Z Znext,
      runningProductInitialConstraint (1 : F) Znext ∧
      runningProductIncrementalConstraint alpha alpha w₂ Z Znext := by
  rintro ⟨Z, Znext, h_initial, h_incremental⟩
  have hZnext : Znext = 1 := by
    apply sub_eq_zero.mp
    simpa [runningProductInitialConstraint] using h_initial
  have h_zero : alpha - w₂ = 0 := by
    simpa [runningProductIncrementalConstraint, hZnext] using h_incremental
  exact (sub_ne_zero.mpr h₂.symm) h_zero

/-- The muted system accepts the same last forward critical point with the
next cyclic boundary value set to one. -/
theorem mutedRunningProduct_accepts_last_forward_critical_point
    (alpha w₂ Z : F) :
    runningProductInitialConstraint (1 : F) 1 ∧
      mutedRunningProductIncrementalConstraint alpha alpha w₂ Z 1 := by
  simp [runningProductInitialConstraint,
    mutedRunningProductIncrementalConstraint]

end RunningProductConstraints

end ZkStarks
