import ZkStarks.Polynomials

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

section VanishingPolyRootsIff

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### Target Lemma for Aristotle

This is a self-contained characterization of the roots of a vanishing polynomial.
It does not depend on the measure/distribution work in `Prob/Uniform.lean`.
-/

/-- A point is a root of the vanishing polynomial exactly when it lies in the
underlying finite set. -/
lemma vanishingPoly_eval_eq_zero_iff_mem {S : Finset F} {x : F} :
    (vanishingPoly S).eval x = 0 ↔ x ∈ S := by
  simpa using vanishingPoly.eval_eq_zero_iff_mem (S := S) (x := x)

end VanishingPolyRootsIff

end ZkStarks
