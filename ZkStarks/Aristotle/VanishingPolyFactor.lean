import ZkStarks.Polynomials

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

section VanishingPolyFactor

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### Target Lemma for Aristotle

This is orthogonal to the probabilistic work in `Prob/Uniform.lean`.
It isolates a basic algebraic fact about vanishing polynomials that is useful
for later selector and decomposition arguments.
-/

/-- If `s ∈ S`, then the corresponding linear factor divides the vanishing
polynomial of `S`. -/
lemma X_sub_C_dvd_vanishingPoly_of_mem {S : Finset F} {s : F} (hs : s ∈ S) :
    (X - C s) ∣ vanishingPoly S := by
  simpa using vanishingPoly.X_sub_C_dvd (S := S) (s := s) hs

end VanishingPolyFactor

end ZkStarks
