import ZkStarks.Prob.Uniform

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory

namespace ZkStarks.Prob

section UniformCoeffEquiv

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

/-! ### Target Lemma for Aristotle

This isolates the `left_inv` hole in `PolynomialsDegreeLt.equivFun`.
It is completely orthogonal to `evaluationMap_surjective`.
-/

/-- Recovering a bounded-degree polynomial from its coefficient function is exact. -/
lemma polynomialsDegreeLt_fromCoeffs_toCoeffs
    (poly : PolynomialsDegreeLt p h) :
    PolynomialsDegreeLt.fromCoeffs (PolynomialsDegreeLt.toCoeffs poly) = poly := by
  sorry

end UniformCoeffEquiv

end ZkStarks.Prob
