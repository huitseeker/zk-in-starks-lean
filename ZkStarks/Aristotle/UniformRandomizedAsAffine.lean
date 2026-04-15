import ZkStarks.Aristotle.UniformAffineMap

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory

namespace ZkStarks.Prob

section UniformRandomizedAsAffine

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

/-- The randomized witness evaluation measure is the pushforward of the plain
evaluation measure under the pointwise affine transformation coming from the
fixed witness polynomial and vanishing polynomial values. -/
lemma randomizedWitnessEvaluationMeasure_eq_map_evaluationMeasure
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationMeasure H w Q h =
      Measure.map (evaluationAffineEquiv H w Q h_nonzero) (evaluationMeasure Q h) := by
  sorry

end UniformRandomizedAsAffine

end ZkStarks.Prob
