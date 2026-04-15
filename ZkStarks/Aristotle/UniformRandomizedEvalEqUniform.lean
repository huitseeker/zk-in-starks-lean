import ZkStarks.Aristotle.UniformRandomizedAsAffine

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory

namespace ZkStarks.Prob

section UniformRandomizedEvalEqUniform

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

/-- Downstream of `evaluationMeasure_eq_uniform`, the randomized witness measure
is uniform once the affine change of variables is shown to be bijective on the
evaluation space. This avoids touching `evaluationMap_surjective` itself. -/
theorem randomizedEval_eq_uniform_of_nonzero
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationMeasure H w Q h = uniformEvaluationMeasure Q := by
  sorry

end UniformRandomizedEvalEqUniform

end ZkStarks.Prob
