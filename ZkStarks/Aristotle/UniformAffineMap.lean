import ZkStarks.Prob.Uniform

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory

namespace ZkStarks.Prob

section UniformAffineMap

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

/-- Pointwise affine change of variables induced by the randomized witness formula. -/
def evaluationAffineEquiv
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    EvaluationSpace Q ≃ EvaluationSpace Q where
  toFun := fun a q =>
    w.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q +
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q * a q
  invFun := fun b q =>
    ((vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q)⁻¹ *
      (b q - w.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q)
  left_inv := by
    intro a
    funext q
    sorry
  right_inv := by
    intro b
    funext q
    sorry

/-- Count measure on the evaluation space is invariant under the affine change of
variables from `evaluationAffineEquiv`. -/
lemma map_uniformEvaluationMeasure_affine_eq
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    Measure.map (evaluationAffineEquiv H w Q h_nonzero) (uniformEvaluationMeasure Q) =
      uniformEvaluationMeasure Q := by
  sorry

end UniformAffineMap

end ZkStarks.Prob
