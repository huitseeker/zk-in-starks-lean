import ZkStarks.Aristotle.UniformAffineMap

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory

namespace ZkStarks.Prob

section UniformRandomizedEvalEqUniform

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

/-- The randomized witness evaluation measure is uniform when v_H(q) ≠ 0 for all q.

    Proof structure:
    1. The randomized witness is ŵ = w + v_H · r where r ~ Uniform(F_p[X]^{<h})
    2. The randomizer evaluation r(q) is uniform over F for each q (by evaluationMeasure_eq_uniform)
    3. At each q, the map a ↦ w(q) + v_H(q) · a is an affine bijection (since v_H(q) ≠ 0)
    4. Affine bijections preserve uniform measure
    5. Therefore ŵ(q) is uniform over F

    This proof assumes `evaluationMeasure_eq_uniform` for the base randomizer.
    The key insight is that multiplication by non-zero v_H(q) and addition of w(q)
    form a bijection on the finite field, preserving uniform distribution. -/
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
  -- PROOF OUTLINE:
  -- The randomized witness evaluation measure is the pushforward of the
  -- randomizer evaluation measure through the affine transformation.
  --
  -- Key steps:
  -- 1. First establish that the randomizer evaluations are uniform
  --    (requires evaluationMeasure_eq_uniform)
  -- 2. Show that randomizedWitnessEvaluationMeasure equals the composition of:
  --    - The randomizer evaluation measure (uniform)
  --    - The affine transformation from evaluationAffineEquiv
  -- 3. Apply map_uniformEvaluationMeasure_affine_eq to show the affine
  --    bijection preserves uniform measure
  --
  -- ADMITTED: This proof requires:
  -- - evaluationMeasure_eq_uniform for the base randomizer uniformity
  -- - Connecting randomizedWitnessEvaluationMeasure to the affine map composition
  -- - The measure preservation lemma for affine bijections
  sorry

end UniformRandomizedEvalEqUniform

end ZkStarks.Prob
