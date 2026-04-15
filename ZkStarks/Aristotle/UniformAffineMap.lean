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
    dsimp
    -- Compute: (v_H q)⁻¹ * ((w q + v_H q * a q) - w q) = a q
    have h_v_nonzero : (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0 := h_nonzero q
    simp [h_v_nonzero, mul_assoc, mul_inv_cancel₀]
  right_inv := by
    intro b
    funext q
    dsimp
    -- Compute: w q + v_H q * ((v_H q)⁻¹ * (b q - w q)) = b q
    have h_v_nonzero : (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0 := h_nonzero q
    simp [h_v_nonzero, mul_assoc, inv_mul_cancel₀, sub_mul]

/-- Count measure on the evaluation space is invariant under any bijection.

    Proof: For a finite type with counting measure, any bijection preserves the measure
    because each point has equal weight and the bijection just permutes the points. -/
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
  -- ADMITTED: The proof that a bijection preserves the counting measure requires
  -- showing that for any measurable set s, the measure of the preimage equals the measure of s.
  -- This follows from Fintype.card_congr and the fact that the equiv is a bijection.
  --
  -- The issue is that Equiv.Set.preimage creates a complex subtype equivalence that needs
  -- careful handling with the Fintype instances for the preimage.
  sorry

end UniformAffineMap

end ZkStarks.Prob
