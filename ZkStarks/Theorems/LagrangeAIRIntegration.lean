module
public import ZkStarks.Lemmas.LagrangeDecomposition
public import ZkStarks.Theorems.CanonicalAIRIntegration
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks

/-! The honest Lagrange prover computes its quotient and components from the
full randomized witness. Only their weighted sum is determined by the witness
openings. Independent polynomial masks then hide the individual components. -/

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h n_F n_D M C n hp : ℕ}

/-- Compute the component polynomials from the randomized AIR quotient. -/
def lagrangeAIRComponents
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (r : Fin M → PolynomialsDegreeLt p h) : Fin (n + 1) → Polynomial (GaloisField p e) :=
  G.components (AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied
    (canonicalAIRRandomizedWitness H w r)
    (canonicalAIRRandomizedWitness_satisfies air g hH w hw r)).quotient

/-- The quotient value, including the common selector denominator, computed
from enlarged witness observations. -/
def lagrangeAIRTotal
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e))
    (v : JointEvaluationSpace p e (canonicalAIRWitnessQueries g qs) M)
    (z : toyWitnessQuerySet qs) : GaloisField p e :=
  canonicalAIRTotal air g qs challenges v z / ∏ i, (G.vanishing i).eval z.val

lemma lagrangeAIRComponents_total
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (hsafe : ∀ i z, z ∈ toyWitnessQuerySet qs → z ∉ G.cosets i)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (r : Fin M → PolynomialsDegreeLt p h) (z : toyWitnessQuerySet qs) :
    lagrangeValueSum (fun i => (G.vanishing i).eval z.val) G.constants
        (fun i => (lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw r i).eval z.val) =
      lagrangeAIRTotal G air g qs challenges
        (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r) z := by
  let dq := AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied
    (canonicalAIRRandomizedWitness H w r)
    (canonicalAIRRandomizedWitness_satisfies air g hH w hw r)
  have htotal := lagrangeValueSum_of_decomposition G.vanishing G.constants dq.quotient
    (G.components dq.quotient) (G.decomposition dq.quotient).symm z.val
    (fun i => G.vanishing_eval_ne_zero i (hsafe i z.val z.property))
  change lagrangeValueSum _ _ (fun i => (G.components dq.quotient i).eval z.val) = _
  rw [htotal]
  congr 1
  have hz : (vanishingPoly (embeddedTraceDomain (K := GaloisField p e) H)).eval z.val ≠ 0 := by
    intro heq
    exact toyWitnessQuerySet_disjoint qs z.val z.property
      (vanishingPoly.eval_eq_zero_iff_mem.mp heq)
  have hcur : witnessEvalAt (K := GaloisField p e) (canonicalAIRRandomizedWitness H w r) z.val =
      fun i => jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r i
        (canonicalAIRQueryPoint g qs z) := by
    funext i
    exact canonicalAIRRandomizedWitness_eval w r _ (canonicalAIRQueryPoint g qs z) i
  have hshift : shiftedWitnessEvalAt (K := GaloisField p e) g
      (canonicalAIRRandomizedWitness H w r) z.val =
      fun i => jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r i
        (canonicalAIRShiftedQueryPoint g qs z) := by
    funext i
    exact canonicalAIRRandomizedWitness_eval w r _ (canonicalAIRShiftedQueryPoint g qs z) i
  have heq := dq.overall_constraint_eq air H g challenges constraintPoly h_tied
    (canonicalAIRRandomizedWitness H w r) z.val
  rw [overallConstraintAt_eq_fromWitnessValues, hcur, hshift] at heq
  rw [canonicalAIRTotal, eq_div_iff hz, heq, mul_comm]

local instance : MeasurableSpace (GaloisField p e) := ⊤
local instance : DiscreteMeasurableSpace (GaloisField p e) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) := ⊤
local instance : DiscreteMeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) :=
  ⟨fun _ => trivial⟩
attribute [local instance] boundedPolynomialFintype

/-- Sample witness masks and quotient masks independently. The component
polynomials depend on the same witness masks that supply the observations. -/
def lagrangeAIRHonestOpenings
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) (hp : ℕ)
    (components : (Fin M → PolynomialsDegreeLt p h) →
      Fin (n + 1) → Polynomial (GaloisField p e)) :=
  lagrangePolynomialJointLaw (hp := hp) (toyWitnessQuerySet qs)
    (fun i z => (G.vanishing i).eval z.val) G.constants
    (canonicalAIRWitnessMaskMeasure p h M)
    (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs))
    (fun r i z => (components r i).eval z.val)

lemma lagrangeAIRHonestOpenings_isProbabilityMeasure
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (components : (Fin M → PolynomialsDegreeLt p h) →
      Fin (n + 1) → Polynomial (GaloisField p e)) :
    IsProbabilityMeasure (lagrangeAIRHonestOpenings G g qs w hp components) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  exact lagrangePolynomialJointLaw_isProbabilityMeasure _ _ _ _ _ _

/-- The honest law evaluates actual masked polynomials, sampled before these
openings are taken. The same witness masks determine both parts of the pair. -/
lemma lagrangeAIRHonestOpenings_eq_polynomial_map
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (components : (Fin M → PolynomialsDegreeLt p h) →
      Fin (n + 1) → Polynomial (GaloisField p e)) :
    lagrangeAIRHonestOpenings G g qs w hp components =
      (canonicalAIRWitnessMaskMeasure p h M).bind (fun r =>
        Measure.map (fun t : Fin n → Polynomial.degreeLT (GaloisField p e) hp =>
          (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r,
            fun i (z : toyWitnessQuerySet qs) =>
              (lagrangeMaskPolynomials G.vanishing G.constants (components r)
                (fun j => (t j).val) i).eval z.val))
          (canonicalUniformMasks (Polynomial.degreeLT (GaloisField p e) hp) n)) := by
  unfold lagrangeAIRHonestOpenings lagrangePolynomialJointLaw lagrangePolynomialMaskMeasure
  apply Measure.bind_congr_right
  filter_upwards [] with r
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  funext t
  exact Prod.ext rfl (lagrangePolynomialMaskValues_eq_polynomial_openings
    (toyWitnessQuerySet qs) G.vanishing G.constants (components r) t)

/-- The simulator uses zero-witness observations and a reference component
family determined only by the resulting quotient values. -/
def lagrangeAIRSimulatorOpenings
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e)) (hp : ℕ) :=
  (jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ : Fin M => 0)
    (canonicalAIRWitnessQueries g qs) h).bind fun v =>
      Measure.map (fun q => (v, q))
        (lagrangePolynomialMaskKernel (hp := hp) (toyWitnessQuerySet qs)
          (fun i z => (G.vanishing i).eval z.val) G.constants
          (lagrangeAIRTotal G air g qs challenges v))

lemma lagrangeAIRSimulatorOpenings_isProbabilityMeasure
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e)) :
    IsProbabilityMeasure (lagrangeAIRSimulatorOpenings G air g qs challenges hp) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  have hsource : IsProbabilityMeasure
      (jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ : Fin M => 0)
        (canonicalAIRWitnessQueries g qs) h) := by
    rw [← canonicalAIR_observation_law]
    infer_instance
  unfold lagrangeAIRSimulatorOpenings
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with v
  unfold lagrangePolynomialMaskKernel
  let := lagrangePolynomialMaskMeasure_isProbabilityMeasure (hp := hp)
    (toyWitnessQuerySet qs) (fun i z => (G.vanishing i).eval z.val) G.constants
    (fun i z => lagrangeDecode (fun j => (G.vanishing j).eval z.val) G.constants
      (lagrangeAIRTotal G air g qs challenges v z) i)
  infer_instance

/-- Honest component openings have the simulator law under both paper masking
budgets. No individual unmasked component is assumed to factor through the
witness observations. -/
-- span: paper=lem:lagrange:decomposition:evaluation
theorem lagrangeAIR_openings_simulator_correct
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (hsafe : ∀ i z, z ∈ toyWitnessQuerySet qs → z ∉ G.cosets i)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H) :
    lagrangeAIRHonestOpenings G g qs w hp
        (lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw) =
      lagrangeAIRSimulatorOpenings G air g qs challenges hp := by
  have hQ : (toyWitnessQuerySet qs).card ≤ hp := by
    calc
      (toyWitnessQuerySet qs).card ≤ qs.Q_F.card + qs.Q_D.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ n_F + n_D := Nat.add_le_add qs.h_Q_F_card qs.h_Q_D_card
      _ ≤ hp := hp_budget
  rw [lagrangeAIRHonestOpenings,
    lagrangePolynomialJointLaw_factor _ hQ _ _
      (fun i z => G.vanishing_eval_ne_zero i (hsafe i z.val z.property))
      (G.constants_ne_zero _) _ _ _ (lagrangeAIRTotal G air g qs challenges)
      (lagrangeAIRComponents_total G air g hH qs hsafe challenges constraintPoly h_tied w hw),
    canonicalAIR_observation_law,
    jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
      H w (fun _ => 0) _ h
      (canonicalAIRWitnessQueries_degreeReduction g qs h_budget)
      (canonicalAIRWitnessQueries_disjoint g hg hH qs)]
  rfl

end ZkStarks
