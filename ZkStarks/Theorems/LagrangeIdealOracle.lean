module
public import ZkStarks.Theorems.LagrangeAIRIntegration
public import ZkStarks.Theorems.ToyIdealOracle
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks.LagrangeIdeal

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ}

abbrev Source (p e h hp M n : ℕ) [Fact p.Prime] [Fact (e > 0)] :=
  (Fin M → PolynomialsDegreeLt p h) ×
    (Fin n → Polynomial.degreeLT (GaloisField p e) hp)

local instance : MeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) := ⊤
local instance : MeasurableSpace (GaloisField p e) := ⊤
local instance (Q : Finset (GaloisField p e)) : Fintype (JointEvaluationSpace p e Q M) := by
  unfold JointEvaluationSpace
  infer_instance
attribute [local instance] boundedPolynomialFintype

/-- Independent witness masks and quotient masks, both retained as full
polynomials in the prover state. -/
def sourceLaw (p e h hp M n : ℕ) [Fact p.Prime] [Fact (e > 0)] :
    Measure (Source p e h hp M n) :=
  (canonicalAIRWitnessMaskMeasure p h M).prod
    (canonicalUniformMasks (Polynomial.degreeLT (GaloisField p e) hp) n)

lemma sourceLaw_isProbabilityMeasure : IsProbabilityMeasure (sourceLaw p e h hp M n) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  let := canonicalUniformMasks_isProbabilityMeasure (n := n) (Polynomial.degreeLT (GaloisField p e) hp)
  unfold sourceLaw
  infer_instance

/-- The honest quotient oracles depend on the full randomized witness and the
AIR batching challenge, before later DEEP and FRI queries. -/
def maskedComponents
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) : Fin (n + 1) → Polynomial (GaloisField p e) :=
  lagrangeMaskPolynomials G.vanishing G.constants
    (lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw s.1)
    (fun j => (s.2 j).val)

/-- One common family supplies both the permitted openings and the DEEP batch. -/
def polynomials
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) : Fin (M + (n + 1)) → Polynomial (GaloisField p e) :=
  Fin.append (protocol1OraclePolynomials (H := H) w s.1)
    (maskedComponents G air g hH challenges constraintPoly h_tied w hw s)

/-- Enlarged openings used internally for the masking proof. -/
def observe
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (components : Source p e h hp M n → Fin (n + 1) → Polynomial (GaloisField p e))
    (s : Source p e h hp M n) : CanonicalAIREnlargedOpenings g qs M n :=
  (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) s.1,
    fun i z => (components s i).eval z.val)

lemma observe_law
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (components : (Fin M → PolynomialsDegreeLt p h) → Fin (n + 1) → Polynomial (GaloisField p e)) :
    Measure.map (observe g qs w (fun s => lagrangeMaskPolynomials G.vanishing G.constants
        (components s.1) (fun j => (s.2 j).val))) (sourceLaw p e h hp M n) =
      lagrangeAIRHonestOpenings G g qs w hp components := by
  let := canonicalUniformMasks_isProbabilityMeasure (n := n) (Polynomial.degreeLT (GaloisField p e) hp)
  rw [lagrangeAIRHonestOpenings_eq_polynomial_map, sourceLaw, Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with r
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Both kinds of honest oracle fit the exact common Lagrange source budget. -/
theorem polynomials_degree
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (hcard : ∀ i, (G.cosets i).card = H.card)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ n + 2)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1)
    (hpos : 1 ≤ h)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (s : Source p e h hp M n) (i : Fin (M + (n + 1))) :
    (polynomials G air g hH challenges constraintPoly h_tied w hw s i).degree <
      (H.card + max ((n + 2) * h) hp : ℕ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [polynomials, Fin.append_left]
    apply (protocol1OraclePolynomials_degree w hwdegree s.1 j).trans_le
    have hle : h ≤ max ((n + 2) * h) hp :=
      (by nlinarith : h ≤ (n + 2) * h).trans (le_max_left _ _)
    exact_mod_cast Nat.add_le_add_left hle H.card
  · rw [polynomials, Fin.append_right]
    let dq := AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied
      (canonicalAIRRandomizedWitness H w s.1)
      (canonicalAIRRandomizedWitness_satisfies air g hH w hw s.1)
    have hrandom : ∀ j, (canonicalAIRRandomizedWitness H w s.1 j).natDegree < H.card + h := by
      intro j
      by_cases hz : canonicalAIRRandomizedWitness H w s.1 j = 0
      · rw [hz, Polynomial.natDegree_zero]
        omega
      · apply (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
        have hdeg := protocol1OraclePolynomials_degree (e := e) w hwdegree s.1 j
        rwa [protocol1OraclePolynomials, Polynomial.degree_map] at hdeg
    have hqnat := dq.quotient_degree_lt_paper_budget air H g challenges constraintPoly
      (canonicalAIRRandomizedWitness H w s.1) h h_rules h_sel hrandom hpos
    have hq : dq.quotient.degree < ((n + 1) * H.card + (n + 2) * h : ℕ) :=
      (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hqnat)
    exact G.maskedComponents_degree dq.quotient H.card ((n + 2) * h) hp hcard hq s.2 j

end ZkStarks.LagrangeIdeal
