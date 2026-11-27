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

def values (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (v : CanonicalAIREnlargedOpenings g qs M n) :
    Fin (M + (n + 1)) → toyWitnessQuerySet qs → GaloisField p e :=
  Fin.append (fun i z => v.1 i (canonicalAIRQueryPoint g qs z)) v.2

lemma polynomials_values
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) (i : Fin (M + (n + 1))) (z : toyWitnessQuerySet qs) :
    (polynomials G air g hH challenges constraintPoly h_tied w hw s i).eval z.val =
      values g qs (observe g qs w
        (maskedComponents G air g hH challenges constraintPoly h_tied w hw) s) i z := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [polynomials, values, observe, protocol1OraclePolynomials,
      canonicalAIRRandomizedWitness, jointRandomizedWitnessEvaluationFun,
      randomizedWitnessEvaluationFun, randomizedWitnessEval, canonicalAIRQueryPoint,
      Polynomial.aeval_def]
  · simp only [polynomials, values, observe, Fin.append_right]

section LaterCoins

variable {Coins : Type*} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins] [Countable Coins]
variable (g : ZMod p) (queries : Coins → QuerySet' p e H h n_F n_D)

abbrev View := Σ c : Coins,
  CanonicalAIREnlargedOpenings g (queries c) M n × MaskBatchTranscript p e (queries c).Q_D

abbrev QueryView := Σ c : Coins,
  AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) (queries c).Q_F (queries c).Q_D ×
    MaskBatchTranscript p e (queries c).Q_D

local instance : MeasurableSpace (View (M := M) (n := n) g queries) := ⊤

def project (v : View (M := M) (n := n) g queries) : QueryView (M := M) (n := n) queries :=
  ⟨v.1, (canonicalAIRProjectOpenings g (queries v.1) v.2.1, v.2.2)⟩

def honestLaw
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (points : ∀ c, Fin n_F → (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) (w : Fin M → Polynomial (ZMod p))
    (hw : airTraceSatisfiesOnH air g w H) (hp : ℕ) : Measure (View (M := M) (n := n) g queries) :=
  protocol2PreQueryLaw (H := H) (hdeg := max ((n + 2) * h) hp)
    (fun c => (queries c).Q_D) lambda (fun c j => (points c j).val)
    (sourceLaw p e h hp M n) coins
    (fun c => observe g (queries c) w
      (maskedComponents G air g hH challenges constraintPoly h_tied w hw))
    (polynomials G air g hH challenges constraintPoly h_tied w hw)
    (fun c v => ⟨c, v⟩)

def simulatorLaw
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (challenges : AIRChallenges (GaloisField p e))
    (points : ∀ c, Fin n_F → (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) (hp : ℕ) : Measure (View (M := M) (n := n) g queries) :=
  coins.bind fun c => (lagrangeAIRSimulatorOpenings G air g (queries c) challenges hp).bind fun v =>
    Measure.map (fun batch => ⟨c, (v, batch)⟩)
      (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := max ((n + 2) * h) hp)
        (queries c).Q_D (protocol2FamilyBatch (lambda c) (fun j => (points c j).val)
          (protocol2Surrogates (toyWitnessQuerySet (queries c)) (values g (queries c) v))))

/-- After the AIR challenge is fixed, the honest experiment samples both
oracle families and R before later verifier choices. Both masking budgets and
the actual AIR degree rules are used in its simulation proof. -/
theorem honestLaw_eq_simulatorLaw
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (hcard : ∀ i, (G.cosets i).card = H.card)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ n + 2)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (points : ∀ c, Fin n_F → (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) [IsProbabilityMeasure coins]
    (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
    (hsafe : ∀ c i z, z ∈ toyWitnessQuerySet (queries c) → z ∉ G.cosets i)
    (hdeep : ∀ c (x : (queries c).Q_D) j,
      algebraMap (ZMod p) (GaloisField p e) x.val ≠ (points c j).val)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card) :
    honestLaw g queries G air hH challenges constraintPoly h_tied points lambda coins w hw hp =
      simulatorLaw g queries G air challenges points lambda coins hp := by
  let := sourceLaw_isProbabilityMeasure (p := p) (e := e) (h := h) (hp := hp) (M := M) (n := n)
  rw [honestLaw, protocol2PreQueryLaw_eq_conditional _ _ _ _ _ _ _ _
    (fun _ => Measurable.of_discrete)]
  apply Measure.bind_congr_right
  filter_upwards [] with c
  have hQ : (toyWitnessQuerySet (queries c)).card ≤ H.card + max ((n + 2) * h) hp := by
    have he : 1 ≤ e := Nat.succ_le_of_lt (Fact.out : 0 < e)
    have hcounts : n_F + n_D ≤ h := by nlinarith [Nat.mul_le_mul_right n_F he]
    have hbig : h ≤ max ((n + 2) * h) hp :=
      (by nlinarith : h ≤ (n + 2) * h).trans (le_max_left _ _)
    calc
      (toyWitnessQuerySet (queries c)).card ≤ (queries c).Q_F.card + (queries c).Q_D.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ n_F + n_D := Nat.add_le_add (queries c).h_Q_F_card (queries c).h_Q_D_card
      _ ≤ H.card + max ((n + 2) * h) hp := by omega
  rw [protocol2CoupledLaw_factor (toyWitnessQuerySet (queries c)) hQ _ _ _
    (fun j => Finset.mem_union_left _ (points c j).property)
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    (hdeep c) _ _ _ (values g (queries c))
    (polynomials_degree G hcard air g hH challenges constraintPoly h_tied h_rules h_sel hpos w hw hwdegree)
    (polynomials_values G air g hH (queries c) challenges constraintPoly h_tied w hw)]
  have hobs : Measure.map (observe g (queries c) w
      (maskedComponents G air g hH challenges constraintPoly h_tied w hw))
      (sourceLaw p e h hp M n) =
        lagrangeAIRSimulatorOpenings G air g (queries c) challenges hp := by
    unfold maskedComponents
    rw [observe_law,
      lagrangeAIR_openings_simulator_correct G air g hg hH (queries c) (hsafe c)
        hbudget hpbudget challenges constraintPoly h_tied w hw]
  rw [hobs, Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with v
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

end LaterCoins

end ZkStarks.LagrangeIdeal
