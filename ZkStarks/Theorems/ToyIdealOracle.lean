module
public import ZkStarks.Lemmas.Protocol2Coupling
public import ZkStarks.Theorems.CanonicalAIRIntegration
public import ZkStarks.Framework.IdealOraclePMF
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h n_F n_D M : ℕ}

def witnessMaskPMF (p h M : ℕ) [Fact p.Prime] : PMF (Fin M → PolynomialsDegreeLt p h) :=
  FiniteLaw.uniform

omit [Fact (e > 0)] in
lemma witnessMaskPMF_toMeasure :
    (witnessMaskPMF p h M).toMeasure = canonicalAIRWitnessMaskMeasure p h M := by
  rw [witnessMaskPMF, FiniteLaw.uniform_toMeasure, canonicalAIRWitnessMaskMeasure]
  congr 1
  apply Measure.ext_of_singleton
  intro r
  let : ∀ _ : Fin M, SigmaFinite (uniformPolynomialCountingMeasure p h) :=
    fun _ => inferInstanceAs (SigmaFinite (Measure.count : Measure (PolynomialsDegreeLt p h)))
  simp [Measure.pi_singleton, uniformPolynomialCountingMeasure]

/-- The Protocol 1 oracle family, fixed by the witness masks before queries. -/
def protocol1OraclePolynomials (w : Fin M → Polynomial (ZMod p))
    (r : Fin M → PolynomialsDegreeLt p h) : Fin M → Polynomial (GaloisField p e) :=
  fun i => (canonicalAIRRandomizedWitness H w r i).map (algebraMap (ZMod p) (GaloisField p e))

omit [Fact (e > 0)] in
lemma protocol1OraclePolynomials_degree
    (w : Fin M → Polynomial (ZMod p)) (hw : ∀ i, (w i).degree < H.card)
    (r : Fin M → PolynomialsDegreeLt p h) (i : Fin M) :
    (protocol1OraclePolynomials (e := e) (H := H) w r i).degree < H.card + h := by
  rw [protocol1OraclePolynomials, Polynomial.degree_map]
  apply (Polynomial.degree_add_le _ _).trans_lt
  apply max_lt
  · exact (hw i).trans_le (by exact_mod_cast Nat.le_add_right H.card h)
  · rw [Polynomial.degree_mul, vanishingPoly.degree_eq_card]
    have hr := (r i).property
    simpa only [Nat.cast_add] using
      (WithBot.add_lt_add_left (x := (↑H.card : WithBot ℕ)) WithBot.coe_ne_bot hr)

namespace Protocol1Ideal

variable {Coins : Type*} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins] [Countable Coins]
variable (queries : Coins → QuerySet' p e H h n_F n_D)

abbrev Observation (c : Coins) := JointEvaluationSpace p e (toyWitnessQuerySet (queries c)) M

/-- Internal observations include Galois conjugates. The public continuation
receives their restriction to the requested query points. -/
abbrev View := Σ c : Coins, Observation (M := M) queries c × MaskBatchTranscript p e (queries c).Q_D

abbrev QueryView := Σ c : Coins,
  (Fin M → toyWitnessQuerySet (queries c) → GaloisField p e) ×
    MaskBatchTranscript p e (queries c).Q_D

local instance : MeasurableSpace (View (M := M) queries) := ⊤

local instance (Q : Finset (GaloisField p e)) : Fintype (JointEvaluationSpace p e Q M) := by
  unfold JointEvaluationSpace
  infer_instance

/-- Restrict the sampled Galois-compatible observation to the required query
values. The interpolating simulator receives only these values. -/
def values (c : Coins) (v : Observation (M := M) queries c)
    (i : Fin M) (z : toyWitnessQuerySet (queries c)) : GaloisField p e :=
  v i ⟨z.val, lagrange_mem_galoisClosure_of_mem z.property⟩

def project (v : View (M := M) queries) : QueryView (M := M) queries :=
  ⟨v.1, (values queries v.1 v.2.1, v.2.2)⟩

/-- Both the witness oracles and the mask oracle are sampled before the
independent query choices and batching challenge. -/
def honestLaw
    (points : ∀ c, Fin n_F ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) (w : Fin M → Polynomial (ZMod p)) : Measure (View (M := M) queries) :=
  protocol2PreQueryLaw (H := H) (hdeg := h) (fun c => (queries c).Q_D) lambda
    (fun c j => (points c j).val) (canonicalAIRWitnessMaskMeasure p h M) coins
    (fun c => jointRandomizedWitnessEvaluationFun H w (toyWitnessQuerySet (queries c)))
    (protocol1OraclePolynomials (H := H) w) (fun c v => ⟨c, v⟩)

/-- The simulator presamples coins, samples the zero-witness opening law,
constructs interpolating surrogates, and runs the masked batch experiment. -/
def simulatorLaw
    (points : ∀ c, Fin n_F ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) : Measure (View (M := M) queries) :=
  coins.bind fun c =>
    (jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ : Fin M => 0)
      (toyWitnessQuerySet (queries c)) h).bind fun v =>
        Measure.map (fun batch => ⟨c, (v, batch)⟩)
          (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := h) (queries c).Q_D
            (protocol2FamilyBatch (lambda c) (fun j => (points c j).val)
              (protocol2Surrogates (toyWitnessQuerySet (queries c)) (values queries c v))))

lemma honestLaw_isProbabilityMeasure
    (points : ∀ c, Fin n_F ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) [IsProbabilityMeasure coins] (w : Fin M → Polynomial (ZMod p)) :
    IsProbabilityMeasure (honestLaw queries points lambda coins w) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  rw [honestLaw, protocol2PreQueryLaw_eq_conditional _ _ _ _ _ _ _ _
    (fun _ => Measurable.of_discrete)]
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with c
  let := protocol2CoupledLaw_isProbabilityMeasure (H := H) (hdeg := h) (queries c).Q_D
    (lambda c) (fun j => (points c j).val) (canonicalAIRWitnessMaskMeasure p h M)
    (jointRandomizedWitnessEvaluationFun H w (toyWitnessQuerySet (queries c)))
    (protocol1OraclePolynomials (H := H) w)
  infer_instance

omit [Countable Coins] in
lemma simulatorLaw_isProbabilityMeasure
    (points : ∀ c, Fin n_F ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) [IsProbabilityMeasure coins] :
    IsProbabilityMeasure (simulatorLaw (M := M) queries points lambda coins) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  unfold simulatorLaw
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with c
  have hsource : IsProbabilityMeasure
      (jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ : Fin M => 0)
        (toyWitnessQuerySet (queries c)) h) := by
    rw [← canonicalAIR_observation_law]
    infer_instance
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with v
  let := paperMaskBatchTranscriptProbabilityMeasure_isProbabilityMeasure (H := H) (hdeg := h)
    (queries c).Q_D (protocol2FamilyBatch (lambda c) (fun j => (points c j).val)
      (protocol2Surrogates (toyWitnessQuerySet (queries c)) (values queries c v)))
  infer_instance

/-- The honest law is coupled through its actual oracle polynomials. Lemma 1
replaces its observation law; Lemma 2 replaces the conditional full batch law.
Verifier queries may vary with the recorded independent coins. -/
theorem honestLaw_eq_simulatorLaw
    (points : ∀ c, Fin n_F ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) [IsProbabilityMeasure coins]
    (hbudget : e * n_F + n_D ≤ h)
    (hsafe : ∀ c (x : (queries c).Q_D) j,
      algebraMap (ZMod p) (GaloisField p e) x.val ≠ (points c j).val)
    (w : Fin M → Polynomial (ZMod p)) (hw : ∀ i, (w i).degree < H.card) :
    honestLaw queries points lambda coins w = simulatorLaw (M := M) queries points lambda coins := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  rw [honestLaw, protocol2PreQueryLaw_eq_conditional _ _ _ _ _ _ _ _
    (fun _ => Measurable.of_discrete)]
  apply Measure.bind_congr_right
  filter_upwards [] with c
  have hQ : (toyWitnessQuerySet (queries c)).card ≤ H.card + h := by
    have he : 1 ≤ e := Nat.succ_le_of_lt (Fact.out : 0 < e)
    calc
      (toyWitnessQuerySet (queries c)).card ≤ (queries c).Q_F.card + (queries c).Q_D.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ n_F + n_D := Nat.add_le_add (queries c).h_Q_F_card (queries c).h_Q_D_card
      _ ≤ H.card + h := by nlinarith [Nat.mul_le_mul_right n_F he]
  rw [protocol2CoupledLaw_factor (toyWitnessQuerySet (queries c)) hQ _ _ _
    (fun j => Finset.mem_union_left _ (points c j).property)
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    (hsafe c) _ _ _ (values queries c)
    (protocol1OraclePolynomials_degree w hw)]
  · rw [canonicalAIR_observation_law,
      jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
        H w (fun _ => 0) _ h (toyWitnessQuerySet_degreeReduction (queries c) hbudget)
        (toyWitnessQuerySet_disjoint (queries c)),
      Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    apply Measure.bind_congr_right
    filter_upwards [] with v
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  · intro r i z
    simp [protocol1OraclePolynomials, canonicalAIRRandomizedWitness, values,
      jointRandomizedWitnessEvaluationFun, randomizedWitnessEvaluationFun,
      randomizedWitnessEval, Polynomial.aeval_def]

end Protocol1Ideal

/-- Theorem 4 at the ideal-oracle level. The continuation receives the entire
masked batch and all permitted opening values, so it may implement the
remaining randomized FRI interaction. Both oracle sources precede verifier
queries in the honest experiment. -/
-- span: paper=thm:zk
theorem theorem4_protocol1_toy_iop_hvzk
    {Coins Next : Type*} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
    [Countable Coins] [MeasurableSpace Next]
    (queries : Coins → QuerySet' p e H h n_F n_D)
    (points : ∀ c, Fin n_F ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : Measure Coins) [IsProbabilityMeasure coins]
    (hbudget : e * n_F + n_D ≤ h)
    (hsafe : ∀ c (x : (queries c).Q_D) j,
      algebraMap (ZMod p) (GaloisField p e) x.val ≠ (points c j).val)
    (w : Fin M → Polynomial (ZMod p)) (hw : ∀ i, (w i).degree < H.card)
    (continuation : Protocol1Ideal.QueryView (M := M) queries → ProbabilityMeasure Next) :
    (Protocol1Ideal.honestLaw queries points lambda coins w).bind
        (fun v => (continuation (Protocol1Ideal.project queries v)).toMeasure) =
      (Protocol1Ideal.simulatorLaw (M := M) queries points lambda coins).bind
        (fun v => (continuation (Protocol1Ideal.project queries v)).toMeasure) := by
  rw [Protocol1Ideal.honestLaw_eq_simulatorLaw queries points lambda coins hbudget hsafe w hw]

end ZkStarks
