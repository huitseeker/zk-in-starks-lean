module
public import ZkStarks.Theorems.CanonicalAIRIntegration
public import ZkStarks.Framework.IdealOraclePMF
public import Mathlib.Logic.Equiv.Fin.Basic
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

/-- The randomized Protocol 1 witness satisfies the `|H| + h` degree budget,
including when it is zero. -/
lemma canonicalAIRRandomizedWitness_natDegree_lt
    (w : Fin M → Polynomial (ZMod p)) (r : Fin M → PolynomialsDegreeLt p h)
    (hw : ∀ i, (w i).degree < H.card) (hpos : 1 ≤ h) (j : Fin M) :
    (canonicalAIRRandomizedWitness H w r j).natDegree < H.card + h := by
  by_cases hz : canonicalAIRRandomizedWitness H w r j = 0
  · rw [hz, Polynomial.natDegree_zero]
    omega
  · apply (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
    rw [canonicalAIRRandomizedWitness]
    apply (Polynomial.degree_add_le _ _).trans_lt
    apply max_lt
    · exact (hw j).trans_le (by exact_mod_cast Nat.le_add_right H.card h)
    · simpa only [Polynomial.degree_mul, vanishingPoly.degree_eq_card, Nat.cast_add] using
        WithBot.add_lt_add_left (x := (↑H.card : WithBot ℕ)) WithBot.coe_ne_bot
          ((r j).property)

namespace Protocol1Ideal

variable {Coins : Type*}
variable (queries : Coins → QuerySet' p e H h n_F n_D)

abbrev Observation (c : Coins) := JointEvaluationSpace p e (toyWitnessQuerySet (queries c)) M

/-- Internal observations include Galois conjugates. The public continuation
receives their restriction to the requested query points. -/
abbrev View := Σ c : Coins, Observation (M := M) queries c × MaskBatchTranscript p e (queries c).Q_D

abbrev QueryView := Σ c : Coins,
  (Fin M → toyWitnessQuerySet (queries c) → GaloisField p e) ×
    MaskBatchTranscript p e (queries c).Q_D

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

def openingPMF (c : Coins) : PMF (Observation (M := M) queries c) :=
  (witnessMaskPMF p h M).map
    (jointRandomizedWitnessEvaluationFun H (fun _ : Fin M => 0) (toyWitnessQuerySet (queries c)))

/-- Assign the generic batch's consecutive powers to the rows of Equation (2).
Each polynomial gets one block of q distinct points, even when q < n_F. -/
def claimOrder {q : ℕ} : (Fin M × Fin q) ≃ (Fin M × Fin q) :=
  ((Fintype.equivFin _).trans (finCongr (by simp))).trans finProdFinEquiv.symm

/-- The unmasked part of Equation (2), with zero-based indices in Lean. -/
theorem batch_eq_sum {F : Type*} [Field F] {Q : Finset F}
    (points : Fin Q.card ≃ Q) (lambda : F) (w : Fin M → F[X]) :
    protocol2ClaimBatch lambda (fun j : Fin M × Fin Q.card => (claimOrder j).1)
      (fun j => (points (claimOrder j).2).val) w =
    ∑ i : Fin M, lambda ^ (Q.card * i.val) •
      ∑ j : Fin Q.card, lambda ^ (j.val + 1) • protocol2FamilyQuotient (w i) (points j).val := by
  unfold protocol2ClaimBatch
  simp only [Finset.smul_sum]
  conv_rhs => rw [← Fintype.sum_prod_type', ← Equiv.sum_comp claimOrder]
  refine Finset.sum_congr rfl fun k _ => ?_
  have t : finProdFinEquiv (claimOrder k) =
      finCongr (by simp) (Fintype.equivFin _ k) := finProdFinEquiv.apply_symm_apply _
  have u := congrArg Fin.val t
  change (claimOrder k).2.val + Q.card * (claimOrder k).1.val =
    (Fintype.equivFin _ k).val at u
  rw [← u, Nat.add_comm _ (Q.card * _), Nat.add_assoc, pow_add, mul_smul]

/-- Both the witness oracles and R are sampled before the independent query
choices and batching challenge. The unit early challenge adds no randomness. -/
def honestLaw
    (points : ∀ c, Fin (queries c).Q_F.card ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : PMF Coins) (w : Fin M → Polynomial (ZMod p)) : PMF (View (M := M) queries) :=
  (IdealOraclePMF.honestLaw (H := H) (hdeg := h)
    (fun (_ : Unit) c => (queries c).Q_D) (fun _ => lambda)
    (fun _ c (j : Fin M × Fin (queries c).Q_F.card) => (claimOrder j).1)
    (fun _ c j => (points c (claimOrder j).2).val)
    (witnessMaskPMF p h M) (PMF.pure ()) (fun _ => coins)
    (fun _ c => jointRandomizedWitnessEvaluationFun H w (toyWitnessQuerySet (queries c)))
    (fun _ => protocol1OraclePolynomials (H := H) w)).map (fun v => v.2)

/-- Presample verifier choices, sample zero-witness openings, and construct
surrogates for all claims before simulating the entire masked batch. -/
def simulatorLaw
    (points : ∀ c, Fin (queries c).Q_F.card ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : PMF Coins) : PMF (View (M := M) queries) :=
  (IdealOraclePMF.simulatorLaw (H := H) (hdeg := h)
    (fun (_ : Unit) c _ => toyWitnessQuerySet (queries c)) (fun _ c => (queries c).Q_D)
    (fun _ => lambda) (fun _ c (j : Fin M × Fin (queries c).Q_F.card) => (claimOrder j).1)
    (fun _ c j => (points c (claimOrder j).2).val) (PMF.pure ()) (fun _ => coins)
    (fun _ => openingPMF (M := M) queries) (fun _ => values queries)).map (fun v => v.2)

/-- Lemma 1 replaces the joint observation law. Claim-specific Lemma 2
compares the actual full polynomial source with the simulator's interpolants. -/
theorem honestLaw_eq_simulatorLaw
    (points : ∀ c, Fin (queries c).Q_F.card ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : PMF Coins) (hbudget : e * n_F + n_D ≤ h)
    (hsafe : ∀ c (x : (queries c).Q_D) j,
      algebraMap (ZMod p) (GaloisField p e) x.val ≠ (points c j).val)
    (w : Fin M → Polynomial (ZMod p)) (hw : ∀ i, (w i).degree < H.card) :
    honestLaw queries points lambda coins w = simulatorLaw (M := M) queries points lambda coins := by
  have hQ (c : Coins) : (toyWitnessQuerySet (queries c)).card ≤ H.card + h := by
    have he : 1 ≤ e := Nat.succ_le_of_lt (Fact.out : 0 < e)
    calc
      (toyWitnessQuerySet (queries c)).card ≤ (queries c).Q_F.card + (queries c).Q_D.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ n_F + n_D := Nat.add_le_add (queries c).h_Q_F_card (queries c).h_Q_D_card
      _ ≤ H.card + h := by nlinarith [Nat.mul_le_mul_right n_F he]
  unfold honestLaw simulatorLaw
  apply congrArg (PMF.map (fun v : (Σ _ : Unit, View (M := M) queries) => v.2))
  apply IdealOraclePMF.honestLaw_eq_simulatorLaw
    (H := H) (hdeg := h) (m := M) (J := fun (_ : Unit) c => Fin M × Fin (queries c).Q_F.card)
    (S := Fin M → PolynomialsDegreeLt p h) (Early := Unit) (Coins := Coins)
    (V := fun _ c => Observation (M := M) queries c) _ _ _ _ _ (fun _ c _ => hQ c)
    (fun _ c j => Finset.mem_union_left _ (points c (claimOrder j).2).property)
    (fun _ _ _ x hx => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    (fun _ c x j => hsafe c x (claimOrder j).2) _ _ _ _ _ _ _
    (fun _ => protocol1OraclePolynomials_degree w hw)
  · intro _ c r i z
    simp [protocol1OraclePolynomials, canonicalAIRRandomizedWitness, values,
      jointRandomizedWitnessEvaluationFun, randomizedWitnessEvaluationFun,
      randomizedWitnessEval, Polynomial.aeval_def]
  · intro _ c
    simpa [← PMF.toMeasure_inj, openingPMF, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      witnessMaskPMF_toMeasure, canonicalAIR_observation_law] using
      (lemma1_extension_field_evaluation (queries c) hbudget w (fun _ => 0)).2

end Protocol1Ideal

/-- Theorem 4 at the ideal-oracle level. The continuation receives the entire
masked batch and all permitted opening values, so it may implement the
remaining randomized FRI interaction. Both oracle sources precede verifier
queries in the honest experiment. The public enumeration of the distinct
points can use `IdealOraclePMF.firstOccurrence` for draws with replacement. -/
-- span: paper=thm:zk
theorem theorem4_protocol1_toy_iop_hvzk
    {Coins Next : Type*}
    (queries : Coins → QuerySet' p e H h n_F n_D)
    (points : ∀ c, Fin (queries c).Q_F.card ≃ (queries c).Q_F) (lambda : Coins → GaloisField p e)
    (coins : PMF Coins)
    (hbudget : e * n_F + n_D ≤ h)
    (hsafe : ∀ c (x : (queries c).Q_D) j,
      algebraMap (ZMod p) (GaloisField p e) x.val ≠ (points c j).val)
    (w : Fin M → Polynomial (ZMod p)) (hw : ∀ i, (w i).degree < H.card)
    (continuation : Protocol1Ideal.QueryView (M := M) queries → PMF Next) :
    (Protocol1Ideal.honestLaw queries points lambda coins w).bind
        (fun v => continuation (Protocol1Ideal.project queries v)) =
      (Protocol1Ideal.simulatorLaw (M := M) queries points lambda coins).bind
        (fun v => continuation (Protocol1Ideal.project queries v)) := by
  rw [Protocol1Ideal.honestLaw_eq_simulatorLaw queries points lambda coins hbudget hsafe w hw]

end ZkStarks
