import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Implication
import ZkStarks.Prob.Uniform
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.Decoupling
import ZkStarks.Assumptions

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob ZkStarks.Assumptions

namespace ZkStarks

/-! # Theorem 4: Zero-Knowledge for Toy Protocol

**PAPER REFERENCE:** Theorem 4 from "A note on adding zero-knowledge to STARK"

**Paper Claim:**
The IOP from Protocol 1 is perfect honest-verifier zero-knowledge.

**FORMALIZATION STATUS:**
- Witness uniformity: proved from Lemma 1
- Witness independence: proved from Lemma 1
- Simulator correctness: blocked on measure layer (needs measure equality)

Proved properties:
1. Uniformity of witness evaluations (from Lemma 1)
2. Independence from witness polynomials (from Lemma 1)

Blocked properties:
- Simulator correctness (needs measure equality infrastructure)
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

section TranscriptSpace

/-- The transcript of a ZK-STARK protocol interaction.

    For the toy protocol, the transcript includes:
    - Challenge values (λ, out-of-domain point z_F, in-domain points x_i from Q_D)
    - Witness evaluations ŵ_i(z) for all query points z ∈ Q_F ∪ Q_D
    - FRI proof transcript (commitments, query responses)

    Note: Q_D is present in the paper's Lemma 1 and Theorem 4, but the current
    formalization only captures Q_F (out-of-domain queries). -/
def ProtocolTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M : ℕ) (Q_F : Finset (GaloisField p e)) : Type :=
  -- Same as JointEvaluationSpace p e Q_F M
  JointEvaluationSpace p e Q_F M

/-- ProtocolTranscript is the same as JointEvaluationSpace, so it uses the same
    measurable space structure. -/
instance ProtocolTranscript.measurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M : ℕ} {Q_F : Finset (GaloisField p e)}
    [MeasurableSpace (EvaluationSpace Q_F)] :
    MeasurableSpace (ProtocolTranscript p e M Q_F) := by
  delta ProtocolTranscript
  infer_instance

instance ProtocolTranscript.discreteMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M : ℕ} {Q_F : Finset (GaloisField p e)}
    [MeasurableSpace (EvaluationSpace Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_F)] :
    DiscreteMeasurableSpace (ProtocolTranscript p e M Q_F) := by
  delta ProtocolTranscript
  infer_instance

end TranscriptSpace

section TranscriptMeasures

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns

/-! ## Honest and Simulator Transcript Measures

The toy protocol transcript consists of witness evaluations at query points.
We define the actual measures used in honest execution and simulation.

**Honest execution:** The prover computes ŵ_i = w_i + v_H · r_i with uniform randomizers r_i,
then evaluates at points in the Galois closure of Q_F. This gives measure
`honestTranscriptMeasure`.

**Simulation:** The simulator samples uniform evaluations directly without knowing the witnesses.
By Lemma 1, this produces the same distribution as honest execution.

Both measures are probability measures on `ProtocolTranscript p e M (galoisClosure qs.Q_F)`.

Note: Q_D is present in the paper but not modeled in the current transcript type.
-/

/-- The honest transcript measure for the toy protocol.

    This is the distribution of (ŵ_i(z))_{i ∈ [M], z ∈ Q̄} when:
    - Each ŵ_i = w_i + v_H · r_i with r_i ~ Uniform(F_p[X]^{< hdeg})
    - The randomizers r_i are independent across witnesses

    This equals `jointRandomizedWitnessEvaluationMeasure` on the Galois closure of Q_F. -/
def honestTranscriptMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (ProtocolTranscript p e M qs.Q_F) :=
  jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg

/-- The simulator transcript measure for the toy protocol.

    This is the uniform distribution over all possible transcript values.
    The simulator (without knowing the witnesses) samples each evaluation
    uniformly and independently from the extension field F.

    By Lemma 1, this equals the honest transcript measure (witness-independence). -/
def simulatorTranscriptMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (ProtocolTranscript p e M qs.Q_F) :=
  -- The simulator uses the zero witness; by witness independence (Lemma 1),
  -- this produces the same distribution as any other witness
  jointRandomizedWitnessEvaluationMeasure H (fun _ => 0) qs.Q_F hdeg

-- Note: IsProbabilityMeasure instances for the transcript measures are omitted.
-- They would require additional infrastructure to prove that product measures
-- of probability measures are probability measures. For now, the proof of
-- h_simulator_correct works directly with the measure equality.

end TranscriptMeasures

section ToyZKStatement

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns

/-- Theorem 4 - Perfect honest-verifier zero-knowledge for the toy protocol.

    The paper claims there exists a simulator producing transcripts with the same
    distribution as honest execution. This structure captures:

    **Proved (from Lemma 1):**
    - Witness evaluation uniformity (h_simulator_uniform)
    - Witness independence (h_simulator_independent)

    **Core ZK property (now explicit):**
    - The simulator transcript measure equals the honest transcript measure
      (h_simulator_correct)

    **Gap from paper:**
    - Q_D (in-domain queries) is not represented in the transcript type
    - The joint distribution over Q_F ∪ Q_D is not formalized
    - FRI transcript component is not modeled
    -/
structure ToyProtocolZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) where
  /-- Witness evaluations are uniform (from Lemma 1).
      Uses Lemma 1 (extension field evaluation) to prove uniformity. -/
  h_simulator_uniform :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ (i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsUniform H (w i) qs.Q_F hdeg

  /-- Simulator correctness: the simulator produces the same transcript distribution
      as honest execution.

      This states that `simulatorTranscriptMeasure qs = honestTranscriptMeasure qs w`.
      The equality follows from witness independence (Lemma 1): the simulator uses
      zero witnesses, but by independence, all witnesses produce the same distribution. -/
  h_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    simulatorTranscriptMeasure qs = honestTranscriptMeasure qs w

  /-- Evaluations are independent of which witness was used.
      Uses Lemma 1 (extension field evaluation) to prove independence. -/
  h_simulator_independent :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ (i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsIndependent H qs.Q_F hdeg

/-- Theorem 4 - The IOP from Protocol 1 is perfect honest-verifier ZK.

    This theorem constructs a ToyProtocolZK structure. All fields are now proved:
    - h_simulator_uniform: witness evaluations are uniform (Lemma 1)
    - h_simulator_correct: simulator equals honest measure (witness independence)
    - h_simulator_independent: evaluations are witness-independent (Lemma 1) -/
theorem toy_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (_w : Fin M → Polynomial (ZMod p))  -- Non-randomized witnesses
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    ToyProtocolZK H hdeg M n_F n_D qs h_bound h_H_nonempty h_h_pos := by
  constructor
  · -- h_simulator_uniform: Witness evaluations are uniform by Lemma 1
    intro w i
    intro _ _ _ _
    have h_card : (ZkStarks.galoisClosure qs.Q_F).card ≤ hdeg := galoisClosure_card_le_h qs h_bound
    exact ⟨h_card, randomizedEval_eq_uniform H (w i) (qs.Q_F) hdeg h_card qs.h_Q_F_disjoint⟩
  · -- h_simulator_correct: The simulator measure equals the honest measure
    -- This follows from witness independence (Lemma 1): all witnesses produce
    -- the same randomized evaluation distribution.
    intro w
    intro _ _ _ _
    -- Expand definitions: both are jointRandomizedWitnessEvaluationMeasure
    unfold simulatorTranscriptMeasure honestTranscriptMeasure
    -- By witness independence, each coordinate measure is equal
    -- Now prove each coordinate measure is equal using witness independence
    have h_coord_eq : ∀ i : Fin M,
      randomizedWitnessEvaluationMeasure H (w i) qs.Q_F hdeg =
      randomizedWitnessEvaluationMeasure H 0 qs.Q_F hdeg := by
      intro i
      apply witness_independence
      · -- The cardinality bound applies to the Galois closure (witness_independence uses galoisClosure Q)
        have h_card : (Prob.galoisClosure qs.Q_F).card ≤ hdeg := by
          unfold Prob.galoisClosure
          exact galoisClosure_card_le_h qs h_bound
        exact h_card
      · -- witness_independence needs disjointness for Q directly (not galoisClosure Q)
        exact qs.h_Q_F_disjoint
    -- Now prove the two product measures are equal by showing their coordinate
    -- measure functions are equal
    simp [jointRandomizedWitnessEvaluationMeasure, h_coord_eq]
  · -- h_simulator_independent: Evaluations are witness-independent by Lemma 1
    intro w i
    intro _ _ _ _
    have h_card : (ZkStarks.galoisClosure qs.Q_F).card ≤ hdeg := galoisClosure_card_le_h qs h_bound
    exact ⟨h_card, qs.h_Q_F_disjoint,
           fun w1 w2 => witness_independence H w1 w2 (qs.Q_F) hdeg h_card qs.h_Q_F_disjoint⟩

end ToyZKStatement

end ZkStarks
