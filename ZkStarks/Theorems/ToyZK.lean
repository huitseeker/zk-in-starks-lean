import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Implication
import ZkStarks.Prob.Uniform
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.Decoupling

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Theorem 4: Zero-Knowledge for Toy Protocol

**PAPER REFERENCE:** Theorem 4 from "A note on adding zero-knowledge to STARK"

**Paper Claim:**
The IOP from Protocol 1 is perfect honest-verifier zero-knowledge.

**FORMALIZATION STATUS:**
- Witness uniformity: proved from Lemma 1
- Witness independence: proved from Lemma 1
- Simulator correctness: proved via witness independence on joint measure

Proved properties:
1. Uniformity of witness evaluations (from Lemma 1)
2. Independence from witness polynomials (from Lemma 1)
3. Simulator transcript measure equals honest transcript measure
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
`honestTranscriptMeasure`. Normalized probability variants are exposed below
for the theorem-level distribution statement.

**Simulation:** The simulator samples uniform evaluations directly without knowing the witnesses.
By Lemma 1, this produces the same distribution as honest execution.

The finite measures are convenient for compatibility with the Layer 2 interfaces.
The corresponding normalized probability measures are
`honestTranscriptProbabilityMeasure` and `simulatorTranscriptProbabilityMeasure`.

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

    This is the finite simulator measure on witness-evaluation transcripts.
    The simulator uses zero witnesses; by witness independence, this has the
    same finite law as honest execution for any witness.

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

/-- The normalized honest transcript probability measure for the toy protocol. -/
def honestTranscriptProbabilityMeasure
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
  jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg

/-- The normalized simulator transcript probability measure for the toy protocol. -/
def simulatorTranscriptProbabilityMeasure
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
  jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ => 0) qs.Q_F hdeg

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
    - The normalized simulator transcript probability measure equals the normalized
      honest transcript probability measure (h_simulator_probability_correct)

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
      The equality follows from witness independence (Lemma 1) on the joint measure:
      all witnesses produce the same randomized evaluation distribution. -/
  h_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    simulatorTranscriptMeasure qs = honestTranscriptMeasure qs w

  /-- Probability-level simulator correctness: the normalized simulator transcript
      distribution equals the normalized honest transcript distribution. -/
  h_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    simulatorTranscriptProbabilityMeasure qs = honestTranscriptProbabilityMeasure qs w

  /-- Evaluations are independent of which witness was used.
      Uses Lemma 1 (extension field evaluation) to prove independence. -/
  h_simulator_independent :
    ∀ (_w : Fin M → Polynomial (ZMod p)),
    ∀ (_i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsIndependent H qs.Q_F hdeg

/-- Theorem 4 - The IOP from Protocol 1 is perfect honest-verifier ZK.

    This theorem constructs a ToyProtocolZK structure. All fields are now proved:
    - h_simulator_uniform: witness evaluations are uniform (Lemma 1)
    - h_simulator_correct: simulator equals honest measure (witness independence)
    - h_simulator_probability_correct: normalized simulator equals honest distribution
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
    intro w i _ _ _ _
    exact evaluationsUniform_of_card_mul_le H (w i) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_correct: The simulator measure equals the honest measure
    -- This follows from witness independence (Lemma 1): all witnesses produce
    -- the same randomized evaluation distribution.
    intro w _ _ _ _
    -- Use the joint measure witness independence lemma from the helper layer:
    -- the product measure over all witnesses is independent of the witness choice.
    symm
    exact jointRandomizedWitnessEvaluationMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_probability_correct: normalized simulator equals honest distribution
    intro w _ _ _ _
    symm
    exact jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_independent: Evaluations are witness-independent by Lemma 1
    intro w i _ _ _ _
    have h_card : (ZkStarks.galoisClosure qs.Q_F).card ≤ hdeg := galoisClosure_card_le_h qs h_bound
    exact ⟨h_card, qs.h_Q_F_disjoint,
           fun w1 w2 => witness_independence_of_card_mul_le H w1 w2 (qs.Q_F) hdeg
             (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint⟩

end ToyZKStatement

end ZkStarks
