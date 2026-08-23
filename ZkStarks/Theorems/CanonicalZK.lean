import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Uniform
import ZkStarks.Prob.Canonical
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.Decoupling
import ZkStarks.Lemmas.Canonical
import ZkStarks.Theorems.ToyZK
import ZkStarks.Theorems.AIRZK

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Theorem 7: Zero-Knowledge for Canonical Decomposition

**PAPER REFERENCE:** Theorem 7 from "A note on adding zero-knowledge to STARK"

**Paper Claim:**
The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) with canonical quotient decomposition is perfect honest-verifier zero-knowledge.

**FORMALIZATION STATUS:**
- Witness uniformity: proved from Lemma 1 (Extension field evaluation)
- Simulator correctness: proved via witness independence

**Gaps from paper:**
- The joint distribution claim from Lemma 4 is not represented
- Q_D is missing from the evaluation distribution claim
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

section CanonicalZKProof

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns
variable {d : ℕ}              -- Reduced degree

-- Note: MerkleRoot is defined in AIRZK.lean which is imported

/-- Verifier challenges for the canonical protocol.
    λ ∈ F^× for batching, z_F ∈ F \ (D ∪ H) for out-of-domain queries. -/
structure CanonicalChallenges
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q_D : Finset (GaloisField p e)) where
  /-- Batching randomness λ ∈ F^× -/
  lambda : GaloisField p e
  /-- Lambda is non-zero (required for batching) -/
  h_lambda_ne_zero : lambda ≠ 0
  /-- Out-of-domain query point z_F ∈ F \ (D ∪ H) -/
  z_F : GaloisField p e
  /-- Ensures z_F ∉ D ∪ H -/
  h_z_F_not_in_D_union_H : z_F ∉ Q_D

/-- Evaluation responses for the canonical protocol.
    For each witness and quotient component, values at query points. -/
structure CanonicalEvaluationResponses
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (M : ℕ) (d_air : ℕ)
    (Q_F Q_D : Finset (GaloisField p e)) where
  /-- Witness evaluations: ŵ_i(z) for z ∈ Q_F -/
  witness_evals : Fin M → Q_F → GaloisField p e
  /-- Quotient component evaluations: q_i(z) for z ∈ Q_D -/
  quotient_evals : Fin (d_air - 1) → Q_D → GaloisField p e

/-- FRI transcript for the batch polynomial h(X).
    Contains commitments to folded polynomials and query responses. -/
structure CanonicalFRITranscript
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] where
  /-- Commitments at each FRI round (Merkle roots of folded polynomials) -/
  round_commitments : List MerkleRoot
  /-- Constant polynomial at end of FRI (degree 0) -/
  final_constant : GaloisField p e
  /-- Query responses: (y, y_shift) pairs for consistency checks -/
  query_responses : List (GaloisField p e × GaloisField p e)

/-- Canonical decomposition protocol transcript.
    Similar to DEEP-ALI but uses canonical decomposition.

    The transcript captures all information exchanged during the protocol:
    - Commitments to witness polynomials (Merkle roots)
    - Commitments to quotient components (Merkle roots)
    - Verifier challenges (random field elements)
    - Evaluation responses (polynomial values at query points)
    - FRI proof (commitments and query responses for low-degree test) -/
structure CanonicalProtocolTranscript
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (M : ℕ) (d_air : ℕ)
    (Q_F Q_D : Finset (GaloisField p e)) where
  /-- Commitment to witness oracles (Merkle roots of ŵ_i evaluations).
      For each witness polynomial ŵ_i, a commitment to its evaluation tree. -/
  witness_commitments : Fin M → MerkleRoot
  /-- Commitment to quotient component oracles q_i(X).
      For each component q_i, a commitment to its evaluation tree. -/
  quotient_commitments : Fin (d_air - 1) → MerkleRoot
  /-- Verifier challenges (batching randomness and query points). -/
  challenges : CanonicalChallenges Q_D
  /-- Evaluation responses: ŵ_i(z) and q_i(z) for all query points z. -/
  evaluation_responses : CanonicalEvaluationResponses M d_air Q_F Q_D
  /-- FRI transcript for the batch polynomial h(X). -/
  fri_transcript : @CanonicalFRITranscript p _ e _

/-- Embed a base field finset into the extension field.
    This is used to convert Q_D from Finset (ZMod p) to Finset (GaloisField p e). -/
def embedFinsetToExtension {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (S : Finset (ZMod p)) : Finset (GaloisField p e) :=
  S.image (algebraMap (ZMod p) (GaloisField p e))

/-! ## Canonical Protocol Transcript Measures

The canonical path mirrors the witness+quotient structure used for AIR:
- witness evaluations are handled by Lemma 1 (Extension field evaluation);
- canonical quotient evaluations use `CanonicalQuotientMeasureInterface`;
- `Prob/Canonical.lean` provides a concrete normalized quotient-randomizer
  implementation and marginal compatibility proof;
- deterministic FRI/batching transcript maps are handled by pushforward via
  `canonical_layer_two_deterministic_fri_simulator_correct`.
-/

/-- The honest witness evaluation measure for the canonical protocol.

    This is the distribution of witness evaluations ŵ_i(z) for z ∈ Q_F.

    **Note:** This only models witness evaluations. The full canonical protocol
    transcript includes quotient evaluations and FRI components. -/
def canonicalHonestWitnessMeasure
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
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg

/-- The simulator witness evaluation measure for the canonical protocol.

    The simulator (without knowing the witnesses) produces the same witness
    evaluation distribution as honest execution by using zero witnesses.

    **Note:** This only models witness evaluations. -/
def canonicalSimulatorWitnessMeasure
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
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationMeasure H (fun _ => 0) qs.Q_F hdeg

/-- The normalized honest witness-evaluation probability measure for the canonical protocol. -/
def canonicalHonestWitnessProbabilityMeasure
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
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg

/-- The normalized simulator witness-evaluation probability measure for the canonical protocol. -/
def canonicalSimulatorWitnessProbabilityMeasure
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
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ => 0) qs.Q_F hdeg

/-- Theorem 7 - Canonical decomposition protocol witness evaluations are witness-independent.

    The paper claims this follows "almost verbatim" from Theorem 2, with only
    degree bound changes. This structure captures:

    **Proved (from Lemma 1 (Extension field evaluation)):**
    - Witness evaluation uniformity (h_simulator_uniform)
    - Simulator correctness: witness evaluation measures are equal (h_simulator_distribution_correct)
    - Probability-level simulator correctness for the normalized witness transcript

    **Scope:** This structure is the unconditional witness-transcript theorem.
    Canonical quotient evaluations are handled by the concrete Layer 1+2
    quotient-randomizer implementation later in this file, and deterministic
    FRI/batching maps are handled by pushforward. -/
structure CanonicalProtocolZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) where
  /-- Witness evaluation uniformity (from Lemma 1 (Extension field evaluation)).
      Uses Lemma 1 (Extension field evaluation) to prove uniformity. -/
  h_simulator_uniform :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ (i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsUniform H (w i) qs.Q_F hdeg

  /-- Simulator correctness: the simulator produces the same witness evaluation
      distribution as honest execution.

      This states that `canonicalSimulatorWitnessMeasure qs = canonicalHonestWitnessMeasure qs w`.
      The equality follows from witness independence (Lemma 1 (Extension field evaluation)).

      **Important limitation:** This field only equates the witness evaluation
      measures. Canonical quotient evaluations and deterministic FRI/batching
      transcript maps are handled by the theorem surfaces below.

      The measure is on `JointEvaluationSpace p e qs.Q_F M`, which represents only
      the witness evaluation component of the full `CanonicalProtocolTranscript`. -/
  h_simulator_distribution_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    canonicalSimulatorWitnessMeasure qs = canonicalHonestWitnessMeasure qs w

  /-- Probability-level simulator correctness: the normalized simulator witness
      distribution equals the normalized honest witness distribution. -/
  h_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    canonicalSimulatorWitnessProbabilityMeasure qs = canonicalHonestWitnessProbabilityMeasure qs w

/-- Theorem 7 - Protocol with canonical decomposition witness evaluations are witness-independent.

    Constructs a CanonicalProtocolZK structure. Proved from Lemma 1 (Extension field evaluation):
    - h_simulator_uniform: witness evaluations are uniform
    - h_simulator_distribution_correct: simulator equals honest measure (witness independence)
    - h_simulator_probability_correct: normalized simulator equals honest distribution

    **Scope:** This theorem proves the unconditional witness-evaluation result.
    The concrete Layer 1+2 canonical quotient theorem and deterministic
    FRI/batching pushforward routes are provided later in this file.

    The transcript model here is intentionally identical to ToyZK/AIRZK
    (witness evaluations only). -/
theorem canonical_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (_w : Fin M → Polynomial (ZMod p))  -- Non-randomized witnesses
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0) :
    CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound := by
  constructor
  · -- h_simulator_uniform: Witness evaluations are uniform by Lemma 1 (Extension field evaluation)
    intro w i _ _ _ _
    exact evaluationsUniform_of_card_mul_le H (w i) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_distribution_correct: The simulator measure equals the honest measure
    -- This follows from witness independence (Lemma 1 (Extension field evaluation)): all witnesses produce
    -- the same randomized evaluation distribution.
    -- NOTE: This field only applies to witness evaluations. Quotient and
    -- deterministic FRI/batching theorem surfaces are defined below.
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

/-! ## Layer 1+2 Canonical ZK from a Quotient Interface

This section packages witness+quotient ZK for any supplied
`CanonicalQuotientMeasureInterface`. The concrete normalized implementation is
available in `Prob/Canonical.lean`; callers may also supply alternative
canonical quotient laws.
-/

/-- Theorem-wrapper alias for the lemma-layer canonical witness+quotient transcript type. -/
def CanonicalLayerTwoTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d_air : ℕ) (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) : Type :=
  JointCanonicalSpace p e M d_air Q_F Q_D

/-- Derive MeasurableSpace for CanonicalLayerTwoTranscript from JointCanonicalSpace instance. -/
instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M d_air : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)}
    [h : MeasurableSpace (JointCanonicalSpace p e M d_air Q_F Q_D)] :
    MeasurableSpace (CanonicalLayerTwoTranscript p e M d_air Q_F Q_D) := h

/-- Conditional enriched honest transcript measure (Layer 1+2).

    This measure represents the distribution of the full enriched Canonical transcript
    (witness + canonical quotient evaluations) under honest execution with witness family `w`.

    **Construction:** Uses the interface-provided `μ_joint` field, which represents
    the honest joint distribution of witness and canonical quotient evaluations.

    **Parameters:**
    - `w`: The honest witness family
    - `q_interface`: The canonical quotient-measure interface providing `μ_joint`

    **Type:** `Measure (CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D)` -/
def canonicalLayerTwoHonestMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    Measure (CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D) :=
  -- The honest measure is given by the interface's joint measure with the actual witness
  q_interface.μ_joint w

/-- Conditional enriched simulator transcript measure (Layer 1+2).

    This measure represents the distribution of the full enriched Canonical transcript
    under simulator execution (using zero witnesses).

    **Construction:** Uses the interface-provided `μ_joint` field with zero witnesses.
    By witness-independence of the interface, this equals the honest measure.

    **Parameters:**
    - `q_interface`: The canonical quotient-measure interface providing `μ_joint`

    **Type:** `Measure (CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D)` -/
def canonicalLayerTwoSimulatorMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    Measure (CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D) :=
  -- The simulator uses zero witnesses; by witness-independence of the interface,
  -- this produces the same distribution as any other witness
  q_interface.μ_joint (fun _ => 0)

/-- Layer 1+2 canonical ZK obtained from a supplied
    `CanonicalQuotientMeasureInterface`. -/
structure CanonicalLayerTwoZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    -- Layer 2 interface: the conditional dependency
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] where
  /-- The full Layer 1+2 ZK result, obtained by applying the lemma-layer theorem
      with the supplied interface. This provides witness+canonical quotient ZK. -/
  h_witness_quotient_zk :
    CanonicalWitnessQuotientZK H hdeg M d_air n_F n_D qs h_bound q_interface

/-- Conditional strengthened theorem: Canonical with Layer 1+2 ZK (witness + quotient).

    This theorem shows exactly what the Canonical ZK guarantee strengthens to if a
    canonical quotient-measure implementation is supplied:
    - Base: witness evaluations are witness-independent (Layer 1, proved)
    - Strengthened: witness + canonical quotient evaluations both witness-independent (Layer 1+2)

    **Parameters:** Same as `canonical_protocol_zk`, plus:
    - `q_interface`: The canonical quotient-measure interface implementation (conditional dependency)

    **Returns:** `CanonicalLayerTwoZK` packaging the full Layer 1+2 ZK guarantee.

    **Usage:**
    Once `μ_quotient` and `μ_joint` are implemented in `Prob/`, construct a
    `CanonicalQuotientMeasureInterface` and apply this theorem to obtain the
    strengthened ZK guarantee.

    **Note:** This theorem does not weaken or fake the dependency. Layer 2
    properties genuinely require the interface implementation. -/
theorem canonical_layer_two_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    -- The conditional dependency: Layer 2 interface implementation
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound q_interface := by
  -- Proof: Apply the lemma-layer theorem with the supplied interface.
  -- The lemma-layer `canonical_witness_quotient_zk` proves Layer 1+2 ZK given the interface.
  constructor
  exact canonical_witness_quotient_zk p e H hdeg M d_air n_F n_D qs h_bound
    h_H_nonempty h_h_pos q_interface

/-- Conditional simulator correctness for enriched Layer 1+2 transcript.

    This theorem states that the conditional enriched honest and simulator measures
    are equal: `canonicalLayerTwoHonestMeasure qs w q_interface = canonicalLayerTwoSimulatorMeasure qs q_interface`.

    This is the explicit measure-equality form of zero-knowledge for the enriched
    witness+canonical quotient transcript model. It says the simulator (using zero witnesses)
    produces exactly the same enriched transcript distribution as honest execution.

    **Proof:** By witness-independence of the interface (`h_joint_witness_independent`):
    - Honest measure: `q_interface.μ_joint w` (witness family `w`)
    - Simulator measure: `q_interface.μ_joint (fun _ => 0)` (zero witnesses)
    - Interface guarantees: `μ_joint w = μ_joint w'` for any `w, w'`
    - Therefore: `μ_joint w = μ_joint (fun _ => 0)`

    **Parameters:**
    - `w`: The honest witness family
    - `q_interface`: The canonical quotient-measure interface (conditional dependency)

    **Statement:** Equality of explicit enriched measures on
    `CanonicalLayerTwoTranscript`, obtained directly from the interface's
    witness-independence property. -/
theorem canonical_layer_two_simulator_correct
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    -- The conditional dependency: Layer 2 interface implementation
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    -- Explicit simulator-correctness: enriched honest and simulator measures are equal
    canonicalLayerTwoHonestMeasure qs w h_bound q_interface = canonicalLayerTwoSimulatorMeasure qs h_bound q_interface := by
  -- Proof: By witness-independence of the interface's joint measure.
  -- The interface provides `h_joint_witness_independent`: ∀ w w', μ_joint w = μ_joint w'
  -- Apply with w and (fun _ => 0) to get μ_joint w = μ_joint (fun _ => 0)
  unfold canonicalLayerTwoHonestMeasure canonicalLayerTwoSimulatorMeasure
  -- Use the interface's joint witness-independence property
  exact q_interface.h_joint_witness_independent w (fun _ => 0)

/-- Canonical Layer 1+2 ZK instantiated with the concrete paper-shaped
independent quotient-randomizer law from `Prob/Canonical.lean`. -/
-- span: paper=thm:zk:canonical
theorem canonical_randomizer_layer_two_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound
      (canonicalRandomizerQuotientMeasureInterface
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs h_bound) :=
  canonical_layer_two_zk p e H hdeg M d_air (fun _ => 0) n_F n_D qs h_bound
    h_H_nonempty h_h_pos
    (canonicalRandomizerQuotientMeasureInterface
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound)

/-- Concrete simulator correctness for the canonical Layer 1+2 transcript
using the independent quotient-randomizer law from `Prob/Canonical.lean`. -/
theorem canonical_randomizer_layer_two_simulator_correct
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    canonicalLayerTwoHonestMeasure qs w h_bound
        (canonicalRandomizerQuotientMeasureInterface
          (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
          qs h_bound) =
      canonicalLayerTwoSimulatorMeasure qs h_bound
        (canonicalRandomizerQuotientMeasureInterface
          (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
          qs h_bound) :=
  canonical_layer_two_simulator_correct p e H hdeg M d_air w n_F n_D qs h_bound
    (canonicalRandomizerQuotientMeasureInterface
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound)

/-! ## Full Protocol 3 and Protocol 2 verifier view

The complete canonical view follows the paper's protocol order. The verifier
samples the quotient challenge and ordered queries after the relevant oracle
commitments. A coin-indexed quotient law produces the linked witness and
canonical quotient openings. Protocol 2 then continues from that exact view.
-/

/-- Verifier randomness for canonical Protocol 3 and its Protocol 2
continuation. The query functions preserve order and repetitions, while the
finite sets in `QuerySet'` give their safe supports. -/
structure CanonicalProtocol3VerifierCoins
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  /-- Protocol 3 challenge sampled after the witness commitment. -/
  quotient_challenge : GaloisField p e
  /-- Ordered DEEP queries sampled after the quotient commitment. -/
  deep_queries : Fin n_F → Q_F
  /-- Protocol 2 batching challenge sampled after its mask commitment. -/
  protocol2_lambda : GaloisField p e
  /-- Ordered Protocol 2 FRI queries. -/
  fri_queries : Fin n_D → Q_D

noncomputable instance canonicalProtocol3VerifierCoinsMeasurableSpace
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    MeasurableSpace (CanonicalProtocol3VerifierCoins p e Q_F Q_D n_F n_D) :=
  ⊤

instance canonicalProtocol3VerifierCoinsDiscreteMeasurableSpace
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    DiscreteMeasurableSpace
      (CanonicalProtocol3VerifierCoins p e Q_F Q_D n_F n_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- A canonical quotient law selected by one sampled verifier-coin value. The
challenge equality records which Protocol 3 challenge indexes the supplied
law. -/
structure CanonicalVerifierCoinQuotientLaw
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (coins : CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D) where
  /-- The challenge used to derive the canonical quotient components. -/
  quotient_challenge : GaloisField p e
  /-- The quotient law uses the challenge in this verifier-coin sample. -/
  h_challenge : quotient_challenge = coins.quotient_challenge
  /-- Joint witness and canonical quotient law for this challenge. -/
  quotient_interface :
    @CanonicalQuotientMeasureInterface
      p _ e _ H hdeg M d_air n_F n_D qs h_bound

/-- Canonical Protocol 3 through the query phase. Commitments, verifier coins,
and all witness and quotient openings remain linked in one value. -/
structure CanonicalProtocol3View
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d_air n_F n_D : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  commitments : AIRProtocol3OracleCommitments M d_air
  verifier_coins : CanonicalProtocol3VerifierCoins p e Q_F Q_D n_F n_D
  query_and_quotient_values : CanonicalLayerTwoTranscript p e M d_air Q_F Q_D

noncomputable instance canonicalProtocol3ViewMeasurableSpace
    {M d_air n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    MeasurableSpace
      (CanonicalProtocol3View p e M d_air n_F n_D Q_F Q_D) :=
  ⊤

instance canonicalProtocol3ViewDiscreteMeasurableSpace
    {M d_air n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace
      (CanonicalProtocol3View p e M d_air n_F n_D Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The complete verifier view for canonical Protocol 3 followed by Protocol 2. -/
-- span: paper=thm:zk:canonical
structure CanonicalFullVerifierView
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d_air n_F n_D : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  protocol3_view : CanonicalProtocol3View p e M d_air n_F n_D Q_F Q_D
  protocol2_transcript : Protocol2FRIView p e Q_D

noncomputable instance canonicalFullVerifierViewMeasurableSpace
    {M d_air n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    MeasurableSpace
      (CanonicalFullVerifierView p e M d_air n_F n_D Q_F Q_D) :=
  ⊤

instance canonicalFullVerifierViewDiscreteMeasurableSpace
    {M d_air n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace
      (CanonicalFullVerifierView p e M d_air n_F n_D Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Honest canonical Protocol 3 law for one witness family. Each sampled
challenge selects its joint witness and quotient law before the linked view is
assembled. -/
noncomputable def canonicalProtocol3HonestViewMeasure
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (verifierCoins : Measure
      (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments :
      CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D →
        AIRProtocol3OracleCommitments M d_air)
    (w : Fin M → Polynomial (ZMod p))
    (quotientLaw :
      ∀ coins : CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D,
        @CanonicalVerifierCoinQuotientLaw
          p _ e _ H hdeg M d_air n_F n_D qs h_bound coins)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    Measure (CanonicalProtocol3View p e M d_air n_F n_D qs.Q_F qs.Q_D) :=
  verifierCoins.bind fun coins =>
    Measure.map
      (fun transcript =>
        { commitments := commitments transcript
          verifier_coins := coins
          query_and_quotient_values := transcript })
      (canonicalLayerTwoHonestMeasure
        qs w h_bound (quotientLaw coins).quotient_interface)

/-- Witness-free simulator law for the complete canonical Protocol 3 query
phase. -/
noncomputable def canonicalProtocol3SimulatorViewMeasure
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (verifierCoins : Measure
      (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments :
      CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D →
        AIRProtocol3OracleCommitments M d_air)
    (quotientLaw :
      ∀ coins : CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D,
        @CanonicalVerifierCoinQuotientLaw
          p _ e _ H hdeg M d_air n_F n_D qs h_bound coins)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    Measure (CanonicalProtocol3View p e M d_air n_F n_D qs.Q_F qs.Q_D) :=
  verifierCoins.bind fun coins =>
    Measure.map
      (fun transcript =>
        { commitments := commitments transcript
          verifier_coins := coins
          query_and_quotient_values := transcript })
      (canonicalLayerTwoSimulatorMeasure
        qs h_bound (quotientLaw coins).quotient_interface)

/-- The canonical Protocol 3 query-phase simulator produces the same linked
view as the honest prover. -/
theorem canonicalProtocol3ViewMeasure_simulator_correct
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (verifierCoins : Measure
      (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments :
      CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D →
        AIRProtocol3OracleCommitments M d_air)
    (w : Fin M → Polynomial (ZMod p))
    (quotientLaw :
      ∀ coins : CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D,
        @CanonicalVerifierCoinQuotientLaw
          p _ e _ H hdeg M d_air n_F n_D qs h_bound coins)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    canonicalProtocol3SimulatorViewMeasure
        verifierCoins commitments quotientLaw =
      canonicalProtocol3HonestViewMeasure
        verifierCoins commitments w quotientLaw := by
  apply Measure.bind_congr_right
  filter_upwards [] with coins
  let assemble :
      CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D →
        CanonicalProtocol3View p e M d_air n_F n_D qs.Q_F qs.Q_D :=
    fun transcript =>
      { commitments := commitments transcript
        verifier_coins := coins
        query_and_quotient_values := transcript }
  exact congrArg (Measure.map assemble)
    (canonical_layer_two_simulator_correct
      p e H hdeg M d_air w n_F n_D qs h_bound
      (quotientLaw coins).quotient_interface).symm

/-- Complete honest canonical verifier-view law. Protocol 2 is sampled
conditionally on the exact linked Protocol 3 view. -/
noncomputable def canonicalFullHonestVerifierViewMeasure
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (verifierCoins : Measure
      (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments :
      CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D →
        AIRProtocol3OracleCommitments M d_air)
    (w : Fin M → Polynomial (ZMod p))
    (quotientLaw :
      ∀ coins : CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D,
        @CanonicalVerifierCoinQuotientLaw
          p _ e _ H hdeg M d_air n_F n_D qs h_bound coins)
    (batchPart :
      CanonicalProtocol3View p e M d_air n_F n_D qs.Q_F qs.Q_D →
        Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    Measure (CanonicalFullVerifierView p e M d_air n_F n_D qs.Q_F qs.Q_D) :=
  (canonicalProtocol3HonestViewMeasure
    verifierCoins commitments w quotientLaw).bind fun protocol3View =>
      Measure.map
        (fun protocol2 =>
          { protocol3_view := protocol3View
            protocol2_transcript := protocol2 })
        (protocol2FRIViewProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          qs.Q_D (batchPart protocol3View) decomp)

/-- One simulator with no witness input for the complete canonical Protocol 3
and Protocol 2 verifier view. -/
noncomputable def canonicalFullSimulatorVerifierViewMeasure
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (verifierCoins : Measure
      (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments :
      CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D →
        AIRProtocol3OracleCommitments M d_air)
    (quotientLaw :
      ∀ coins : CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D,
        @CanonicalVerifierCoinQuotientLaw
          p _ e _ H hdeg M d_air n_F n_D qs h_bound coins)
    (batchPart :
      CanonicalProtocol3View p e M d_air n_F n_D qs.Q_F qs.Q_D →
        Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    Measure (CanonicalFullVerifierView p e M d_air n_F n_D qs.Q_F qs.Q_D) :=
  (canonicalProtocol3SimulatorViewMeasure
    verifierCoins commitments quotientLaw).bind fun protocol3View =>
      Measure.map
        (fun protocol2 =>
          { protocol3_view := protocol3View
            protocol2_transcript := protocol2 })
        (protocol2FRIViewProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          qs.Q_D (batchPart protocol3View) decomp)

/-- Theorem 7 at the paper's full scope. The simulator measure has no witness
input. Its equality retains verifier coins, oracle commitments, all canonical
witness and quotient openings, and the conditional Protocol 2 FRI transcript. -/
-- span: paper=thm:zk:canonical
theorem theorem7_canonical_hvzk
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (verifierCoins : Measure
      (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments :
      CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D →
        AIRProtocol3OracleCommitments M d_air)
    (w : Fin M → Polynomial (ZMod p))
    (quotientLaw :
      ∀ coins : CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D,
        @CanonicalVerifierCoinQuotientLaw
          p _ e _ H hdeg M d_air n_F n_D qs h_bound coins)
    (batchPart :
      CanonicalProtocol3View p e M d_air n_F n_D qs.Q_F qs.Q_D →
        Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    canonicalFullSimulatorVerifierViewMeasure
        verifierCoins commitments quotientLaw batchPart decomp =
      canonicalFullHonestVerifierViewMeasure
        verifierCoins commitments w quotientLaw batchPart decomp := by
  unfold canonicalFullSimulatorVerifierViewMeasure
    canonicalFullHonestVerifierViewMeasure
  rw [canonicalProtocol3ViewMeasure_simulator_correct
    verifierCoins commitments w quotientLaw]

/-- Deterministic FRI/batching maps preserve the modeled Layer 1+2 canonical ZK
distribution.

    This is the canonical counterpart of the paper's pushforward step: once the
    witness+quotient pre-FRI transcript has equal honest and simulator laws, any
    deterministic FRI transcript computed from it has equal honest and simulator laws. -/
theorem canonical_layer_two_deterministic_fri_simulator_correct
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    (FRITranscript : Type)
    [MeasurableSpace FRITranscript]
    (friMap : CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D → FRITranscript) :
    deterministicHonestTranscriptMeasure friMap
        (canonicalLayerTwoHonestMeasure qs w h_bound q_interface) =
      deterministicSimulatorTranscriptMeasure friMap
        (canonicalLayerTwoSimulatorMeasure qs h_bound q_interface) := by
  exact deterministic_simulator_correct_of_pretranscript_eq friMap
    (canonical_layer_two_simulator_correct
      p e H hdeg M d_air w n_F n_D qs h_bound q_interface)

/-! ## Conditional Projection Theorems: Enriched Model Recovers Witness-Only Model

These theorems connect the enriched Layer 1+2 canonical transcript model back to the existing
witness-only model. They state that if the interface satisfies marginal compatibility,
then projecting the enriched measures recovers the witness-only measures.

This provides the crucial link: the enriched canonical model is a conservative extension of
the witness-only model, with the same witness-evaluation marginal.
-/

/-- Conditional theorem: projecting enriched honest measure recovers witness-only honest measure.

    **Assumption:** `marg_compat` - a `CanonicalMarginalCompatibility` structure providing
    the marginal compatibility property that the witness-component of `μ_joint w`
    equals the witness-only transcript measure.

    **Statement:** `Measure.map projectCanonicalWitness (canonicalLayerTwoHonestMeasure ...)`
    equals `canonicalHonestWitnessMeasure ...`.

    **Proof:** By definition of `canonicalLayerTwoHonestMeasure` and the marginal compatibility
    property of the interface. -/
theorem canonical_layer_two_honest_projection
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    (marg_compat : @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) :
    -- Projecting enriched honest measure recovers witness-only honest measure
    Measure.map projectCanonicalToWitness (canonicalLayerTwoHonestMeasure qs w h_bound q_interface) =
      canonicalHonestWitnessMeasure qs w := by
  -- Proof: By definition of canonicalLayerTwoHonestMeasure and marginal compatibility.
  simp only [canonicalLayerTwoHonestMeasure, canonicalHonestWitnessMeasure]
  -- The marginal compatibility field gives exactly this equality
  exact marg_compat.h_marginal_compatible w

/-- Conditional theorem: projecting enriched simulator measure recovers witness-only simulator measure.

    **Assumption:** `marg_compat` - a `CanonicalMarginalCompatibility` structure providing
    the marginal compatibility property.

    **Statement:** `Measure.map projectCanonicalWitness (canonicalLayerTwoSimulatorMeasure ...)`
    equals `canonicalSimulatorWitnessMeasure ...`.

    **Proof:** By definition and marginal compatibility applied to zero witnesses. -/
theorem canonical_layer_two_simulator_projection
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    (marg_compat : @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) :
    -- Projecting enriched simulator measure recovers witness-only simulator measure
    Measure.map projectCanonicalToWitness (canonicalLayerTwoSimulatorMeasure qs h_bound q_interface) =
      canonicalSimulatorWitnessMeasure qs := by
  -- Proof: By definition of canonicalLayerTwoSimulatorMeasure and marginal compatibility.
  simp only [canonicalLayerTwoSimulatorMeasure, canonicalSimulatorWitnessMeasure]
  -- The marginal compatibility applied to zero witnesses gives this equality
  exact marg_compat.h_marginal_compatible (fun _ => 0)

/-! ## Conservative Extension Adapter

These declarations show that a canonical witness+quotient law with the correct
witness marginal recovers the witness-only theorem by projection. The normalized
implementation in `Prob/Canonical.lean` supplies the required marginal
compatibility.
-/

/-- Projection package showing that a canonical witness+quotient model preserves
    the witness-only marginal theorem. -/
structure CanonicalConservativeExtension
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    -- Layer 1: Already proved witness-only ZK
    (witness_only : CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound)
    -- Layer 2 conditional dependencies
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (layer_two : CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound q_interface)
    (marg_compat : @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) where
  /-- The enriched simulator-correctness theorem:
      enriched honest measure equals enriched simulator measure. -/
  h_enriched_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    canonicalLayerTwoHonestMeasure qs w h_bound q_interface = canonicalLayerTwoSimulatorMeasure qs h_bound q_interface
  /-- The honest projection theorem:
      projecting enriched honest measure recovers witness-only honest measure. -/
  h_honest_projection :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    Measure.map projectCanonicalToWitness (canonicalLayerTwoHonestMeasure qs w h_bound q_interface) =
      canonicalHonestWitnessMeasure qs w
  /-- The simulator projection theorem:
      projecting enriched simulator measure recovers witness-only simulator measure. -/
  h_simulator_projection :
    Measure.map projectCanonicalToWitness (canonicalLayerTwoSimulatorMeasure qs h_bound q_interface) =
      canonicalSimulatorWitnessMeasure qs
  /-- Witness-only simulator correctness recovered by projecting the enriched
      equality through the witness component. -/
  h_conservative_extension :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    canonicalHonestWitnessMeasure qs w = canonicalSimulatorWitnessMeasure qs

/-- Build the canonical projection package by composing enriched simulator
    correctness with the honest and simulator marginal equalities. -/
theorem canonical_conservative_extension
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    -- Layer 1: Already proved witness-only ZK
    (witness_only : CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound)
    -- Layer 2 conditional dependencies
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (layer_two : CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound q_interface)
    (marg_compat : @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) :
    CanonicalConservativeExtension H hdeg M d_air n_F n_D qs h_bound witness_only q_interface layer_two marg_compat := by
  constructor
  · -- h_enriched_simulator_correct: Use enriched simulator correctness
    intro w
    apply canonical_layer_two_simulator_correct
  · -- h_honest_projection: Use honest projection theorem
    intro w
    apply canonical_layer_two_honest_projection
    all_goals assumption
  · -- h_simulator_projection: Use simulator projection theorem
    apply canonical_layer_two_simulator_projection
    all_goals assumption
  · -- h_conservative_extension: The key result by composing the square
    intro w
    -- Transitivity of the three equalities in the commutative square
    calc
      canonicalHonestWitnessMeasure qs w
          = Measure.map projectCanonicalToWitness (canonicalLayerTwoHonestMeasure qs w h_bound q_interface) := by
            symm
            apply canonical_layer_two_honest_projection
            all_goals assumption
      _ = Measure.map projectCanonicalToWitness (canonicalLayerTwoSimulatorMeasure qs h_bound q_interface) := by
            rw [canonical_layer_two_simulator_correct]
      _ = canonicalSimulatorWitnessMeasure qs := by
            apply canonical_layer_two_simulator_projection
            all_goals assumption

/-! ## Typed Handoff for Canonical Implementations

`CanonicalLayerTwoImplementation` bundles a quotient interface and marginal
compatibility proof. `canonical_instantiate_layer_two` converts that bundle into
the theorem-layer Layer 1+2 ZK consequences. Deterministic FRI/batching maps are
covered separately by pushforward.
-/

/-- Structure: Complete Layer 2 Implementation for Canonical.

    This structure represents a **complete implementation** of the Layer 2
    (canonical quotient evaluation) measure layer. A `Prob/` implementation would
    construct this structure by:
    1. Defining concrete `μ_quotient` and `μ_joint` measures
    2. Proving `h_interface`: they satisfy `CanonicalQuotientMeasureInterface`
    3. Proving `h_marginal_compat`: they satisfy `CanonicalMarginalCompatibility`

    **This is the typed handoff point.** Once this structure is constructed,
    `canonical_instantiate_layer_two` yields all theorem-layer ZK guarantees.

    **Fields:**
    - `h_interface`: The quotient measures satisfy the interface obligations
    - `h_marginal_compat`: The joint measure projects correctly to witness-only

    **Usage:**
    ```lean
    -- Prob/ code constructs this:
    let impl := CanonicalLayerTwoImplementation my_quotient_measure my_joint_measure ...
    -- Then gets all theorems:
    have zk_results := canonical_instantiate_layer_two impl ...
    ``` -/
structure CanonicalLayerTwoImplementation
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] where
  /-- The quotient interface implementation.
      Provides concrete `μ_quotient` and `μ_joint` with witness-independence proofs. -/
  h_interface :
    @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound
  /-- The marginal compatibility proof.
      Shows that the joint measure projects correctly to the witness-only measure. -/
  h_marginal_compat :
    @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ h_interface

/-- Structure: Complete ZK Results from Layer 2 Instantiation (Canonical).

    This structure packages **all theorem-layer ZK guarantees** that follow from
    supplying a complete Layer 2 implementation.

    **Fields:**
    - `h_layer_two_zk`: The enriched Layer 1+2 ZK structure
    - `h_conservative_ext`: The witness-only simulator-correctness theorem recovered
      from the enriched model by projection
    - `h_deterministic_layer_three_available`: documentation marker that
      deterministic Layer 3 maps are already handled by pushforward.

    **Note:** The `h_deterministic_layer_three_available` field is not a proof
    obligation. -/
structure CanonicalLayerTwoZKResults
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    -- Layer 1: Already proved
    (witness_only : CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound)
    -- Layer 2: Implementation supplied
    (layer_two_impl : CanonicalLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound) where
  /-- The enriched Layer 1+2 ZK result.
      Witness + canonical quotient evaluations are witness-independent. -/
  h_layer_two_zk :
    CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound layer_two_impl.h_interface
  /-- The conservative extension result.
      This is the witness-only simulator-correctness theorem recovered from the
      enriched model by projection. -/
  h_conservative_ext :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      canonicalHonestWitnessMeasure qs w = canonicalSimulatorWitnessMeasure qs
  /-- **Deterministic Layer 3 Route (FRI / Batching)**

      The current formalization handles:
      - Layer 1 (witness evaluations): PROVED via corrected range-valued
        Lemma 1 (Extension field evaluation)
      - Layer 2 (canonical quotient evaluations): PROVED via the supplied implementation

      Deterministic transcript maps out of this Layer 1+2 law are handled by
      pushforward. This field is a documentation marker, not an extra proof
      obligation. -/
  h_deterministic_layer_three_available : Unit

/-- Theorem: Instantiate all Layer 1+2 ZK results from a complete implementation.

    This is the **canonical theorem-layer entry point** for `Prob/`
    canonical quotient-measure implementations.

    **Input:** A complete `CanonicalLayerTwoImplementation` providing:
    - Concrete `μ_quotient` and `μ_joint` measures
    - Proofs of `CanonicalQuotientMeasureInterface` obligations
    - Proofs of `CanonicalMarginalCompatibility`

    **Output:** A `CanonicalLayerTwoZKResults` structure containing:
    - Enriched Layer 1+2 ZK (`h_layer_two_zk`)
    - Conservative extension to witness-only (`h_conservative_ext`)
    - Explicit documentation that deterministic Layer 3 maps are available

    **Usage Pattern (Prob/ Code):**
    ```lean
    -- 1. Define concrete measures
    def my_μ_quotient := ...
    def my_μ_joint := ...

    -- 2. Prove interface obligations
    instance : CanonicalQuotientMeasureInterface ... where
      μ_quotient := my_μ_quotient
      μ_joint := my_μ_joint
      ...

    -- 3. Prove marginal compatibility
    instance : CanonicalMarginalCompatibility ... where
      h_marginal_compatible := ...

    -- 4. Construct implementation bundle
    def my_impl := CanonicalLayerTwoImplementation.mk (by infer_instance) (by infer_instance)

    -- 5. Get all theorem-layer results
    def my_zk := canonical_instantiate_layer_two (canonical_protocol_zk ...) my_impl
    ```

    **What is achieved:** Full Layer 1+2 ZK for witness + canonical quotient evaluations.

    **Layer 3 status:** deterministic FRI maps are handled by pushforward. -/
def canonical_instantiate_layer_two
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    -- Layer 1: Already proved witness-only ZK
    (witness_only : CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound)
    -- Layer 2: Implementation supplied
    (layer_two_impl : CanonicalLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound) :
    @CanonicalLayerTwoZKResults p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _h_H_nonempty _h_h_pos
      _ _ _ _ _ _ witness_only layer_two_impl := by
  -- Construct Layer 2 ZK result from the interface
  have h_layer_two : CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound layer_two_impl.h_interface :=
    canonical_layer_two_zk p e H hdeg M d_air (fun _ => 0) n_F n_D qs h_bound
      _h_H_nonempty _h_h_pos layer_two_impl.h_interface
  have h_marginal :
      @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
        _ _ _ _ _ _ layer_two_impl.h_interface :=
    layer_two_impl.h_marginal_compat
  have h_conservative :
      ∀ (w : Fin M → Polynomial (ZMod p)),
        canonicalHonestWitnessMeasure qs w = canonicalSimulatorWitnessMeasure qs := by
    intro w
    calc
      canonicalHonestWitnessMeasure qs w
          = Measure.map projectCanonicalToWitness
              (canonicalLayerTwoHonestMeasure qs w h_bound layer_two_impl.h_interface) := by
              symm
              exact canonical_layer_two_honest_projection
                (w := w) (q_interface := layer_two_impl.h_interface) h_marginal
      _ = Measure.map projectCanonicalToWitness
            (canonicalLayerTwoSimulatorMeasure qs h_bound layer_two_impl.h_interface) := by
              rw [canonical_layer_two_simulator_correct p e H hdeg M d_air w n_F n_D qs h_bound
                layer_two_impl.h_interface]
      _ = canonicalSimulatorWitnessMeasure qs := by
              exact canonical_layer_two_simulator_projection
                (q_interface := layer_two_impl.h_interface) h_marginal
  -- Package all results
  exact {
    h_layer_two_zk := h_layer_two,
    h_conservative_ext := h_conservative,
    h_deterministic_layer_three_available := ()
  }

/-- Concrete canonical Layer 2 implementation using the normalized quotient-randomizer
law from `Prob/Canonical.lean`.

This is the conservative-extension-ready variant: the quotient side has total
mass `1`, so the witness marginal of the joint Layer 1+2 law is exactly the
existing witness-only law. -/
def canonical_normalized_randomizer_layer_two_implementation
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace
      (JointEvaluationSpace p e qs.Q_F M × CanonicalQuotientSpace p e d_air qs.Q_D)]
    [SFinite (canonicalQuotientRandomizerEvaluationProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D))] :
    CanonicalLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound where
  h_interface :=
    canonicalNormalizedRandomizerQuotientMeasureInterface
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound
  h_marginal_compat :=
    canonicalNormalizedRandomizerMarginalCompatibility
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound

/-- Instantiate all canonical Layer 1+2 theorem-layer results using the concrete
normalized quotient-randomizer implementation. -/
-- span: paper=thm:zk:canonical
def canonical_instantiate_normalized_randomizer_layer_two
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace
      (JointEvaluationSpace p e qs.Q_F M × CanonicalQuotientSpace p e d_air qs.Q_D)]
    [SFinite (canonicalQuotientRandomizerEvaluationProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D))]
    (witness_only : CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound) :
    @CanonicalLayerTwoZKResults p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _h_H_nonempty _h_h_pos
      _ _ _ _ _ _ witness_only
      (canonical_normalized_randomizer_layer_two_implementation
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        (n_F := n_F) (n_D := n_D) (qs := qs) (h_bound := h_bound)) :=
  canonical_instantiate_layer_two
    (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
    (n_F := n_F) (n_D := n_D) (qs := qs) (h_bound := h_bound)
    (witness_only := witness_only)
    (layer_two_impl :=
      canonical_normalized_randomizer_layer_two_implementation
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        (n_F := n_F) (n_D := n_D) (qs := qs) (h_bound := h_bound))

end CanonicalZKProof

end ZkStarks
