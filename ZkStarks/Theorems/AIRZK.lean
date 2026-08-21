import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Uniform
import ZkStarks.Prob.AIRPaper
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.Decoupling
import ZkStarks.Lemmas.AIR
import ZkStarks.Theorems.ToyZK

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge)

**PAPER REFERENCE:** Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge)
from "A note on adding zero-knowledge to STARK"

**Paper Claim:**
The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge.

**FORMALIZATION STATUS:**
- Witness uniformity: proved from Lemma 1 (Extension field evaluation)
- Simulator correctness: proved via witness independence
- Primary paper-shaped Layer 2 AIR quotient transcript: represented over a
  generic splitting field `Ksplit` as a deterministic pushforward from
  randomized witness values on the paper's enlarged `Qbar` environment
- Deterministic Layer 3 / FRI transcript maps preserve the modeled distribution
  equality by pushforward

**Paper-level quantified inputs:**
- The paper-shaped Layer 2 theorem is quantified over the abstract field package
  `AIRPaperFieldSetup`, corresponding to the paper's finite `K` with
  `v_D(X^d)` split and a primitive `d`-th root `ζ`.
- Query-set assumptions are packaged by `AIRPaperQuerySetSetup`, corresponding
  to the paper-safe query domains and cardinality bounds. Executable rejection
  samplers are optional adapters below this paper-facing theorem path.
- Efficiency/complexity and soundness claims are not formalized here.
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

section AIRZKProof

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns
variable {d : ℕ}              -- Reduced degree of AIR

/-- The domain D (where in-domain queries are drawn from).
    D is typically a coset of a multiplicative subgroup. -/
structure Domain (p : ℕ) [Fact p.Prime] where
  /-- The underlying finite set -/
  carrier : Finset (ZMod p)
  /-- D is a coset of a multiplicative subgroup: there exists a subgroup H and element a
      such that D = a·H = {a·h : h ∈ H}. -/
  h_coset : ∃ (H : Finset (ZMod p)) (a : ZMod p),
    (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧ (1 ∈ H) ∧ (∀ x ∈ H, ∃ y ∈ H, x * y = 1) ∧
    (∀ x ∈ carrier, ∃ h ∈ H, x = a * h) ∧
    (∀ h ∈ H, a * h ∈ carrier)
  /-- Vanishing polynomial v_D(X) -/
  vanishing_poly : Polynomial (ZMod p)

/-- The set D̄ = {y ∈ F : y^d ∈ D} (preimage of D under d-th power map) -/
def D_bar (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (D : Domain p) (d : ℕ) : Finset (GaloisField p e) :=
  -- All d-th roots of elements in D
  -- D̄ = {y ∈ F_{p^e} : y^d ∈ D}
  letI : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  let field_elements := (Finset.univ : Finset (GaloisField p e))
  let D_embedded := D.carrier.image (algebraMap (ZMod p) (GaloisField p e))
  field_elements.filter (fun y => y ^ d ∈ D_embedded)

-- Opaque commitment root placeholder for the theorem-level transcript model.
def MerkleRoot : Type := UInt64

/-- Verifier challenges for Protocol 3 (IOP for AIR using DEEP-ALI). -/
structure VerifierChallenges (p e : ℕ) [Fact p.Prime] [Fact (e > 0)] where
  /-- Batching randomness λ ∈ F^× -/
  lambda : GaloisField p e
  /-- Out-of-domain query point z_F ∈ F -/
  z_F : GaloisField p e
  /-- In-domain query points x_i ∈ D -/
  in_domain_queries : List (GaloisField p e)

/-! ## DEEP-ALI Transcript Measures

This file has two API layers for Protocol 3 (IOP for AIR using DEEP-ALI).

The fixed-challenge Layer 2 path is generic in the splitting field:
- `Prob.AIRPaper` samples randomized witness values on `Qbar`;
- `reconstructLayerTwoTranscriptFromQbar` deterministically reconstructs the
  witness-plus-quotient Layer 2 transcript;
- `AIRPaperFieldSetup` and `AIRPaperQuerySetSetup` package the paper's quantified
  field and query-set assumptions;
- `theorem6_protocol3_hvzk` specializes the full view to the paper's protocol
  field, samples every verifier coin inside the view, and applies Protocol 2;
- `theorem6_protocol3_modeled_layer_two_hvzk` retains the narrower Layer 2 API.

The older `AIRQuotientMeasureInterface` wrappers remain as compatibility
adapters for callers that want to supply an alternative quotient-measure law.
Deterministic FRI/batching transcript maps are handled by pushforward from the
Layer 1+2 law via `air_layer_two_deterministic_fri_simulator_correct`.
-/

/-- The honest transcript measure for DEEP-ALI witness evaluations.

    This is the distribution of (ŵ_i(z))_{i ∈ [M], z ∈ Q_F} when each
    ŵ_i = w_i + v_H · r_i with uniform randomizers r_i.

    **Note:** This only models witness evaluations. The full DEEP-ALI transcript
    would include quotient evaluations and FRI proof components. -/
def airHonestTranscriptMeasure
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

/-- The simulator transcript measure for DEEP-ALI witness evaluations.

    The simulator (without knowing the witnesses) produces the same distribution
    as honest execution by using zero witnesses. By witness independence
    (Lemma 1 (Extension field evaluation)),
    this equals the honest transcript measure.

    **Note:** This only models witness evaluations, not the full DEEP-ALI transcript. -/
def airSimulatorTranscriptMeasure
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
  -- The simulator uses zero witnesses; by witness independence
  -- (Lemma 1 (Extension field evaluation)),
  -- this produces the same distribution as any other witness
  jointRandomizedWitnessEvaluationMeasure H (fun _ => 0) qs.Q_F hdeg

/-- The normalized honest transcript probability measure for DEEP-ALI witness evaluations. -/
def airHonestTranscriptProbabilityMeasure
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

/-- The normalized simulator transcript probability measure for DEEP-ALI witness evaluations. -/
def airSimulatorTranscriptProbabilityMeasure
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

/-- Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge).

    This structure captures the ZK property for witness evaluations.

    **Scope:** This structure is the unconditional witness-transcript theorem.
    Layer 1+2 quotient wrappers and deterministic FRI/batching pushforward
    routes are provided later in this file.

    **Proved (from Lemma 1 (Extension field evaluation)):**
    - Witness evaluation uniformity (h_simulator_uniform)
    - Simulator correctness: witness evaluation measures are equal (h_simulator_correct)
    - Probability-level simulator correctness for the normalized witness transcript

    **Outside this structure:** quotient polynomial evaluations and
    FRI/batching transcripts are handled by the conditional Layer 1+2 and
    deterministic Layer 3 theorem surfaces below. -/
structure AIRProtocolZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (D : Domain p)
    (hdeg : ℕ)
    (M : ℕ)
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

      This states that `airSimulatorTranscriptMeasure qs = airHonestTranscriptMeasure qs w`.
      The equality follows from witness independence (Lemma 1 (Extension field evaluation)) on the joint measure:
      all witnesses produce the same randomized evaluation distribution.

      **Important limitation:** This field only equates the witness evaluation
      measures. Quotient evaluations and deterministic FRI/batching transcript
      maps are handled by the strengthened theorem surfaces below. -/
  h_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    airSimulatorTranscriptMeasure qs = airHonestTranscriptMeasure qs w

  /-- Probability-level simulator correctness: the normalized simulator witness
      evaluation distribution equals the normalized honest witness distribution. -/
  h_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    airSimulatorTranscriptProbabilityMeasure qs = airHonestTranscriptProbabilityMeasure qs w

/-- Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge):
    witness evaluations are witness-independent.

    Constructs an AIRProtocolZK structure. Proved from Lemma 1 (Extension field evaluation):
    - h_simulator_uniform: witness evaluations are uniform
    - h_simulator_correct: simulator equals honest measure (witness independence)
    - h_simulator_probability_correct: normalized simulator equals honest distribution

    **Scope:** This theorem proves the unconditional witness-evaluation result.
    The conditional Layer 1+2 theorem surfaces below add quotient evaluations
    once a quotient measure implementation is supplied, and deterministic
    FRI/batching maps are handled by pushforward.

    The transcript model here is intentionally identical to ToyZK
    (witness evaluations only). -/
theorem air_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (D : Domain p)
    (hdeg : ℕ)
    (M : ℕ)
    (_d_air : ℕ)
    (_w : Fin M → Polynomial (ZMod p))  -- Non-randomized witnesses
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0) :
    AIRProtocolZK H D hdeg M n_F n_D qs h_bound := by
  constructor
  · -- h_simulator_uniform: Witness evaluations are uniform by Lemma 1 (Extension field evaluation)
    intro w i _ _ _ _
    exact evaluationsUniform_of_card_mul_le H (w i) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_correct: The simulator measure equals the honest measure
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

/-! ## Compatibility Surface: Layer 1+2 ZK from a Quotient Interface

The declarations in this section are not the primary paper path. They expose the
same witness+quotient conclusion for any caller-provided
`AIRQuotientMeasureInterface`. The paper-facing implementation is supplied
separately by `Prob.AIRPaper` through the generic `AIRLayerTwoImplementationOver`
route below.
-/

/-- Theorem-wrapper alias for the lemma-layer witness+quotient transcript type. -/
def AIRLayerTwoTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d_air : ℕ) (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) : Type :=
  JointWitnessQuotientSpace p e M d_air Q_F Q_D

/-- Derive MeasurableSpace for AIRLayerTwoTranscript from JointWitnessQuotientSpace instance. -/
instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M d_air : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)}
    [h : MeasurableSpace (JointWitnessQuotientSpace p e M d_air Q_F Q_D)] :
    MeasurableSpace (AIRLayerTwoTranscript p e M d_air Q_F Q_D) := h

/-- Conditional enriched honest transcript measure (Layer 1+2).

    This measure represents the distribution of the full enriched AIR transcript
    (witness + quotient evaluations) under honest execution with witness family `w`.

    **Construction:** Uses the interface-provided `μ_joint` field, which represents
    the honest joint distribution of witness and quotient evaluations.

    **Parameters:**
    - `w`: The honest witness family
    - `q_interface`: The quotient-measure interface providing `μ_joint`

    **Type:** `Measure (AIRLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D)` -/
def airLayerTwoHonestMeasure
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    Measure (AIRLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D) :=
  -- The honest measure is given by the interface's joint measure with the actual witness
  q_interface.μ_joint w

/-- Conditional enriched simulator transcript measure (Layer 1+2).

    This measure represents the distribution of the full enriched AIR transcript
    under simulator execution (using zero witnesses).

    **Construction:** Uses the interface-provided `μ_joint` field with zero witnesses.
    By witness-independence of the interface, this equals the honest measure.

    **Parameters:**
    - `q_interface`: The quotient-measure interface providing `μ_joint`

    **Type:** `Measure (AIRLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D)` -/
def airLayerTwoSimulatorMeasure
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    Measure (AIRLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D) :=
  -- The simulator uses zero witnesses; by witness-independence of the interface,
  -- this produces the same distribution as any other witness
  q_interface.μ_joint (fun _ => 0)

/-- Layer 1+2 ZK obtained from a supplied `AIRQuotientMeasureInterface`.

    This compatibility structure packages the lemma-layer witness+quotient ZK
    result. The public paper path constructs the analogous law through
    `AIRPaperProtocol3ProofInputs` and `theorem6_protocol3_modeled_layer_two_hvzk`. -/
structure AIRLayerTwoZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (D : Domain p)
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    -- Layer 2 interface: the conditional dependency
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)] where
  /-- The full Layer 1+2 ZK result, obtained by applying the lemma-layer theorem
      with the supplied interface. This provides witness+quotient ZK. -/
  h_witness_quotient_zk :
    AIRWitnessQuotientZK H hdeg M d_air n_F n_D qs h_bound q_interface

/-- Conditional strengthened theorem: AIR with Layer 1+2 ZK (witness + quotient).

    This theorem shows exactly what the AIR ZK guarantee strengthens to if a
    quotient-measure implementation is supplied:
    - Base: witness evaluations are witness-independent (Layer 1, proved)
    - Strengthened: witness + quotient evaluations both witness-independent (Layer 1+2)

    **Parameters:** Same as `air_protocol_zk`, plus:
    - `q_interface`: The quotient-measure interface implementation (conditional dependency)

    **Returns:** `AIRLayerTwoZK` packaging the full Layer 1+2 ZK guarantee.

    **Usage:**
    Once `μ_quotient` and `μ_joint` are implemented in `Prob/`, construct an
    `AIRQuotientMeasureInterface` and apply this theorem to obtain the
    strengthened ZK guarantee.

    **Note:** This theorem does not weaken or fake the dependency. Layer 2
    properties genuinely require the interface implementation. -/
theorem air_layer_two_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (D : Domain p)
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
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)] :
    AIRLayerTwoZK H D hdeg M d_air n_F n_D qs h_bound q_interface := by
  -- Proof: Apply the lemma-layer theorem with the supplied interface.
  -- The lemma-layer `air_witness_quotient_zk` proves Layer 1+2 ZK given the interface.
  constructor
  exact air_witness_quotient_zk p e H hdeg M d_air n_F n_D qs h_bound
    h_H_nonempty h_h_pos q_interface

/-- Conditional simulator correctness for enriched Layer 1+2 transcript.

    This theorem states that the conditional enriched honest and simulator measures
    are equal: `airLayerTwoHonestMeasure qs w q_interface = airLayerTwoSimulatorMeasure qs q_interface`.

    This is the explicit measure-equality form of zero-knowledge for the enriched
    witness+quotient transcript model. It says the simulator (using zero witnesses)
    produces exactly the same enriched transcript distribution as honest execution.

    **Proof:** By witness-independence of the interface (`h_joint_witness_independent`):
    - Honest measure: `q_interface.μ_joint w` (witness family `w`)
    - Simulator measure: `q_interface.μ_joint (fun _ => 0)` (zero witnesses)
    - Interface guarantees: `μ_joint w = μ_joint w'` for any `w, w'`
    - Therefore: `μ_joint w = μ_joint (fun _ => 0)`

    **Parameters:**
    - `w`: The honest witness family
    - `q_interface`: The quotient-measure interface (conditional dependency)

    **Statement:** Equality of explicit enriched measures on `AIRLayerTwoTranscript`,
    obtained directly from the interface's witness-independence property. -/
theorem air_layer_two_simulator_correct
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    -- The conditional dependency: Layer 2 interface implementation
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    -- Explicit simulator-correctness: enriched honest and simulator measures are equal
    airLayerTwoHonestMeasure qs w h_bound q_interface = airLayerTwoSimulatorMeasure qs h_bound q_interface := by
  -- Proof: By witness-independence of the interface's joint measure.
  -- The interface provides `h_joint_witness_independent`: ∀ w w', μ_joint w = μ_joint w'
  -- Apply with w and (fun _ => 0) to get μ_joint w = μ_joint (fun _ => 0)
  unfold airLayerTwoHonestMeasure airLayerTwoSimulatorMeasure
  -- Use the interface's joint witness-independence property
  exact q_interface.h_joint_witness_independent w (fun _ => 0)

/-- Deterministic FRI/batching maps preserve the modeled Layer 1+2 ZK distribution.

    This is the theorem-layer form of the paper's pushforward step: once the
    witness+quotient pre-FRI transcript has equal honest and simulator laws, any
    deterministic FRI transcript computed from it has equal honest and simulator laws. -/
theorem air_layer_two_deterministic_fri_simulator_correct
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    (FRITranscript : Type)
    [MeasurableSpace FRITranscript]
    (friMap : AIRLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D → FRITranscript) :
    deterministicHonestTranscriptMeasure friMap
        (airLayerTwoHonestMeasure qs w h_bound q_interface) =
      deterministicSimulatorTranscriptMeasure friMap
        (airLayerTwoSimulatorMeasure qs h_bound q_interface) := by
  exact deterministic_simulator_correct_of_pretranscript_eq friMap
    (air_layer_two_simulator_correct
      p e H hdeg M d_air w n_F n_D qs h_bound q_interface)

/-! ## Paper-Shaped AIR Layer 2 Measures

The generic `AIRQuotientMeasureInterface` above is useful for theorem-wrapper
handoffs, but the paper's AIR proof has a more specific construction:
randomized witness values are sampled on the enlarged environment `Qbar`, and
the full witness-plus-quotient Layer 2 transcript is a deterministic
reconstruction pushforward.

The theorems below expose that paper-shaped path directly at wrapper level. The
only remaining inputs are the final `Qbar` envelope facts needed by generalized
Lemma 1 (Extension field evaluation): enough masking degree and nonvanishing of `v_H` on all of `Qbar`.
-/

/-- Paper-shaped AIR Layer 2 joint simulator correctness from explicit
minpoly-degree and trace-avoidance obligations.

This is the direct wrapper-level version of the paper's Layer 2 ZK step:
construct the `Qbar` witness law from the minpoly envelope certificate, push it
through deterministic transcript reconstruction, and use witness-independence on
`Qbar`. -/
theorem air_paper_layer_two_joint_simulator_correct_of_minpoly_bounds
    {K : Type*}
    [Field K]
    [DecidableEq K]
    [Algebra (ZMod p) K]
    [Algebra.IsIntegral (ZMod p) K]
    {M C h : ℕ}
    {air : AIRConstraintSystem p K M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_sum : (∑ z ∈ data.Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data
        (airQbarWitnessMeasureInterfaceOfMinpolyBounds
          (K := K) (air := air) (H := H) (g := g)
          (Q_F := Q_F) (Q_D := Q_D) (h := h)
          data h_sum h_trace_avoid)
        w =
      airPaperLayerTwoJointMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data
        (airQbarWitnessMeasureInterfaceOfMinpolyBounds
          (K := K) (air := air) (H := H) (g := g)
          (Q_F := Q_F) (Q_D := Q_D) (h := h)
          data h_sum h_trace_avoid)
        (fun _ => 0) := by
  exact airPaperLayerTwoJointMeasure_witness_independent
    (K := K) (air := air) (H := H) (g := g)
    challenges data
    (airQbarWitnessMeasureInterfaceOfMinpolyBounds
      (K := K) (air := air) (H := H) (g := g)
      (Q_F := Q_F) (Q_D := Q_D) (h := h)
      data h_sum h_trace_avoid)
    w (fun _ => 0)

/-- Quotient-marginal version of
`air_paper_layer_two_joint_simulator_correct_of_minpoly_bounds`. -/
theorem air_paper_layer_two_quotient_simulator_correct_of_minpoly_bounds
    {K : Type*}
    [Field K]
    [DecidableEq K]
    [Algebra (ZMod p) K]
    [Algebra.IsIntegral (ZMod p) K]
    {M C h : ℕ}
    {air : AIRConstraintSystem p K M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_sum : (∑ z ∈ data.Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoQuotientMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data
        (airQbarWitnessMeasureInterfaceOfMinpolyBounds
          (K := K) (air := air) (H := H) (g := g)
          (Q_F := Q_F) (Q_D := Q_D) (h := h)
          data h_sum h_trace_avoid)
        w =
      airPaperLayerTwoQuotientMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data
        (airQbarWitnessMeasureInterfaceOfMinpolyBounds
          (K := K) (air := air) (H := H) (g := g)
          (Q_F := Q_F) (Q_D := Q_D) (h := h)
          data h_sum h_trace_avoid)
        (fun _ => 0) := by
  exact airPaperLayerTwoQuotientMeasure_witness_independent
    (K := K) (air := air) (H := H) (g := g)
    challenges data
    (airQbarWitnessMeasureInterfaceOfMinpolyBounds
      (K := K) (air := air) (H := H) (g := g)
      (Q_F := Q_F) (Q_D := Q_D) (h := h)
      data h_sum h_trace_avoid)
    w (fun _ => 0)

/-- Paper-shaped AIR Layer 2 joint simulator correctness from a splitting-field
environment plus the remaining global `Qbar` obligations.

Compared with the minpoly-bound theorem, this uses the paper environment's
cardinality theorem and only asks for:
- the paper's masking-degree budget `2·d·(e·n_F + n_D) + n_D ≤ h`, with no
  extension-degree factor, and
- global trace-domain avoidance for every point of `Qbar`. -/
theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_environment
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C h n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_trace_avoid :
      ∀ z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar,
        z.1 ∉ embeddedTraceDomain (K := Ksplit) H)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
          (p := p) (e := e) env h_nF h_nD h_budget h_trace_avoid)
        w =
      airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
          (p := p) (e := e) env h_nF h_nD h_budget h_trace_avoid)
        (fun _ => 0) := by
  exact airPaperLayerTwoJointMeasure_witness_independent
    (K := Ksplit) (air := air) (H := H) (g := g)
    challenges
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
      (p := p) (e := e) env h_nF h_nD h_budget h_trace_avoid)
    w (fun _ => 0)

/-- Paper-shaped AIR Layer 2 joint simulator correctness from the splitting-field
environment and factorwise envelope trace avoidance.

This is the wrapper-level handoff closest to the paper's construction: the
semantic layer turns the envelope nonvanishing obligations into global
nonvanishing of `v_H` on `Qbar`, and the measure layer then applies generalized
Lemma 1 (Extension field evaluation) on that `Qbar`. -/
theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_envelope_trace_avoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C h n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_envelope_trace :
      AIREnvelopeTraceAvoidance (p := p) (e := e) Ksplit H g
        air.reducedDegree Q_F_base Q_D)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeTraceAvoidance
          (p := p) (e := e) env h_nF h_nD h_budget h_envelope_trace)
        w =
      airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeTraceAvoidance
          (p := p) (e := e) env h_nF h_nD h_budget h_envelope_trace)
        (fun _ => 0) := by
  exact airPaperLayerTwoJointMeasure_witness_independent
    (K := Ksplit) (air := air) (H := H) (g := g)
    challenges
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeTraceAvoidance
      (p := p) (e := e) env h_nF h_nD h_budget h_envelope_trace)
    w (fun _ => 0)

/-- Paper-shaped AIR Layer 2 joint simulator correctness from the concrete
finite envelope-value exclusions.

This is the most explicit theorem-wrapper form of the final AIR Layer 2
obligations: supply the masking budget and finite disjointness of the envelope
values from trace-domain values. The semantic layer derives factorwise
trace-avoidance, then global `Qbar` trace-avoidance, and the measure layer
applies generalized Lemma 1 (Extension field evaluation). -/
theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_trace_exclusion
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C h n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_exclusion :
      AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g
        air.reducedDegree Q_F_base Q_D)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldTraceExclusion
          (p := p) (e := e) env h_nF h_nD h_budget h_exclusion)
        w =
      airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldTraceExclusion
          (p := p) (e := e) env h_nF h_nD h_budget h_exclusion)
        (fun _ => 0) := by
  exact airPaperLayerTwoJointMeasure_witness_independent
    (K := Ksplit) (air := air) (H := H) (g := g)
    challenges
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (airQbarWitnessMeasureInterfaceOfSplittingFieldTraceExclusion
      (p := p) (e := e) env h_nF h_nD h_budget h_exclusion)
    w (fun _ => 0)

/-- Paper-shaped AIR Layer 2 joint simulator correctness from envelope-safe
query-domain membership.

This is the theorem-wrapper form closest to an executable query sampler:
choose `Q_F` and `Q_D` as subsets of the finite envelope-safe domains, and
supply the numeric masking budget. The finite disjointness and trace-avoidance
obligations are derived automatically. -/
theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_envelope_query_domains
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C h n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepEnvelopeQueryDomain (p := p) (e := e) Ksplit H g air.reducedDegree)
    (h_QD_subset :
      Q_D ⊆
        airFRIEnvelopeQueryDomain (p := p) (e := e) Ksplit H g air.reducedDegree)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeQueryDomains
          (p := p) (e := e) env h_nF h_nD h_budget h_QF_subset h_QD_subset)
        w =
      airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeQueryDomains
          (p := p) (e := e) env h_nF h_nD h_budget h_QF_subset h_QD_subset)
        (fun _ => 0) := by
  exact airPaperLayerTwoJointMeasure_witness_independent
    (K := Ksplit) (air := air) (H := H) (g := g)
    challenges
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeQueryDomains
      (p := p) (e := e) env h_nF h_nD h_budget h_QF_subset h_QD_subset)
    w (fun _ => 0)

/-- Paper-shaped AIR Layer 2 joint simulator correctness from full paper-safe
query-domain membership.

The full domains combine the recovery-coset restrictions used by semantic
quotient reconstruction with the envelope-safe restrictions used by the `Qbar`
measure certificate. This adapter exposes a single membership condition on each
query set for custom sampler-facing integrations; the preferred package-level
API is `theorem6_protocol3_modeled_layer_two_hvzk`. -/
theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_full_query_domains
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C h n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain (p := p) (e := e) Ksplit air.reducedDegree H D g ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains
          (p := p) (e := e) env h_nF h_nD h_budget h_QF_subset h_QD_subset)
        w =
      airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains
          (p := p) (e := e) env h_nF h_nD h_budget h_QF_subset h_QD_subset)
        (fun _ => 0) := by
  exact airPaperLayerTwoJointMeasure_witness_independent
    (K := Ksplit) (air := air) (H := H) (g := g)
    challenges
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains
      (p := p) (e := e) env h_nF h_nD h_budget h_QF_subset h_QD_subset)
    w (fun _ => 0)

/-- Exact-budget variant of
`air_paper_layer_two_joint_simulator_correct_of_splitting_field_full_query_domains`.

This exposes the paper-shaped masking degree choice
`airLayerTwoMaskingBudget` — the paper's bound `2·d·(e·n_F + n_D) + n_D`,
with no extension-degree factor — and requires the paper's upper bound
`h ≤ |H|` of condition (3): once the query sets land in the full paper-safe
domains, no separate numeric budget proof is needed. -/
theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_full_query_domains_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D))]
    [DiscreteMeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D))]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (_h_upper : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ H.card)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain (p := p) (e := e) Ksplit air.reducedDegree H D g ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
          (p := p) (e := e) env h_nF h_nD h_QF_subset h_QD_subset)
        w =
      airPaperLayerTwoJointMeasure
        (K := Ksplit) (air := air) (H := H) (g := g)
        challenges
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
        (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
          (p := p) (e := e) env h_nF h_nD h_QF_subset h_QD_subset)
        (fun _ => 0) := by
  exact airPaperLayerTwoJointMeasure_witness_independent
    (K := Ksplit) (air := air) (H := H) (g := g)
    challenges
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
      (p := p) (e := e) env h_nF h_nD h_QF_subset h_QD_subset)
    w (fun _ => 0)

/-! ## Generic Paper-Shaped Layer 2 Theorem Packaging

The following structures package the paper-faithful Protocol 3 (IOP for AIR using DEEP-ALI)
Layer 2 result over an arbitrary splitting field
`Ksplit`. This is the primary path for Lemma 3 (Quotient components): it avoids
the legacy `QuerySet'` / `GaloisField p e` wrapper and states transcript
distribution equality directly for the semantic field used by the paper.
-/

/-- Generic theorem-level Layer 2 ZK package for Protocol 3 (IOP for AIR using DEEP-ALI).

The package contains the joint witness-plus-quotient transcript equality and
the quotient-marginal equality. Both are direct consequences of deterministic
pushforward from the witness-independent `Qbar` law. -/
structure AIRPaperLayerTwoZKOver
    {K : Type*} [Field K]
    {M d : ℕ}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (AIRQuotientEvaluationSpaceOver (p := p) K d Q_D)]
    [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)]
    (impl : AIRLayerTwoImplementationOver (p := p) K M d Q_F Q_D) where
  /-- The full modeled Layer 2 transcript law is independent of the witness. -/
  h_joint_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      impl.h_interface.μ_joint w =
        impl.h_interface.μ_joint (fun _ => 0)
  /-- The quotient-component marginal law is independent of the witness. -/
  h_quotient_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      impl.h_interface.μ_quotient w =
        impl.h_interface.μ_quotient (fun _ => 0)

/-- Any generic paper-shaped Layer 2 implementation immediately gives the
Layer 2 simulator-correctness package. -/
theorem air_paper_layer_two_zk_over
    {K : Type*} [Field K]
    {M d : ℕ}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (AIRQuotientEvaluationSpaceOver (p := p) K d Q_D)]
    [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)]
    (impl : AIRLayerTwoImplementationOver (p := p) K M d Q_F Q_D) :
    AIRPaperLayerTwoZKOver impl where
  h_joint_simulator_correct w :=
    impl.h_interface.h_joint_witness_independent w (fun _ => 0)
  h_quotient_simulator_correct w :=
    impl.h_interface.h_quotient_witness_independent w (fun _ => 0)

/-- Exact-budget, full-query-domain generic Layer 2 ZK theorem for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is a lower-level adapter below
`theorem6_protocol3_modeled_layer_two_hvzk`: the semantic field
is an arbitrary splitting field `Ksplit`, the query sets remain in that field
via `liftedProtocolQueries`, and the query-environment obligations are full
paper-safe query-domain membership for `Q_F` and `Q_D`. -/
theorem air_paper_layer_two_zk_over_of_splitting_field_full_query_domains_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D))]
    [DiscreteMeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D))]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    [MeasurableSpace
      (AIRQuotientEvaluationSpaceOver (p := p) Ksplit air.reducedDegree Q_D)]
    [MeasurableSpace
      (AIRJointWitnessQuotientSpaceOver Ksplit M air.reducedDegree
        (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D)]
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain (p := p) (e := e) Ksplit air.reducedDegree H D g ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase) :
    AIRPaperLayerTwoZKOver
      (airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
        (p := p) (e := e) env challenges h_nF h_nD h_QF_subset h_QD_subset) :=
  air_paper_layer_two_zk_over
    (airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
      (p := p) (e := e) env challenges h_nF h_nD h_QF_subset h_QD_subset)

/-- Sampler-facing exact-budget generic Layer 2 ZK theorem for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is an adapter below the paper-package API. Given a finite splitting setup,
a root provider, cardinality bookkeeping for `n_F`/`n_D`, and sampled query
sets contained in the full safe domains, the theorem assembles the sampling
contract, recovery-coset avoidance, envelope trace avoidance, and paper-shaped
Layer 2 implementation internally. -/
theorem air_paper_layer_two_zk_over_of_splitting_setup_full_query_domains_provider_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    (splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g air.reducedDegree Q_F_base Q_D n_F n_D)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (challenges : AIRChallenges Ksplit)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
          provider.rootBase) :
    AIRPaperLayerTwoZKOver
      (airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget
        (p := p) (e := e) (h_d_pos := h_d_pos)
        splitting provider h_nF h_nD h_degree_base_nonzero challenges
        h_QF_subset h_QD_subset) :=
  air_paper_layer_two_zk_over
    (airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget
      (p := p) (e := e) (h_d_pos := h_d_pos)
      splitting provider h_nF h_nD h_degree_base_nonzero challenges
      h_QF_subset h_QD_subset)

/-- Paper-package exact-budget generic Layer 2 ZK theorem for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is the theorem-level handoff used by the public paper-numbered alias
`theorem6_protocol3_modeled_layer_two_hvzk`: the field and query assumptions are
supplied through the paper-facing packages `AIRPaperFieldSetup` and
`AIRPaperQuerySetSetup`. Rejection sampling remains an optional way to build the
query package, but it is no longer part of the primary statement. -/
theorem air_paper_layer_two_zk_over_of_paper_setups_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (querySetup :
      AIRPaperQuerySetSetup
        (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D)
    (challenges : AIRChallenges Ksplit)
    (_h_upper : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ H.card) :
    AIRPaperLayerTwoZKOver
      (airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
        fieldSetup querySetup challenges) :=
  air_paper_layer_two_zk_over
    (airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
      fieldSetup querySetup challenges)

/-- One-bundle paper inputs for Theorem 6 (The IOP from Protocol 3 (IOP for AIR
using DEEP-ALI) is perfect honest-verifier zero-knowledge), at the modeled
Layer 2 level.

This is a convenience package over the already paper-faithful
`AIRPaperFieldSetup` and `AIRPaperQuerySetSetup` surfaces. It does not add
mathematical assumptions; it just bundles the paper's quantified field and
query hypotheses into a single object to pass to the theorem layer. -/
-- span: paper=prot:deep_ali
structure AIRPaperProtocol3ProofInputs
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F_base : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The paper's finite field package: `v_D(X^d)` splits and `ζ` is primitive. -/
  fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D
  /-- The paper-safe query-set/cardinality package. -/
  querySetup :
    AIRPaperQuerySetSetup
      (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D
  /-- Verifier challenges for Protocol 3 (IOP for AIR using DEEP-ALI). -/
  challenges : AIRChallenges Ksplit

/-- The concrete Layer 2 implementation induced by bundled Protocol 3 proof
inputs. -/
-- span: paper=prot:deep_ali
def AIRPaperProtocol3ProofInputs.implementation
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (inputs :
      AIRPaperProtocol3ProofInputs
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D) :
    AIRLayerTwoImplementationOver
      (p := p) Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
    inputs.fieldSetup inputs.querySetup inputs.challenges

/-- One-call paper-input theorem for the modeled Layer 2 part of Theorem 6
(The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect
honest-verifier zero-knowledge). -/
theorem air_paper_layer_two_zk_over_of_protocol3_inputs_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (inputs :
      AIRPaperProtocol3ProofInputs
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D)
    (_h_upper : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ H.card) :
    AIRPaperLayerTwoZKOver
      (AIRPaperProtocol3ProofInputs.implementation
        (p := p) (e := e) inputs) :=
  air_paper_layer_two_zk_over
    (AIRPaperProtocol3ProofInputs.implementation
      (p := p) (e := e) inputs)

/-- Public paper-numbered alias for Theorem 6 (The IOP from Protocol 3 (IOP for
AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge), at the modeled
Layer 2 transcript level.

The paper quantifies over the field and query-set setup assumptions. In Lean
those assumptions are bundled by `AIRPaperProtocol3ProofInputs`; this theorem is
therefore the short, paper-facing name for
`air_paper_layer_two_zk_over_of_protocol3_inputs_exact_budget`. -/
-- span: paper=thm:zk:air
theorem theorem6_protocol3_modeled_layer_two_hvzk
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (inputs :
      AIRPaperProtocol3ProofInputs
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D)
    (_h_upper : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ H.card) :
    AIRPaperLayerTwoZKOver
      (AIRPaperProtocol3ProofInputs.implementation
        (p := p) (e := e) inputs) :=
  air_paper_layer_two_zk_over_of_protocol3_inputs_exact_budget
    (p := p) (e := e) inputs _h_upper

/-! ## Full Protocol 3 verifier view

The full view is built in protocol order. First the verifier coins are sampled.
The AIR masking law then produces one linked commitment-and-opening view. The
Protocol 2 law is a continuation of that exact view, rather than an independent
product measure. This preserves the correlations needed by the paper's
simulator argument. -/

/-- The paper field and query assumptions without a fixed verifier challenge.
The full-view theorem samples that challenge in `AIRProtocol3VerifierCoins`. -/
structure AIRPaperProtocol3Setup
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F_base : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The paper's finite field and root package. -/
  fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D
  /-- The paper-safe query supports and their cardinality bounds. -/
  querySetup :
    AIRPaperQuerySetSetup
      (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D

/-- Build the AIR Layer 2 implementation for a sampled verifier challenge. -/
noncomputable def AIRPaperProtocol3Setup.implementation
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D)
    (challenges : AIRChallenges Ksplit) :
    AIRLayerTwoImplementationOver
      (p := p) Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
    setup.fieldSetup setup.querySetup challenges

/-- The reconstruction environment determined by the paper's field and query
packages. It is independent of every verifier challenge. -/
noncomputable def AIRPaperProtocol3Setup.environment
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D) :
    AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D setup.fieldSetup.h_degree_pos := by
  let provider := setup.fieldSetup.toGlobalRootProvider (p := p) (e := e)
  let roots := provider.toSplittingRootChoices
    (p := p) setup.querySetup.h_QD_subset_D
  exact AIRLayerTwoSplittingFieldEnvironment.ofComponents
    (p := p) (e := e) (Ksplit := Ksplit) (air := air) (H := H)
    (g := g) (Q_F := Q_F_base) (Q_D := Q_D) (n_F := n_F) (n_D := n_D)
    (h_d_pos := setup.fieldSetup.h_degree_pos)
    (protocolEnvelopeRootSetSetup
      (p := p) (e := e) (Ksplit := Ksplit)
      g air.reducedDegree Q_F_base Q_D n_F n_D
      setup.fieldSetup.h_degree_pos setup.querySetup.h_nF setup.querySetup.h_nD)
    (AIRQuerySamplingConditions.toProtocolSideConditions
      (p := p) (e := e) setup.querySetup.toSamplingConditions)
    roots
    (AIRQuerySamplingConditions.toRecoveryCosetAvoidance
      (p := p) (e := e) setup.querySetup.toSamplingConditions)

/-- The challenge-independent oracle domain from which every allowed Protocol 3
opening and quotient value is reconstructed. -/
noncomputable abbrev AIRPaperProtocol3Setup.OracleState
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D) :=
  (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
    setup.environment).Qbar → WitnessValueVector Ksplit M

noncomputable instance airPaperProtocol3OracleStateMeasurableSpace
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D} :
    MeasurableSpace setup.OracleState :=
  ⊤

instance airPaperProtocol3OracleStateDiscreteMeasurableSpace
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D} :
    DiscreteMeasurableSpace setup.OracleState where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The paper's exact-budget law on the committed oracle state. -/
noncomputable def AIRPaperProtocol3Setup.oracleStateMeasure
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure setup.OracleState := by
  let env := setup.environment
  letI : MeasurableSpace
      (Fin M → PolynomialsDegreeLt p
        (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D)) := ⊤
  letI : DiscreteMeasurableSpace
      (Fin M → PolynomialsDegreeLt p
        (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D)) :=
    { forall_measurableSet := fun _ => MeasurableSpace.measurableSet_top }
  exact
    (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
      (p := p) (e := e) env
      setup.querySetup.h_nF setup.querySetup.h_nD
      setup.querySetup.h_QF_subset_safe setup.querySetup.h_QD_subset_safe).μ_bar w

/-- Generalized Lemma 1 makes the complete committed oracle-state law
witness-independent before any verifier challenge is sampled. -/
theorem AIRPaperProtocol3Setup.oracleStateMeasure_witness_independent
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D)
    (w w' : Fin M → Polynomial (ZMod p)) :
    setup.oracleStateMeasure w = setup.oracleStateMeasure w' := by
  let env := setup.environment
  letI : MeasurableSpace
      (Fin M → PolynomialsDegreeLt p
        (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D)) := ⊤
  letI : DiscreteMeasurableSpace
      (Fin M → PolynomialsDegreeLt p
        (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D)) :=
    { forall_measurableSet := fun _ => MeasurableSpace.measurableSet_top }
  exact
    (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
      (p := p) (e := e) env
      setup.querySetup.h_nF setup.querySetup.h_nD
      setup.querySetup.h_QF_subset_safe setup.querySetup.h_QD_subset_safe)
      |>.h_bar_witness_independent w w'

/-- Reconstruct every allowed witness and quotient opening from one committed
oracle state after the AIR challenge is known. -/
noncomputable def AIRPaperProtocol3Setup.layerTwoTranscript
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D)
    (challenges : AIRChallenges Ksplit)
    (oracle : setup.OracleState) :
    AIRLayerTwoQueryTranscript Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  reconstructLayerTwoTranscriptFromQbar
    (K := Ksplit) air H g challenges
    (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
      setup.environment)
    oracle

/-- The same reconstruction specialized to the paper's protocol field. -/
noncomputable def AIRPaperProtocol3Setup.protocolFieldTranscript
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F Q_D)
    (challenges : AIRChallenges (AIRProtocolField p e))
    (oracle : setup.OracleState) :
    AIRLayerTwoQueryTranscript (AIRProtocolField p e) M air.reducedDegree Q_F Q_D := by
  simpa [liftedProtocolQueries_self] using setup.layerTwoTranscript challenges oracle

/-- Commitment messages derived from the complete oracle state at their
protocol stages. -/
structure AIRProtocol3OracleCommitments (M d : ℕ) where
  witness_commitments : Fin M → MerkleRoot
  quotient_commitments : Fin d → MerkleRoot

noncomputable instance airChallengesMeasurableSpace
    {K : Type*} : MeasurableSpace (AIRChallenges K) :=
  ⊤

instance airChallengesDiscreteMeasurableSpace
    {K : Type*} : DiscreteMeasurableSpace (AIRChallenges K) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Verifier coins recorded in their sampling order. Query sequences retain
order and repetitions. -/
structure AIRProtocol3VerifierCoins
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  air_challenges : AIRChallenges (AIRProtocolField p e)
  deep_queries : Fin n_F → Q_F
  protocol2_lambda : GaloisField p e
  fri_queries : Fin n_D → Q_D

/-- Ordered AIR openings selected from the committed support oracle. -/
structure AIRProtocol3QueryOpenings
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d n_F n_D : ℕ) where
  deep_values : Fin n_F → AIRDeepQueryValues (AIRProtocolField p e) M d
  fri_values : Fin n_D → AIRFRIQueryValues (AIRProtocolField p e) M d

/-- Protocol 2 messages together with the openings selected by the ordered FRI
queries. -/
structure AIRProtocol3Protocol2View
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_D : Finset (ZMod p)) (n_D : ℕ) where
  h0 : Polynomial (GaloisField p e)
  h1 : Polynomial (GaloisField p e)
  mask_evals : Fin n_D → GaloisField p e
  h0_evals : Fin n_D → GaloisField p e
  h1_evals : Fin n_D → GaloisField p e

/-- The full sampled view of Protocol 3 followed by Protocol 2. -/
-- span: paper=thm:zk:air
structure AIRProtocol3FullVerifierView
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d n_F n_D : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  commitments : AIRProtocol3OracleCommitments M d
  verifier_coins : AIRProtocol3VerifierCoins p e Q_F Q_D n_F n_D
  query_and_quotient_values : AIRProtocol3QueryOpenings p e M d n_F n_D
  protocol2_transcript : AIRProtocol3Protocol2View p e Q_D n_D

noncomputable instance airProtocol3FullVerifierViewMeasurableSpace
    {M d n_F n_D : ℕ}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRProtocol3FullVerifierView p e M d n_F n_D Q_F Q_D) :=
  ⊤

instance airProtocol3FullVerifierViewDiscreteMeasurableSpace
    {M d n_F n_D : ℕ}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRProtocol3FullVerifierView p e M d n_F n_D Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The Protocol 2 honest and simulated inputs associated with one sampled AIR
state. Both sides use the same claimed values and verifier-selected points. -/
structure AIRProtocol3Protocol2Inputs
    (H : Finset (ZMod p)) (hdeg N n_F : ℕ)
    (Q_D : Finset (ZMod p))
    (points : Fin n_F → GaloisField p e)
    (values : Fin N → Fin n_F → GaloisField p e) where
  honest_oracles : Fin N → Polynomial (ZMod p)
  simulator_oracles : Fin N → Polynomial (ZMod p)
  honest_data : Protocol2DeepQuotientData
    (p := p) (e := e) points values honest_oracles
  simulator_data : Protocol2DeepQuotientData
    (p := p) (e := e) points values simulator_oracles
  h_honest_degree : ∀ i, (honest_oracles i).natDegree < H.card + hdeg
  h_simulator_degree : ∀ i, (simulator_oracles i).natDegree < H.card + hdeg
  h_budget_pos : 2 ≤ H.card + hdeg
  h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin n_F,
    algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j
  h_qd_agreement : ∀ i : Fin N, ∀ x : Q_D,
    (honest_oracles i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
        (algebraMap (ZMod p) (GaloisField p e) x.1) =
      (simulator_oracles i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
        (algebraMap (ZMod p) (GaloisField p e) x.1)

/-- The selected DEEP points, as Protocol 2 points. -/
def airProtocol3Protocol2Points
    {Q_F : Finset (AIRProtocolField p e)} {n_F : ℕ}
    (queries : Fin n_F → Q_F) :
    Fin n_F → GaloisField p e :=
  fun j => (queries j).1

/-- The selected witness and quotient claims, combined in the order expected by
Protocol 2. -/
def airProtocol3Protocol2Values
    {M d n_F : ℕ}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (transcript :
      AIRLayerTwoQueryTranscript (AIRProtocolField p e) M d Q_F Q_D)
    (queries : Fin n_F → Q_F) :
    Fin (M + d) → Fin n_F → GaloisField p e :=
  Fin.addCases
    (fun i j => (transcript.deep_values (queries j)).witness_values i)
    (fun k j => (transcript.deep_values (queries j)).quotient_values k)

/-- Project the full AIR support transcript through the verifier's ordered query
sequences. -/
def airProtocol3QueryOpenings
    {M d n_F n_D : ℕ}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (transcript :
      AIRLayerTwoQueryTranscript (AIRProtocolField p e) M d Q_F Q_D)
    (deepQueries : Fin n_F → Q_F)
    (friQueries : Fin n_D → Q_D) :
    AIRProtocol3QueryOpenings p e M d n_F n_D where
  deep_values := fun j => transcript.deep_values (deepQueries j)
  fri_values := fun j => transcript.fri_values (friQueries j)

/-- Project the Protocol 2 transcript through the ordered FRI queries. -/
def airProtocol3Protocol2QueryView
    {Q_D : Finset (ZMod p)} {n_D : ℕ}
    (queries : Fin n_D → Q_D)
    (transcript : Protocol2FRIView p e Q_D) :
    AIRProtocol3Protocol2View p e Q_D n_D where
  h0 := transcript.h0
  h1 := transcript.h1
  mask_evals := fun j => transcript.mask_evals (queries j)
  h0_evals := fun j => transcript.h0.eval
    (algebraMap (ZMod p) (GaloisField p e) (queries j).1)
  h1_evals := fun j => transcript.h1.eval
    (algebraMap (ZMod p) (GaloisField p e) (queries j).1)

/-- Build the concrete Protocol 2 inputs from one committed AIR oracle state,
one AIR challenge, and the ordered DEEP queries. -/
noncomputable abbrev AIRProtocol3Protocol2InputBuilder
    {M C n_F n_D hdeg : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F Q_D) :=
  (oracle : setup.OracleState) →
  (challenges : AIRChallenges (AIRProtocolField p e)) →
  (deepQueries : Fin n_F → Q_F) →
    AIRProtocol3Protocol2Inputs
      (p := p) (e := e) H hdeg (M + air.reducedDegree) n_F Q_D
      (airProtocol3Protocol2Points deepQueries)
      (airProtocol3Protocol2Values
        (setup.protocolFieldTranscript challenges oracle) deepQueries)

/-- Honest full-view law in protocol order. The committed oracle state is
sampled first. Commitments are derived before the query sequences, and all
openings are projections of that same state. -/
noncomputable def airProtocol3FullHonestViewMeasure
    {M C n_F n_D hdeg : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F Q_D)
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (witnessCommitments : setup.OracleState → Fin M → MerkleRoot)
    (quotientCommitments :
      setup.OracleState → AIRChallenges (AIRProtocolField p e) →
        AIRLayerTwoQueryTranscript (AIRProtocolField p e) M air.reducedDegree Q_F Q_D →
          Fin air.reducedDegree → MerkleRoot)
    (protocol2Inputs : AIRProtocol3Protocol2InputBuilder (hdeg := hdeg) setup)
    (decomp : Protocol2FRIDecomposition p e hdeg)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRProtocol3FullVerifierView
      p e M air.reducedDegree n_F n_D Q_F Q_D) :=
  (setup.oracleStateMeasure w).bind fun oracle =>
    airChallengeMeasure.bind fun challenges =>
      let transcript := setup.protocolFieldTranscript challenges oracle
      let commitments : AIRProtocol3OracleCommitments M air.reducedDegree :=
        { witness_commitments := witnessCommitments oracle
          quotient_commitments := quotientCommitments oracle challenges transcript }
      deepQueryMeasure.bind fun deepQueries =>
        protocol2LambdaMeasure.bind fun lambda =>
          let inputs := protocol2Inputs oracle challenges deepQueries
          (protocol2FRIViewProbabilityMeasure (H := H) Q_D
              (protocol2DeepQuotientBatchPart
                (p := p) (e := e) lambda inputs.honest_data) decomp).bind
            fun protocol2Transcript =>
              Measure.map
                (fun friQueries =>
                  { commitments := commitments
                    verifier_coins :=
                      { air_challenges := challenges
                        deep_queries := deepQueries
                        protocol2_lambda := lambda
                        fri_queries := friQueries }
                    query_and_quotient_values :=
                      airProtocol3QueryOpenings transcript deepQueries friQueries
                    protocol2_transcript :=
                      airProtocol3Protocol2QueryView friQueries protocol2Transcript })
                friQueryMeasure

/-- The simulator uses the zero-witness AIR oracle law and the simulator side
of the concrete Protocol 2 inputs. It has no witness argument. -/
noncomputable def airProtocol3FullSimulatorViewMeasure
    {M C n_F n_D hdeg : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F Q_D)
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (witnessCommitments : setup.OracleState → Fin M → MerkleRoot)
    (quotientCommitments :
      setup.OracleState → AIRChallenges (AIRProtocolField p e) →
        AIRLayerTwoQueryTranscript (AIRProtocolField p e) M air.reducedDegree Q_F Q_D →
          Fin air.reducedDegree → MerkleRoot)
    (protocol2Inputs : AIRProtocol3Protocol2InputBuilder (hdeg := hdeg) setup)
    (decomp : Protocol2FRIDecomposition p e hdeg) :
    Measure (AIRProtocol3FullVerifierView
      p e M air.reducedDegree n_F n_D Q_F Q_D) :=
  (setup.oracleStateMeasure (fun _ => 0)).bind fun oracle =>
    airChallengeMeasure.bind fun challenges =>
      let transcript := setup.protocolFieldTranscript challenges oracle
      let commitments : AIRProtocol3OracleCommitments M air.reducedDegree :=
        { witness_commitments := witnessCommitments oracle
          quotient_commitments := quotientCommitments oracle challenges transcript }
      deepQueryMeasure.bind fun deepQueries =>
        protocol2LambdaMeasure.bind fun lambda =>
          let inputs := protocol2Inputs oracle challenges deepQueries
          (protocol2FRIViewProbabilityMeasure (H := H) Q_D
              (protocol2DeepQuotientBatchPart
                (p := p) (e := e) lambda inputs.simulator_data) decomp).bind
            fun protocol2Transcript =>
              Measure.map
                (fun friQueries =>
                  { commitments := commitments
                    verifier_coins :=
                      { air_challenges := challenges
                        deep_queries := deepQueries
                        protocol2_lambda := lambda
                        fri_queries := friQueries }
                    query_and_quotient_values :=
                      airProtocol3QueryOpenings transcript deepQueries friQueries
                    protocol2_transcript :=
                      airProtocol3Protocol2QueryView friQueries protocol2Transcript })
                friQueryMeasure

/-- Theorem 6 for the complete sampled verifier view. The AIR equality is
applied to the pre-challenge oracle-state law. For each resulting state and
coin sequence, Lemma 2 equates the honest and simulated Protocol 2 laws. -/
-- span: paper=thm:zk:air
theorem theorem6_protocol3_hvzk
    {M C n_F n_D hdeg : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F Q_D)
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (witnessCommitments : setup.OracleState → Fin M → MerkleRoot)
    (quotientCommitments :
      setup.OracleState → AIRChallenges (AIRProtocolField p e) →
        AIRLayerTwoQueryTranscript (AIRProtocolField p e) M air.reducedDegree Q_F Q_D →
          Fin air.reducedDegree → MerkleRoot)
    (protocol2Inputs : AIRProtocol3Protocol2InputBuilder (hdeg := hdeg) setup)
    (decomp : Protocol2FRIDecomposition p e hdeg)
    (w : Fin M → Polynomial (ZMod p)) :
    airProtocol3FullSimulatorViewMeasure
        setup airChallengeMeasure deepQueryMeasure protocol2LambdaMeasure
        friQueryMeasure witnessCommitments quotientCommitments protocol2Inputs decomp =
      airProtocol3FullHonestViewMeasure
        setup airChallengeMeasure deepQueryMeasure protocol2LambdaMeasure
        friQueryMeasure witnessCommitments quotientCommitments protocol2Inputs decomp w := by
  unfold airProtocol3FullSimulatorViewMeasure airProtocol3FullHonestViewMeasure
  rw [setup.oracleStateMeasure_witness_independent (fun _ => 0) w]
  apply Measure.bind_congr_right
  filter_upwards [] with oracle
  apply Measure.bind_congr_right
  filter_upwards [] with challenges
  apply Measure.bind_congr_right
  filter_upwards [] with deepQueries
  apply Measure.bind_congr_right
  filter_upwards [] with lambda
  let inputs := protocol2Inputs oracle challenges deepQueries
  have h_protocol2 :
      protocol2FRIViewProbabilityMeasure (H := H) Q_D
          (protocol2DeepQuotientBatchPart
            (p := p) (e := e) lambda inputs.simulator_data) decomp =
        protocol2FRIViewProbabilityMeasure (H := H) Q_D
          (protocol2DeepQuotientBatchPart
            (p := p) (e := e) lambda inputs.honest_data) decomp :=
    protocol2FRIViewProbabilityMeasure_eq_of_protocol2_inputs
      (p := p) (e := e) (H := H) (hdeg := hdeg) (Q_D := Q_D)
      lambda inputs.simulator_data inputs.honest_data decomp
      inputs.h_simulator_degree inputs.h_honest_degree inputs.h_budget_pos
      inputs.h_qd_disjoint
      (fun i x => (inputs.h_qd_agreement i x).symm)
  let continueProtocol2 :
      Protocol2FRIView p e Q_D →
        Measure (AIRProtocol3FullVerifierView
          p e M air.reducedDegree n_F n_D Q_F Q_D) :=
    fun protocol2Transcript =>
    Measure.map
      (fun friQueries =>
        { commitments :=
            { witness_commitments := witnessCommitments oracle
              quotient_commitments := quotientCommitments oracle challenges
                (setup.protocolFieldTranscript challenges oracle) }
          verifier_coins :=
            { air_challenges := challenges
              deep_queries := deepQueries
              protocol2_lambda := lambda
              fri_queries := friQueries }
          query_and_quotient_values := airProtocol3QueryOpenings
            (setup.protocolFieldTranscript challenges oracle) deepQueries friQueries
          protocol2_transcript :=
            airProtocol3Protocol2QueryView friQueries protocol2Transcript })
      friQueryMeasure
  simpa only [inputs, continueProtocol2] using
    congrArg (fun μ => μ.bind continueProtocol2) h_protocol2


/-! ## Conditional Projection Theorems: Enriched Model Recovers Witness-Only Model

These theorems connect the enriched Layer 1+2 transcript model back to the existing
witness-only model. They state that if the interface satisfies marginal compatibility,
then projecting the enriched measures recovers the witness-only measures.

This provides the crucial link: the enriched model is a conservative extension of
the witness-only model, with the same witness-evaluation marginal.
-/

/-- Conditional theorem: projecting enriched honest measure recovers witness-only honest measure.

    **Assumption:** `marg_compat` - an `AIRMarginalCompatibility` structure providing
    the marginal compatibility property that the witness-component of `μ_joint w`
    equals the witness-only transcript measure.

    **Statement:** `Measure.map projectWitnessComponent (airLayerTwoHonestMeasure ...)`
    equals `airHonestTranscriptMeasure ...`.

    **Proof:** By definition of `airLayerTwoHonestMeasure` and the marginal compatibility
    property of the interface. -/
theorem air_layer_two_honest_projection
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    (marg_compat : @AIRMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) :
    -- Projecting enriched honest measure recovers witness-only honest measure
    Measure.map projectToWitnessOnly (airLayerTwoHonestMeasure qs w h_bound q_interface) =
      airHonestTranscriptMeasure qs w := by
  -- Proof: By definition of airLayerTwoHonestMeasure and marginal compatibility.
  simp only [airLayerTwoHonestMeasure, airHonestTranscriptMeasure]
  -- The marginal compatibility field gives exactly this equality
  exact marg_compat.h_marginal_compatible w

/-- Conditional theorem: projecting enriched simulator measure recovers witness-only simulator measure.

    **Assumption:** `marg_compat` - an `AIRMarginalCompatibility` structure providing
    the marginal compatibility property.

    **Statement:** `Measure.map projectWitnessComponent (airLayerTwoSimulatorMeasure ...)`
    equals `airSimulatorTranscriptMeasure ...`.

    **Proof:** By definition and marginal compatibility applied to zero witnesses. -/
theorem air_layer_two_simulator_projection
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    (marg_compat : @AIRMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) :
    -- Projecting enriched simulator measure recovers witness-only simulator measure
    Measure.map projectToWitnessOnly (airLayerTwoSimulatorMeasure qs h_bound q_interface) =
      airSimulatorTranscriptMeasure qs := by
  -- Proof: By definition of airLayerTwoSimulatorMeasure and marginal compatibility.
  simp only [airLayerTwoSimulatorMeasure, airSimulatorTranscriptMeasure]
  -- The marginal compatibility applied to zero witnesses gives this equality
  exact marg_compat.h_marginal_compatible (fun _ => 0)

/-! ## Conservative Extension Adapter

These compatibility declarations show that a witness+quotient interface with the
right witness marginal recovers the witness-only theorem by projection. They are
useful for alternative quotient-measure implementations; the paper-facing AIR
path uses the generic splitting-field package above.
-/

/-- Projection package showing that an interface-level witness+quotient model
    preserves the witness-only marginal theorem. -/
structure AIRConservativeExtension
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (D : Domain p)
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    -- Layer 1: Already proved witness-only ZK
    (witness_only : AIRProtocolZK H D hdeg M n_F n_D qs h_bound)
    -- Layer 2 conditional dependencies
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (layer_two : AIRLayerTwoZK H D hdeg M d_air n_F n_D qs h_bound q_interface)
    (marg_compat : @AIRMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) where
  /-- The enriched simulator-correctness theorem:
      enriched honest measure equals enriched simulator measure.
      This comes from the Layer 2 ZK result. -/
  h_enriched_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    airLayerTwoHonestMeasure qs w h_bound q_interface = airLayerTwoSimulatorMeasure qs h_bound q_interface
  /-- The honest projection theorem:
      projecting enriched honest measure recovers witness-only honest measure. -/
  h_honest_projection :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    Measure.map projectToWitnessOnly (airLayerTwoHonestMeasure qs w h_bound q_interface) =
      airHonestTranscriptMeasure qs w
  /-- The simulator projection theorem:
      projecting enriched simulator measure recovers witness-only simulator measure. -/
  h_simulator_projection :
    Measure.map projectToWitnessOnly (airLayerTwoSimulatorMeasure qs h_bound q_interface) =
      airSimulatorTranscriptMeasure qs
  /-- Witness-only simulator correctness recovered by projecting the enriched
      equality through the witness component. -/
  h_conservative_extension :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    airHonestTranscriptMeasure qs w = airSimulatorTranscriptMeasure qs

/-- Build the projection package by composing enriched simulator correctness with
    the honest and simulator marginal equalities. -/
theorem air_conservative_extension
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {D : Domain p}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    -- Layer 1: Already proved witness-only ZK (implicit parameter)
    (witness_only : AIRProtocolZK H D hdeg M n_F n_D qs h_bound)
    -- Layer 2 conditional dependencies
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (layer_two : AIRLayerTwoZK H D hdeg M d_air n_F n_D qs h_bound q_interface)
    (marg_compat : @AIRMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ q_interface) :
    AIRConservativeExtension H D hdeg M d_air n_F n_D qs h_bound witness_only q_interface layer_two marg_compat := by
  constructor
  · -- h_enriched_simulator_correct: Use enriched simulator correctness
    intro w
    apply air_layer_two_simulator_correct
  · -- h_honest_projection: Use honest projection theorem
    intro w
    apply air_layer_two_honest_projection
    all_goals assumption
  · -- h_simulator_projection: Use simulator projection theorem
    apply air_layer_two_simulator_projection
    all_goals assumption
  · -- h_conservative_extension: The key result by composing the square
    intro w
    -- Transitivity of the three equalities:
    -- 1. Project enriched honest to witness-only honest (h_honest_projection)
    -- 2. Enriched honest = enriched simulator (h_enriched_simulator_correct)
    -- 3. Project enriched simulator to witness-only simulator (h_simulator_projection)
    calc
      airHonestTranscriptMeasure qs w
          = Measure.map projectToWitnessOnly (airLayerTwoHonestMeasure qs w h_bound q_interface) := by
            symm
            apply air_layer_two_honest_projection
            all_goals assumption
      _ = Measure.map projectToWitnessOnly (airLayerTwoSimulatorMeasure qs h_bound q_interface) := by
            rw [air_layer_two_simulator_correct]
      _ = airSimulatorTranscriptMeasure qs := by
            apply air_layer_two_simulator_projection
            all_goals assumption

/-! ## Typed Handoff for Layer 2 AIR Implementations

This section provides the theorem-layer entry point for `Prob/`
implementations of the AIR quotient-measure layer.

Given:
- a concrete `AIRQuotientMeasureInterface`
- a proof of `AIRMarginalCompatibility`

the structures below package the full Layer 1+2 theorem consequences:
- enriched simulator-correctness
- conservative extension back to the witness-only theorem

Layer 3 (FRI / batching) is handled by deterministic pushforward theorems once
a concrete transcript map from the modeled Layer 1+2 transcript is supplied.
-/

/-- A complete Layer 2 implementation for AIR.

    A `Prob/` implementation constructs this bundle by providing:
    - a witness-parameterized quotient/joint measure interface
    - a marginal compatibility proof showing the witness projection recovers the
      existing witness-only transcript measure -/
structure AIRLayerTwoImplementation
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)] where
  /-- Concrete quotient/joint measures with witness-independence proofs. -/
  h_interface :
    @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound
  /-- The enriched joint measure projects to the witness-only AIR transcript law. -/
  h_marginal_compat :
    @AIRMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ h_interface

/-- All theorem-layer Layer 1+2 ZK consequences of a complete AIR implementation.

    This packages:
    - the enriched witness+quotient ZK theorem
    - the conservative-extension theorem recovering the witness-only theorem
    - a marker that deterministic Layer 3 transcript maps are available by
      pushforward from Layer 1+2. -/
structure AIRLayerTwoZKResults
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (D : Domain p)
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (witness_only : AIRProtocolZK H D hdeg M n_F n_D qs h_bound)
    (layer_two_impl : AIRLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound) where
  /-- Enriched Layer 1+2 ZK on witness and quotient evaluations. -/
  h_layer_two_zk :
    AIRLayerTwoZK H D hdeg M d_air n_F n_D qs h_bound layer_two_impl.h_interface
  /-- The recovered witness-only simulator-correctness theorem. -/
  h_conservative_ext :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      airHonestTranscriptMeasure qs w = airSimulatorTranscriptMeasure qs
  /-- Deterministic Layer 3 transcript maps out of the modeled Layer 1+2
      transcript are available by pushforward.

      This is a documentation marker, not an extra proof obligation. -/
  h_deterministic_layer_three_available : Unit

/-- Instantiate all Layer 1+2 AIR theorem consequences from a complete
    quotient-measure implementation bundle. -/
def air_instantiate_layer_two
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {D : Domain p}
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
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (witness_only : AIRProtocolZK H D hdeg M n_F n_D qs h_bound)
    (layer_two_impl : AIRLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound) :
    @AIRLayerTwoZKResults p _ e _ H D hdeg M d_air n_F n_D qs h_bound
      _h_H_nonempty _h_h_pos
      _ _ _ _ _ _ witness_only layer_two_impl := by
  have h_layer_two : AIRLayerTwoZK H D hdeg M d_air n_F n_D qs h_bound layer_two_impl.h_interface :=
    air_layer_two_zk p e H D hdeg M d_air (fun _ => 0) n_F n_D qs h_bound
      _h_H_nonempty _h_h_pos layer_two_impl.h_interface
  have h_marginal :
      @AIRMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
        _ _ _ _ _ _ layer_two_impl.h_interface :=
    layer_two_impl.h_marginal_compat
  have h_conservative :
      ∀ (w : Fin M → Polynomial (ZMod p)),
        airHonestTranscriptMeasure qs w = airSimulatorTranscriptMeasure qs := by
    intro w
    calc
      airHonestTranscriptMeasure qs w
          = Measure.map projectToWitnessOnly
              (airLayerTwoHonestMeasure qs w h_bound layer_two_impl.h_interface) := by
              symm
              exact air_layer_two_honest_projection
                (w := w) (q_interface := layer_two_impl.h_interface) h_marginal
      _ = Measure.map projectToWitnessOnly
            (airLayerTwoSimulatorMeasure qs h_bound layer_two_impl.h_interface) := by
              rw [air_layer_two_simulator_correct p e H hdeg M d_air w n_F n_D qs h_bound
                layer_two_impl.h_interface]
      _ = airSimulatorTranscriptMeasure qs := by
              exact air_layer_two_simulator_projection
                (q_interface := layer_two_impl.h_interface) h_marginal
  exact {
    h_layer_two_zk := h_layer_two
    h_conservative_ext := h_conservative
    h_deterministic_layer_three_available := ()
  }

end AIRZKProof

end ZkStarks
