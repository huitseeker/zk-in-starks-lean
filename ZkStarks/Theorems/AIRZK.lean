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

The full view models the paper's pure IOP. It records the witness, quotient,
mask, and Protocol 2 component oracle-submission stages without adding a hash
commitment scheme. The complete mask is sampled before the Protocol 2 batching
challenge, and every displayed opening is derived from retained polynomials. -/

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

/-- Oracle-submission rounds in the paper's pure IOP model. These tokens record
the four prover-message stages. They are not hashes or authenticated data, and
the theorem below makes no IOP-to-commitment compilation claim. -/
structure AIRProtocol3IOPCommitments (M d : ℕ) where
  witness_oracles : Fin M → Unit
  quotient_oracles : Fin d → Unit
  mask_oracle : Unit
  protocol2_component_oracles : Fin 2 → Unit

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

/-- Fixed-length FRI verifier challenges. The first entry combines the two
Protocol 2 component oracles. Each remaining entry folds the preceding
polynomial by its even and odd coefficient parts. -/
structure AIRProtocol3FRIChallenges
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (rounds : ℕ) where
  values : Fin rounds → GaloisField p e

noncomputable instance airProtocol3FRIChallengesMeasurableSpace {rounds : ℕ} :
    MeasurableSpace (AIRProtocol3FRIChallenges p e rounds) :=
  ⊤

instance airProtocol3FRIChallengesDiscreteMeasurableSpace {rounds : ℕ} :
    DiscreteMeasurableSpace (AIRProtocol3FRIChallenges p e rounds) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Even coefficient part of a polynomial, with exponents divided by two. -/
def airProtocol3FRIEvenPart
    (P : Polynomial (GaloisField p e)) : Polynomial (GaloisField p e) :=
  P.sum fun n a =>
    if n % 2 = 0 then Polynomial.monomial (n / 2) a else 0

/-- Odd coefficient part of a polynomial, with exponents divided by two. -/
def airProtocol3FRIOddPart
    (P : Polynomial (GaloisField p e)) : Polynomial (GaloisField p e) :=
  P.sum fun n a =>
    if n % 2 = 1 then Polynomial.monomial (n / 2) a else 0

/-- One standard coefficient-form FRI fold. -/
def airProtocol3FRIFold
    (challenge : GaloisField p e)
    (P : Polynomial (GaloisField p e)) : Polynomial (GaloisField p e) :=
  airProtocol3FRIEvenPart P +
    Polynomial.C challenge * airProtocol3FRIOddPart P

/-- One query transition between consecutive FRI domains. Every evaluation
point carries its membership in the domain of the corresponding oracle. -/
structure AIRProtocol3FRIQueryRound
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] where
  round : ℕ
  current_domain : Finset (GaloisField p e)
  next_domain : Finset (GaloisField p e)
  positive_point : {x // x ∈ current_domain}
  negative_point : {x // x ∈ current_domain}
  next_point : {x // x ∈ next_domain}
  h_negative_point : negative_point.1 = -positive_point.1
  h_next_point : next_point.1 = positive_point.1 ^ 2
  positive_eval : GaloisField p e
  negative_eval : GaloisField p e
  next_eval : GaloisField p e

/-- Later FRI round polynomials, excluding the supplied current round. -/
def airProtocol3FRIFoldTail
    (current : Polynomial (GaloisField p e)) :
    List (GaloisField p e) → List (Polynomial (GaloisField p e))
  | [] => []
  | challenge :: rest =>
      let next := airProtocol3FRIFold challenge current
      next :: airProtocol3FRIFoldTail next rest

/-- Complete FRI round polynomial sequence. The first challenge combines the
two initial component oracles, as required by the paper's two-oracle first
fold, and all later rounds use `airProtocol3FRIFold`. -/
def airProtocol3FRIRoundPolynomials
    {Q_D : Finset (ZMod p)}
    (transcript : Protocol2FRIView p e Q_D)
    {rounds : ℕ}
    (h_rounds_pos : 0 < rounds)
    (challenges : AIRProtocol3FRIChallenges p e rounds) :
    List (Polynomial (GaloisField p e)) :=
  let challengeList := List.ofFn challenges.values
  let firstRound := transcript.h0 +
    Polynomial.C (challenges.values ⟨0, h_rounds_pos⟩) * transcript.h1
  firstRound :: airProtocol3FRIFoldTail firstRound challengeList.tail

/-- A complete binary FRI schedule. It carries the round-domain chain, the
per-round halving bound, and a proof that the last polynomial is constant. -/
structure AIRProtocol3FRISchedule
    (p : ℕ) [Fact p.Prime] (e traceSize : ℕ) [Fact (e > 0)]
    (D : Finset (ZMod p)) where
  rounds : ℕ
  h_rounds_pos : 0 < rounds
  domains : ℕ → Finset (GaloisField p e)
  h_domain_zero : domains 0 = D.image (algebraMap (ZMod p) (GaloisField p e))
  h_neg : ∀ i, i < rounds → ∀ x ∈ domains i, -x ∈ domains i
  h_domain_succ : ∀ i, i + 1 < rounds →
    domains (i + 1) = (domains i).image fun x => x ^ 2
  h_fiber_card : ∀ i, i + 1 < rounds → ∀ y ∈ domains (i + 1),
    ((domains i).filter fun x => x ^ 2 = y).card = 2
  h_card_halves : ∀ i, i + 1 < rounds →
    (domains i).card = 2 * (domains (i + 1)).card
  h_reduction : traceSize ≤ 2 ^ (rounds - 1)
  h_round_degree : ∀ {Q_D : Finset (ZMod p)}
      (transcript : Protocol2FRIView p e Q_D)
      (challenges : AIRProtocol3FRIChallenges p e rounds)
      (i : Fin rounds),
    transcript.h0.natDegree < traceSize →
    transcript.h1.natDegree < traceSize →
    ((airProtocol3FRIRoundPolynomials transcript h_rounds_pos challenges).getD
        i.1 0).natDegree < (traceSize + 2 ^ i.1 - 1) / 2 ^ i.1
  h_terminal : ∀ {Q_D : Finset (ZMod p)}
      (transcript : Protocol2FRIView p e Q_D)
      (challenges : AIRProtocol3FRIChallenges p e rounds),
    transcript.h0.natDegree < traceSize →
    transcript.h1.natDegree < traceSize →
    ((airProtocol3FRIRoundPolynomials transcript h_rounds_pos challenges).getLastD
        0).natDegree < 1

/-- Every point of the paper's evaluation domain belongs to the exact first
FRI domain. -/
lemma AIRProtocol3FRISchedule.initial_mem
    {D : Finset (ZMod p)}
    (schedule : AIRProtocol3FRISchedule p e traceSize D)
    (x : D) :
    algebraMap (ZMod p) (GaloisField p e) x.1 ∈ schedule.domains 0 := by
  rw [schedule.h_domain_zero]
  exact Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩

/-- Squaring a point in one FRI domain lands in the exact successor domain. -/
lemma AIRProtocol3FRISchedule.square_mem
    {D : Finset (ZMod p)}
    (schedule : AIRProtocol3FRISchedule p e traceSize D)
    (i : ℕ)
    (h_next : i + 1 < schedule.rounds)
    (x : GaloisField p e)
    (h_x : x ∈ schedule.domains i) :
    x ^ 2 ∈ schedule.domains (i + 1) := by
  rw [schedule.h_domain_succ i h_next]
  exact Finset.mem_image.mpr ⟨x, h_x, rfl⟩

/-- Query path for the later folds. Each step opens the current polynomial at
`x` and `-x` in its current domain, then the next polynomial at `x²` in the
next domain. -/
def airProtocol3FRIQueryPath
    {D : Finset (ZMod p)}
    (schedule : AIRProtocol3FRISchedule p e traceSize D)
    (current : Polynomial (GaloisField p e))
    (point : GaloisField p e)
    (round : ℕ)
    (h_point : point ∈ schedule.domains round) :
    (challenges : List (GaloisField p e)) →
    round + challenges.length < schedule.rounds →
    List (AIRProtocol3FRIQueryRound p e)
  | [], _ => []
  | challenge :: rest, h_bound =>
      let next := airProtocol3FRIFold challenge current
      have h_round : round < schedule.rounds := by
        simp only [List.length_cons] at h_bound
        omega
      have h_next : round + 1 < schedule.rounds := by
        simp only [List.length_cons] at h_bound
        omega
      have h_negative := schedule.h_neg round h_round point h_point
      have h_next_point := schedule.square_mem round h_next point h_point
      { round := round
        current_domain := schedule.domains round
        next_domain := schedule.domains (round + 1)
        positive_point := ⟨point, h_point⟩
        negative_point := ⟨-point, h_negative⟩
        next_point := ⟨point ^ 2, h_next_point⟩
        h_negative_point := rfl
        h_next_point := rfl
        positive_eval := current.eval point
        negative_eval := current.eval (-point)
        next_eval := next.eval (point ^ 2) } ::
        airProtocol3FRIQueryPath schedule next (point ^ 2) (round + 1)
          h_next_point rest (by
            simp only [List.length_cons] at h_bound
            omega)

/-- Pure-IOP FRI commit phase, constructed from the retained Protocol 2
components and verifier folding challenges. -/
structure AIRProtocol3FRICommitPhase
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] where
  folding_challenges : List (GaloisField p e)
  round_oracles : List Unit
  round_domains : List (Finset (GaloisField p e))
  final_polynomial : Polynomial (GaloisField p e)
  terminal_degree_bound : ℕ

/-- Protocol 2 and FRI values visible at the ordered FRI queries. Every field
is computed from retained mask, component, and folded-round polynomials. -/
structure AIRProtocol3Protocol2QueryValues
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (n_D : ℕ) where
  mask_evals : Fin n_D → GaloisField p e
  component_evals : Fin n_D → Fin 2 → GaloisField p e
  first_round_evals : Fin n_D → GaloisField p e
  fold_query_path : Fin n_D → List (AIRProtocol3FRIQueryRound p e)

/-- Complete pure-IOP Protocol 2 transcript. It contains the folding
challenges, every folded polynomial oracle, the final polynomial, and the
values opened by the ordered FRI queries. -/
structure AIRProtocol3Protocol2View
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (n_D : ℕ) where
  fri_commit_phase : AIRProtocol3FRICommitPhase p e
  query_values : AIRProtocol3Protocol2QueryValues p e n_D

/-- The full sampled view of Protocol 3 followed by Protocol 2. -/
-- span: paper=thm:zk:air
structure AIRProtocol3FullVerifierView
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d n_F n_D : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  commitments : AIRProtocol3IOPCommitments M d
  verifier_coins : AIRProtocol3VerifierCoins p e Q_F Q_D n_F n_D
  query_and_quotient_values : AIRProtocol3QueryOpenings p e M d n_F n_D
  protocol2_transcript : AIRProtocol3Protocol2View p e n_D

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

/-- The paper's randomizer degree used for AIR witness masking. -/
abbrev AIRProtocol3MaskingBudget
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (n_F n_D : ℕ) : ℕ :=
  airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D

/-- The excess-degree budget used by Protocol 2 after quotient decomposition:
`ceil((d + 1) * h / d)`, written with natural-number division. -/
def AIRProtocol3Protocol2Budget
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (n_F n_D : ℕ) : ℕ :=
  ((air.reducedDegree + 1) *
      AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D +
      air.reducedDegree - 1) /
    air.reducedDegree

/-- The complete randomizer source retained by an honest or simulated run. -/
abbrev AIRProtocol3RandomizerState
    (M : ℕ) (h : ℕ) :=
  Fin M → PolynomialsDegreeLt p h

/-- The actual randomized witness polynomial committed by Protocol 3. -/
def airProtocol3MaskedWitness
    {M h : ℕ}
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (r : AIRProtocol3RandomizerState (p := p) M h) :
    Fin M → Polynomial (ZMod p) :=
  fun i => w i + vanishingPoly H * (r i).val

/-- Quotient data produced from an actual randomized witness. The degree field
is exactly the condition consumed by Protocol 2. -/
structure AIRProtocol3QuotientOracleWitness
    {M C h : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (AIRProtocolField p e)) where
  quotientWitness :
    AIRQuotientWitness (K := AIRProtocolField p e) air H g w challenges
  h_component_degree : ∀ j,
    (quotientWitness.components j).natDegree < H.card + h

/-- Bounded quotient components used by either the honest prover or the
simulator. No global AIR identity is required on the simulator side. -/
structure AIRProtocol3BoundedComponents
    {M C h : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (H : Finset (ZMod p)) where
  components : Fin air.reducedDegree → Polynomial (AIRProtocolField p e)
  h_component_degree : ∀ j, (components j).natDegree < H.card + h

/-- Canonical enumeration of a DEEP query support. Protocol 2 batches this
distinct support, while the verifier view separately retains the sampled
ordered sequence and any repetitions. -/
noncomputable def airProtocol3DeepSupportQueries
    (Q_F : Finset (AIRProtocolField p e)) :
    Fin (Fintype.card Q_F) → Q_F :=
  (Fintype.equivFin Q_F).symm

/-- Protocol 2 uses three oracle groups: witness columns at `z`, the same
columns at `g * z`, and quotient components at `z ^ d`. -/
def airProtocol3Protocol2Points
    {M d n_F : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    (g : ZMod p)
    (queries : Fin n_F → Q_F) :
    Fin (M + (M + d)) → Fin n_F → GaloisField p e :=
  Fin.addCases
    (fun _ j => (queries j).1)
    (Fin.addCases
      (fun _ j => algebraMap (ZMod p) (GaloisField p e) g * (queries j).1)
      (fun _ j => (queries j).1 ^ d))

/-- Claimed values paired with the three per-oracle point families. -/
def airProtocol3Protocol2Values
    {M d n_F : ℕ}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (transcript :
      AIRLayerTwoQueryTranscript (AIRProtocolField p e) M d Q_F Q_D)
    (queries : Fin n_F → Q_F) :
    Fin (M + (M + d)) → Fin n_F → GaloisField p e :=
  Fin.addCases
    (fun i j => (transcript.deep_values (queries j)).witness_values i)
    (Fin.addCases
      (fun i j => (transcript.deep_values (queries j)).shifted_witness_values i)
      (fun k j => (transcript.deep_values (queries j)).quotient_values k))

/-- Extension-field polynomial oracles committed by the AIR execution and
passed to Protocol 2. -/
def airProtocol3Protocol2Oracles
    {M d : ℕ}
    (w : Fin M → Polynomial (ZMod p))
    (components : Fin d → Polynomial (AIRProtocolField p e)) :
    Fin (M + (M + d)) → Polynomial (GaloisField p e) :=
  Fin.addCases
    (fun i => (w i).map (algebraMap (ZMod p) (GaloisField p e)))
    (Fin.addCases
      (fun i => (w i).map (algebraMap (ZMod p) (GaloisField p e)))
      components)

/-- The queried AIR transcript determined directly by retained witness and
quotient-component polynomials. -/
def airProtocol3TranscriptOfOracles
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (components : Fin air.reducedDegree → Polynomial (AIRProtocolField p e))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    AIRLayerTwoQueryTranscript
      (AIRProtocolField p e) M air.reducedDegree Q_F Q_D :=
  { deep_values := fun z =>
      { witness_values := witnessEvalAt (K := AIRProtocolField p e) w z.1
        shifted_witness_values :=
          shiftedWitnessEvalAt (K := AIRProtocolField p e) g w z.1
        quotient_values := fun j => (components j).eval (z.1 ^ air.reducedDegree) }
    fri_values := fun x =>
      { witness_values := witnessEvalAt (K := AIRProtocolField p e) w
          (embedBasePoint (K := AIRProtocolField p e) x.1)
        quotient_values := fun j => (components j).eval
          (embedBasePoint (K := AIRProtocolField p e) x.1) } }

/-- Transporting the semantic Layer 2 map along an equality of query supports
agrees with the direct oracle transcript on the transported support. -/
lemma airProtocol3_cast_layerTwoQueryTranscriptMap
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (H : Finset (ZMod p)) (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (AIRProtocolField p e))
    (qw : AIRQuotientWitness (K := AIRProtocolField p e) air H g w challenges)
    (Q Q' : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (hQ : Q = Q') :
    hQ ▸ layerTwoQueryTranscriptMap air H g w challenges qw Q Q_D =
      airProtocol3TranscriptOfOracles air g w qw.components Q' Q_D := by
  subst hQ
  rfl

/-- The three claimed opening families are evaluations of their corresponding
extension-field oracle polynomials at the correct points. -/
lemma airProtocol3Protocol2Oracles_eval_points
    {M C n_F : ℕ}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (components : Fin air.reducedDegree → Polynomial (AIRProtocolField p e))
    (queries : Fin n_F → Q_F)
    (i : Fin (M + (M + air.reducedDegree))) (j : Fin n_F) :
    (airProtocol3Protocol2Oracles (p := p) (e := e) w components i).eval
        (airProtocol3Protocol2Points (p := p) (e := e) (M := M)
          (d := air.reducedDegree)
          g queries i j) =
      airProtocol3Protocol2Values
        (airProtocol3TranscriptOfOracles air g w components Q_F Q_D)
        queries i j := by
  refine Fin.addCases ?_ (fun k => Fin.addCases ?_ ?_ k) i
  · intro k
    simp [airProtocol3Protocol2Oracles, airProtocol3Protocol2Points,
      airProtocol3Protocol2Values, witnessEvalAt,
      airProtocol3TranscriptOfOracles, aeval_def]
  · intro k
    simp [airProtocol3Protocol2Oracles, airProtocol3Protocol2Points,
      airProtocol3Protocol2Values, airProtocol3TranscriptOfOracles,
      shiftedWitnessEvalAt, witnessEvalAt, embedBasePoint, Polynomial.eval_map]
  · intro k
    simp [airProtocol3Protocol2Oracles, airProtocol3Protocol2Points,
      airProtocol3Protocol2Values, airProtocol3TranscriptOfOracles]

/-- Construct Protocol 2 DEEP quotients from the actual AIR polynomials and
their actual openings. -/
noncomputable def airProtocol3Protocol2Data
    {M C n_F : ℕ}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (components : Fin air.reducedDegree → Polynomial (AIRProtocolField p e))
    (queries : Fin n_F → Q_F) :
    Protocol2OracleDeepQuotientData
      (p := p) (e := e)
      (airProtocol3Protocol2Points (p := p) (e := e) (M := M)
        (d := air.reducedDegree) g queries)
      (airProtocol3Protocol2Values
        (airProtocol3TranscriptOfOracles air g w components Q_F Q_D) queries)
      (airProtocol3Protocol2Oracles (p := p) (e := e) w components) :=
  protocol2OracleDeepQuotientDataOfValues
    (p := p) (e := e)
    (airProtocol3Protocol2Points (p := p) (e := e) (M := M)
      (d := air.reducedDegree) g queries)
    (airProtocol3Protocol2Values
      (airProtocol3TranscriptOfOracles air g w components Q_F Q_D) queries)
    (airProtocol3Protocol2Oracles (p := p) (e := e) w components)
    (airProtocol3Protocol2Oracles_eval_points
      (p := p) (e := e) air g w components queries)

/-- The Protocol 2 degree hypotheses follow from the actual witness and
quotient-component bounds. -/
lemma airProtocol3Protocol2Oracles_degree
    {M d h : ℕ}
    {w : Fin M → Polynomial (ZMod p)}
    {components : Fin d → Polynomial (AIRProtocolField p e)}
    (H : Finset (ZMod p))
    (h_w : ∀ i, (w i).natDegree < H.card + h)
    (h_components : ∀ j, (components j).natDegree < H.card + h) :
    ∀ i, (airProtocol3Protocol2Oracles (p := p) (e := e) w components i).natDegree <
      H.card + h := by
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => Fin.addCases (fun j => ?_) (fun j => ?_) k) i
  · simp only [airProtocol3Protocol2Oracles, Fin.addCases_left]
    exact lt_of_le_of_lt Polynomial.natDegree_map_le (h_w k)
  · simp only [airProtocol3Protocol2Oracles, Fin.addCases_right, Fin.addCases_left]
    exact lt_of_le_of_lt Polynomial.natDegree_map_le (h_w j)
  · simpa [airProtocol3Protocol2Oracles] using h_components j

/-- Equality of the actual AIR Layer 2 transcript implies agreement of every
actual Protocol 2 oracle at each FRI point. -/
lemma airProtocol3Protocol2Oracles_eval_eq_of_transcript_eq
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    {w w' : Fin M → Polynomial (ZMod p)}
    {components components' :
      Fin air.reducedDegree → Polynomial (AIRProtocolField p e)}
    (h_transcript :
      airProtocol3TranscriptOfOracles air g w components Q_F Q_D =
        airProtocol3TranscriptOfOracles air g w' components' Q_F Q_D) :
    ∀ i, ∀ x : Q_D,
      (airProtocol3Protocol2Oracles (p := p) (e := e) w components i).eval
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (airProtocol3Protocol2Oracles (p := p) (e := e) w' components' i).eval
          (algebraMap (ZMod p) (GaloisField p e) x.1) := by
  intro i x
  refine Fin.addCases ?_ (fun k => Fin.addCases ?_ ?_ k) i
  · intro k
    have h := congrArg
      (fun transcript => (transcript.fri_values x).witness_values k) h_transcript
    simpa [airProtocol3Protocol2Oracles, airProtocol3TranscriptOfOracles,
      witnessEvalAt, embedBasePoint, Polynomial.eval_map, aeval_def] using h
  · intro k
    have h := congrArg
      (fun transcript => (transcript.fri_values x).witness_values k) h_transcript
    simpa [airProtocol3Protocol2Oracles, airProtocol3TranscriptOfOracles,
      witnessEvalAt, embedBasePoint, Polynomial.eval_map, aeval_def] using h
  · intro k
    have h := congrArg
      (fun transcript => (transcript.fri_values x).quotient_values k) h_transcript
    simpa [airProtocol3Protocol2Oracles, airProtocol3TranscriptOfOracles,
      embedBasePoint] using h

/-- Translating a randomizer by the `Qbar` correction makes the actual masked
witness polynomials agree on the complete reconstruction environment. -/
lemma airProtocol3MaskedWitness_qbar_eval_eq
    {M h : ℕ}
    {H : Finset (ZMod p)}
    {Qbar : Finset (AIRProtocolField p e)}
    {w w' : Fin M → Polynomial (ZMod p)}
    {delta : Fin M → PolynomialsDegreeLt p h}
    (h_delta : ∀ i, ∀ z : Qbar,
      (vanishingPoly H).eval₂
            (algebraMap (ZMod p) (AIRProtocolField p e)) z.1 *
          (delta i).val.eval₂
            (algebraMap (ZMod p) (AIRProtocolField p e)) z.1 =
        (w i).eval₂ (algebraMap (ZMod p) (AIRProtocolField p e)) z.1 -
          (w' i).eval₂ (algebraMap (ZMod p) (AIRProtocolField p e)) z.1)
    (r : AIRProtocol3RandomizerState (p := p) M h) :
    (fun z : Qbar => witnessEvalAt (K := AIRProtocolField p e)
      (airProtocol3MaskedWitness H w r) z.1) =
      (fun z : Qbar => witnessEvalAt (K := AIRProtocolField p e)
        (airProtocol3MaskedWitness H w'
          (qbarRandomizerTranslation (M := M) (h := h) delta r)) z.1) := by
  funext z i
  have hdi := h_delta i z
  simp [airProtocol3MaskedWitness, qbarRandomizerTranslation,
    PolynomialsDegreeLt.add, witnessEvalAt, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, mul_add] at hdi ⊢
  rw [hdi]
  ring

/-- The reconstruction theorem turns equality on `Qbar` into equality of the
actual witness and quotient opening transcript. -/
lemma AIRPaperProtocol3Setup.layerTwoTranscript_eq_of_qbar_eval_eq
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
    {w w' : Fin M → Polynomial (ZMod p)}
    (challenges : AIRChallenges (AIRProtocolField p e))
    (qw : AIRQuotientWitness (K := AIRProtocolField p e) air H g w challenges)
    (qw' : AIRQuotientWitness (K := AIRProtocolField p e) air H g w' challenges)
    (h_eval :
      (fun z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
          setup.environment).Qbar =>
        witnessEvalAt (K := AIRProtocolField p e) w z.1) =
      (fun z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
          setup.environment).Qbar =>
        witnessEvalAt (K := AIRProtocolField p e) w' z.1)) :
    layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D =
      layerTwoQueryTranscriptMap air H g w' challenges qw' Q_F Q_D := by
  let data := AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
    setup.environment
  have h_w := reconstructLayerTwoTranscriptFromQbar_correct
    (K := AIRProtocolField p e) air H g w challenges qw
    (liftedProtocolQueries (p := p) (e := e) (AIRProtocolField p e) Q_F)
    Q_D data
  have h_w' := reconstructLayerTwoTranscriptFromQbar_correct
    (K := AIRProtocolField p e) air H g w' challenges qw'
    (liftedProtocolQueries (p := p) (e := e) (AIRProtocolField p e) Q_F)
    Q_D data
  have h_reconstruct := congrArg
    (reconstructLayerTwoTranscriptFromQbar
      (K := AIRProtocolField p e) air H g challenges
      (liftedProtocolQueries (p := p) (e := e) (AIRProtocolField p e) Q_F)
      Q_D data) h_eval
  have h_lifted := h_w.symm.trans (h_reconstruct.trans h_w')
  have h_queries := liftedProtocolQueries_self (p := p) (e := e) Q_F
  rw [h_queries] at h_lifted
  exact h_lifted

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

/-- Project the retained Protocol 2 mask and component polynomials through the
ordered FRI query sequence. -/
def airProtocol3Protocol2QueryView
    {D Q_D : Finset (ZMod p)} {n_D : ℕ}
    (queries : Fin n_D → Q_D)
    (transcript : Protocol2FRIView p e Q_D)
    (h_QD_subset_D : Q_D ⊆ D)
    (schedule : AIRProtocol3FRISchedule p e traceSize D)
    (challenges : AIRProtocol3FRIChallenges p e schedule.rounds) :
    AIRProtocol3Protocol2View p e n_D :=
  let challengeList := List.ofFn challenges.values
  let firstRound := transcript.h0 +
    Polynomial.C (challenges.values ⟨0, schedule.h_rounds_pos⟩) * transcript.h1
  let rounds := airProtocol3FRIRoundPolynomials
    transcript schedule.h_rounds_pos challenges
  { fri_commit_phase :=
      { folding_challenges := challengeList
        round_oracles := rounds.map fun _ => ()
        round_domains := List.ofFn fun i : Fin schedule.rounds =>
          schedule.domains i
        final_polynomial := rounds.getLastD 0
        terminal_degree_bound := 1 }
    query_values :=
      { mask_evals := fun j => transcript.mask_evals (queries j)
        component_evals := fun j i =>
          if i = 0 then transcript.h0.eval
            (algebraMap (ZMod p) (GaloisField p e) (queries j).1)
          else transcript.h1.eval
            (algebraMap (ZMod p) (GaloisField p e) (queries j).1)
        first_round_evals := fun j => firstRound.eval
          (algebraMap (ZMod p) (GaloisField p e) (queries j).1)
        fold_query_path := fun j => airProtocol3FRIQueryPath schedule firstRound
          (algebraMap (ZMod p) (GaloisField p e) (queries j).1) 0
          (schedule.initial_mem
            ⟨(queries j).1, h_QD_subset_D (queries j).2⟩)
          challengeList.tail (by
            dsimp only [challengeList]
            simp only [Nat.zero_add]
            rw [List.length_tail, List.length_ofFn]
            exact Nat.pred_lt (Nat.ne_of_gt schedule.h_rounds_pos)) } }

/-- A scheduled FRI view built from bounded initial components terminates at
the schedule's advertised low-degree bound. -/
lemma airProtocol3Protocol2QueryView_final_degree
    {D Q_D : Finset (ZMod p)} {n_D : ℕ}
    (queries : Fin n_D → Q_D)
    (transcript : Protocol2FRIView p e Q_D)
    (h_QD_subset_D : Q_D ⊆ D)
    (schedule : AIRProtocol3FRISchedule p e traceSize D)
    (challenges : AIRProtocol3FRIChallenges p e schedule.rounds)
    (h_h0 : transcript.h0.natDegree < traceSize)
    (h_h1 : transcript.h1.natDegree < traceSize) :
    ((airProtocol3Protocol2QueryView queries transcript h_QD_subset_D schedule
      challenges).fri_commit_phase.final_polynomial).natDegree < 1 := by
  exact schedule.h_terminal transcript challenges h_h0 h_h1

/-- The exact-budget correction polynomial supplied by the paper's full safe
query domains. -/
noncomputable def AIRPaperProtocol3Setup.correctionInterpolable
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup :
      AIRPaperProtocol3Setup
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F Q_D) :
    QbarWitnessCorrectionInterpolable
      (K := AIRProtocolField p e) (p := p) H
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
        setup.environment).Qbar
      (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D) := by
  let env := setup.environment
  let exclusion := AIREnvelopeTraceExclusion.ofFullQueryDomains
    (p := p) (e := e)
    setup.querySetup.h_QF_subset_safe setup.querySetup.h_QD_subset_safe
  let avoidance := env.splitting.qbar_trace_avoidance_of_envelopeTraceAvoidance
    (H := H) (AIREnvelopeTraceAvoidance.ofTraceExclusion exclusion)
  exact
    (qbarBaseFieldEnvelopeVanishingInverseCertificate
      (p := p) (e := e) env setup.querySetup.h_nF setup.querySetup.h_nD
      (airLayerTwoMaskingBudget_le (p := p) (e := e) air n_F n_D)
      avoidance).to_correctionInterpolable

/-- The counting-uniform product source for every randomized witness column. -/
noncomputable def airProtocol3RandomizerMeasure
    (M h : ℕ) : Measure (AIRProtocol3RandomizerState (p := p) M h) :=
  Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h)

/-- Binding after a measure-preserving source equivalence is the same as
binding after precomposing the continuation by that equivalence. -/
lemma measure_bind_comp_equiv_of_map_eq
    {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β]
    (μ : Measure α)
    (T : α ≃ α)
    (h_map : Measure.map T μ = μ)
    (f : α → Measure β) :
    μ.bind f = μ.bind (fun x => f (T x)) := by
  calc
    μ.bind f = (Measure.map T μ).bind f := by rw [h_map]
    _ = μ.bind (fun x => f (T x)) := by
      unfold Measure.bind
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl

/-- Independent discrete sampling stages commute. This is the measure form of
sampling honest-verifier coins early in the simulator while retaining their
protocol order in the honest execution. -/
lemma measure_bind_bind_comm_of_sfinite
    {α β γ : Type*}
    [Countable α] [Countable β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν]
    (f : α → β → Measure γ) :
    μ.bind (fun a => ν.bind (f a)) =
      ν.bind (fun b => μ.bind (fun a => f a b)) := by
  ext s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  simp_rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  exact MeasureTheory.lintegral_lintegral_swap
    (μ := μ) (ν := ν) Measurable.of_discrete.aemeasurable

/-- Binding after a discrete pushforward is binding the source after
precomposing the continuation with the pushforward map. -/
lemma measure_map_bind_eq_bind_comp
    {α β γ : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ]
    (μ : Measure α) (f : α → β) (g : β → Measure γ) :
    (Measure.map f μ).bind g = μ.bind (fun x => g (f x)) := by
  unfold Measure.bind
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Reconstruct a protocol-field AIR transcript from its `Qbar` witness-value
oracle. -/
noncomputable def AIRPaperProtocol3Setup.reconstructedProtocolFieldTranscript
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
    (oracle :
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
        setup.environment).Qbar → WitnessValueVector (AIRProtocolField p e) M) :
    AIRLayerTwoQueryTranscript
      (AIRProtocolField p e) M air.reducedDegree Q_F Q_D :=
  (liftedProtocolQueries_self (p := p) (e := e) Q_F) ▸
    reconstructLayerTwoTranscriptFromQbar
      (K := AIRProtocolField p e) air H g challenges
      (liftedProtocolQueries (p := p) (e := e) (AIRProtocolField p e) Q_F)
      Q_D
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
        setup.environment)
      oracle

/-- Query locations at which the simulator must realize quotient-component
values. The two summands distinguish DEEP targets `z^d` from in-domain FRI
targets. -/
abbrev AIRProtocol3ComponentQueryIndex
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :=
  Sum Q_F Q_D

/-- Field point attached to one quotient-component query index. -/
def airProtocol3ComponentQueryPoint
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)} :
    AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D →
      AIRProtocolField p e
  | Sum.inl z => z.1 ^ air.reducedDegree
  | Sum.inr x => embedBasePoint (K := AIRProtocolField p e) x.1

/-- Requested value of one quotient component at a simulator query index. -/
def airProtocol3ComponentQueryValue
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (transcript : AIRLayerTwoQueryTranscript
      (AIRProtocolField p e) M air.reducedDegree Q_F Q_D)
    (j : Fin air.reducedDegree) :
    AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D →
      AIRProtocolField p e
  | Sum.inl z => (transcript.deep_values z).quotient_values j
  | Sum.inr x => (transcript.fri_values x).quotient_values j

/-- Distinct field locations at which quotient-component values are needed. -/
def airProtocol3ComponentQuerySupport
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)} : Finset (AIRProtocolField p e) :=
  (Finset.univ : Finset (AIRProtocol3ComponentQueryIndex
    (p := p) (e := e) Q_F Q_D)).image
      (airProtocol3ComponentQueryPoint air)

/-- One requested value at a distinct component location. Consistency ensures
that the chosen representative is immaterial whenever locations collide. -/
noncomputable def airProtocol3ComponentValueAtPoint
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (transcript : AIRLayerTwoQueryTranscript
      (AIRProtocolField p e) M air.reducedDegree Q_F Q_D)
    (j : Fin air.reducedDegree)
    (x : AIRProtocolField p e) : AIRProtocolField p e :=
  if h : ∃ i : AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D,
      airProtocol3ComponentQueryPoint air i = x then
    airProtocol3ComponentQueryValue transcript j (Classical.choose h)
  else 0

/-- Lagrange interpolation of the reconstructed quotient-component claims. -/
noncomputable def airProtocol3InterpolatedComponents
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (transcript : AIRLayerTwoQueryTranscript
      (AIRProtocolField p e) M air.reducedDegree Q_F Q_D) :
    Fin air.reducedDegree → Polynomial (AIRProtocolField p e) :=
  fun j => Lagrange.interpolate
    (airProtocol3ComponentQuerySupport
      (Q_F := Q_F) (Q_D := Q_D) air)
    id (airProtocol3ComponentValueAtPoint transcript j)

/-- The simulator interpolant realizes every reconstructed component claim. -/
lemma airProtocol3InterpolatedComponents_eval
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (transcript : AIRLayerTwoQueryTranscript
      (AIRProtocolField p e) M air.reducedDegree Q_F Q_D)
    (j : Fin air.reducedDegree)
    (h_consistent : ∀ i i',
      airProtocol3ComponentQueryPoint air i =
        airProtocol3ComponentQueryPoint air i' →
      airProtocol3ComponentQueryValue transcript j i =
        airProtocol3ComponentQueryValue transcript j i')
    (i : AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D) :
    (airProtocol3InterpolatedComponents air transcript j).eval
        (airProtocol3ComponentQueryPoint air i) =
      airProtocol3ComponentQueryValue transcript j i := by
  rw [airProtocol3InterpolatedComponents]
  calc
    _ = airProtocol3ComponentValueAtPoint transcript j
        (airProtocol3ComponentQueryPoint air i) := by
      exact Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    _ = airProtocol3ComponentQueryValue transcript j i := by
      unfold airProtocol3ComponentValueAtPoint
      let hx : ∃ i' : AIRProtocol3ComponentQueryIndex
          (p := p) (e := e) Q_F Q_D,
          airProtocol3ComponentQueryPoint air i' =
            airProtocol3ComponentQueryPoint air i := ⟨i, rfl⟩
      rw [dif_pos hx]
      exact h_consistent (Classical.choose hx) i (Classical.choose_spec hx)

/-- The simulator interpolants fit the Protocol 2 degree budget whenever the
number of distinct component query locations fits that budget. -/
lemma airProtocol3InterpolatedComponents_natDegree_lt
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    {H : Finset (ZMod p)}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (transcript : AIRLayerTwoQueryTranscript
      (AIRProtocolField p e) M air.reducedDegree Q_F Q_D)
    (h_capacity : Fintype.card
        (AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D) <
      H.card + h)
    (j : Fin air.reducedDegree) :
    (airProtocol3InterpolatedComponents air transcript j).natDegree <
      H.card + h := by
  let component := airProtocol3InterpolatedComponents air transcript j
  by_cases h_component : component = 0
  · simp [component, h_component, Nat.zero_lt_of_lt h_capacity]
  · rw [Polynomial.natDegree_lt_iff_degree_lt h_component]
    refine (Lagrange.degree_interpolate_lt _ Function.injective_id.injOn).trans_le ?_
    exact WithBot.coe_le_coe.mpr <| (Finset.card_image_le.trans <|
      Nat.le_of_lt h_capacity)

/-- Honest quotient construction is required only for masked versions of the
given valid witness. -/
abbrev AIRProtocol3HonestQuotientProvider
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p)) :=
  (r : AIRProtocol3RandomizerState (p := p) M
    (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D)) →
  (challenges : AIRChallenges (AIRProtocolField p e)) →
    AIRProtocol3QuotientOracleWitness
      (p := p) (e := e)
      (h := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
      air H g (airProtocol3MaskedWitness H w r) challenges

/-- Simulator output for one randomizer and challenge. Its components need
only be bounded and realize the transcript reconstructed from public `Qbar`
state; they need not satisfy the AIR globally. -/
structure AIRProtocol3SimulatorOracleState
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
    (r : AIRProtocol3RandomizerState (p := p) M
      (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D))
    (challenges : AIRChallenges (AIRProtocolField p e)) where
  componentData : AIRProtocol3BoundedComponents
    (p := p) (e := e)
    (h := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D) air H
  h_deep_reconstructs : ∀ z j,
    (componentData.components j).eval (z.1 ^ air.reducedDegree) =
      ((setup.reconstructedProtocolFieldTranscript challenges
        (qbarRandomizedWitnessOracle H
          (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
            setup.environment).Qbar
          (fun _ => 0) r)).deep_values z).quotient_values j
  h_fri_reconstructs : ∀ x j,
    (componentData.components j).eval
        (embedBasePoint (K := AIRProtocolField p e) x.1) =
      ((setup.reconstructedProtocolFieldTranscript challenges
        (qbarRandomizedWitnessOracle H
          (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
            setup.environment).Qbar
          (fun _ => 0) r)).fri_values x).quotient_values j

/-- Construct the simulator's bounded quotient-component polynomials by
interpolating once at each distinct requested field location. -/
noncomputable def airProtocol3SimulatorBoundedComponentsOfInterpolation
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
    (h_capacity : Fintype.card
        (AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D) <
      H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (r : AIRProtocol3RandomizerState (p := p) M
      (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D))
    (challenges : AIRChallenges (AIRProtocolField p e)) :
    AIRProtocol3BoundedComponents
      (p := p) (e := e)
      (h := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
      air H := by
  let oracle := qbarRandomizedWitnessOracle H
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
      setup.environment).Qbar
    (fun _ => 0) r
  let transcript := setup.reconstructedProtocolFieldTranscript challenges oracle
  let components := airProtocol3InterpolatedComponents air transcript
  exact
    { components := components
      h_component_degree := fun j =>
        airProtocol3InterpolatedComponents_natDegree_lt
          (h := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
          air transcript h_capacity j }

/-- Package the interpolants with reconstruction proofs when the reconstructed
claims agree at colliding component locations. -/
noncomputable def airProtocol3SimulatorOracleStateOfInterpolation
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D)
      air H D g Q_F Q_D)
    (h_capacity : Fintype.card
        (AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D) <
      H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (r : AIRProtocol3RandomizerState (p := p) M
      (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D))
    (challenges : AIRChallenges (AIRProtocolField p e))
    (h_consistent : ∀ j i i',
      airProtocol3ComponentQueryPoint air i =
        airProtocol3ComponentQueryPoint air i' →
      airProtocol3ComponentQueryValue
          (setup.reconstructedProtocolFieldTranscript challenges
            (qbarRandomizedWitnessOracle H
              (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                setup.environment).Qbar (fun _ => 0) r)) j i =
        airProtocol3ComponentQueryValue
          (setup.reconstructedProtocolFieldTranscript challenges
            (qbarRandomizedWitnessOracle H
              (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                setup.environment).Qbar (fun _ => 0) r)) j i') :
    AIRProtocol3SimulatorOracleState setup r challenges := by
  let componentData := airProtocol3SimulatorBoundedComponentsOfInterpolation
    setup h_capacity r challenges
  refine
    { componentData := componentData
      h_deep_reconstructs := ?_
      h_fri_reconstructs := ?_ }
  · intro z j
    exact airProtocol3InterpolatedComponents_eval air _ j (h_consistent j)
      (Sum.inl z)
  · intro x j
    exact airProtocol3InterpolatedComponents_eval air _ j (h_consistent j)
      (Sum.inr x)


/-- Continue Protocol 3 from one retained oracle state and one bounded
component constructor. -/
noncomputable def airProtocol3FullViewContinuation
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (h_QD_subset_D : Q_D ⊆ D)
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    (w : Fin M → Polynomial (ZMod p))
    (componentProvider : AIRChallenges (AIRProtocolField p e) →
      AIRProtocol3BoundedComponents
        (p := p) (e := e)
        (h := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
        air H) :
    Measure (AIRProtocol3FullVerifierView
      p e M air.reducedDegree n_F n_D Q_F Q_D) :=
  airChallengeMeasure.bind fun challenges =>
    let componentData := componentProvider challenges
    let transcript := airProtocol3TranscriptOfOracles
      air g w componentData.components Q_F Q_D
    deepQueryMeasure.bind fun deepQueries =>
      (extensionMaskPolynomialSourceProbabilityMeasure
          (p := p) (e := e)
          (H.card + AIRProtocol3Protocol2Budget
            (p := p) (e := e) air n_F n_D - 1)).bind fun mask =>
        protocol2LambdaMeasure.bind fun lambda =>
          let protocol2Data := airProtocol3Protocol2Data
            (p := p) (e := e) (Q_D := Q_D)
            air g w componentData.components
              (airProtocol3DeepSupportQueries Q_F)
          let protocol2Transcript := protocol2FRITranscriptMap
            (p := p) (e := e)
            (hdeg := AIRProtocol3Protocol2Budget
              (p := p) (e := e) air n_F n_D) Q_D decomp
            (paperMaskBatchTranscriptMap
              (p := p) (e := e) (H := H)
              (hdeg := AIRProtocol3Protocol2Budget
                (p := p) (e := e) air n_F n_D)
              Q_D
              (protocol2OracleDeepQuotientBatchPart
                (p := p) (e := e) lambda protocol2Data) mask)
          friFoldingChallengeMeasure.bind fun friChallenges =>
            Measure.map
              (fun friQueries =>
                { commitments :=
                    { witness_oracles := fun _ => ()
                      quotient_oracles := fun _ => ()
                      mask_oracle := ()
                      protocol2_component_oracles := fun _ => () }
                  verifier_coins :=
                    { air_challenges := challenges
                      deep_queries := deepQueries
                      protocol2_lambda := lambda
                      fri_queries := friQueries }
                  query_and_quotient_values :=
                    airProtocol3QueryOpenings transcript deepQueries friQueries
                  protocol2_transcript :=
                    airProtocol3Protocol2QueryView
                      friQueries protocol2Transcript h_QD_subset_D friSchedule
                      friChallenges })
              friQueryMeasure

/-- Equal AIR transcripts and bounded actual oracles give equal continuations
after Protocol 2 decoupling. -/
lemma airProtocol3FullViewContinuation_eq_of_transcript_eq
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    [SFinite protocol2LambdaMeasure]
    (h_QD_subset_D : Q_D ⊆ D)
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    (w w' : Fin M → Polynomial (ZMod p))
    (components components' : AIRChallenges (AIRProtocolField p e) →
      AIRProtocol3BoundedComponents
        (p := p) (e := e)
        (h := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
        air H)
    (h_transcript : ∀ challenges,
      airProtocol3TranscriptOfOracles
          air g w (components challenges).components Q_F Q_D =
        airProtocol3TranscriptOfOracles
          air g w' (components' challenges).components Q_F Q_D)
    (h_degree : ∀ i, (w i).natDegree <
      H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_degree' : ∀ i, (w' i).natDegree <
      H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_budget_pos :
      2 ≤ H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_qd_disjoint : ∀ (x : Q_D)
        (i : Fin (M + (M + air.reducedDegree)))
        (j : Fin (Fintype.card Q_F)),
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠
        airProtocol3Protocol2Points
          (p := p) (e := e) (M := M) (d := air.reducedDegree)
          g (airProtocol3DeepSupportQueries Q_F) i j) :
    airProtocol3FullViewContinuation (g := g) airChallengeMeasure deepQueryMeasure
        protocol2LambdaMeasure h_QD_subset_D friSchedule friFoldingChallengeMeasure
        friQueryMeasure decomp w components =
      airProtocol3FullViewContinuation (g := g) airChallengeMeasure deepQueryMeasure
        protocol2LambdaMeasure h_QD_subset_D friSchedule friFoldingChallengeMeasure
        friQueryMeasure decomp w' components' := by
  classical
  unfold airProtocol3FullViewContinuation
  apply Measure.bind_congr_right
  filter_upwards [] with challenges
  have h_view := h_transcript challenges
  apply Measure.bind_congr_right
  filter_upwards [] with deepQueries
  let supportQueries := airProtocol3DeepSupportQueries Q_F
  let maskMeasure := extensionMaskPolynomialSourceProbabilityMeasure
    (p := p) (e := e)
    (H.card + AIRProtocol3Protocol2Budget
      (p := p) (e := e) air n_F n_D - 1)
  rw [measure_bind_bind_comm_of_sfinite maskMeasure protocol2LambdaMeasure]
  rw [measure_bind_bind_comm_of_sfinite maskMeasure protocol2LambdaMeasure]
  apply Measure.bind_congr_right
  filter_upwards [] with lambda
  let data := airProtocol3Protocol2Data
    (p := p) (e := e) (Q_D := Q_D)
    air g w (components challenges).components supportQueries
  let data' : Protocol2OracleDeepQuotientData
      (p := p) (e := e)
      (airProtocol3Protocol2Points
        (p := p) (e := e) (M := M) (d := air.reducedDegree) g supportQueries)
      (airProtocol3Protocol2Values
        (airProtocol3TranscriptOfOracles
          air g w (components challenges).components Q_F Q_D) supportQueries)
      (airProtocol3Protocol2Oracles
        (p := p) (e := e) w' (components' challenges).components) :=
    protocol2OracleDeepQuotientDataOfValues
      (airProtocol3Protocol2Points
        (p := p) (e := e) (M := M) (d := air.reducedDegree) g supportQueries)
      (airProtocol3Protocol2Values
        (airProtocol3TranscriptOfOracles
          air g w (components challenges).components Q_F Q_D) supportQueries)
      (airProtocol3Protocol2Oracles
        (p := p) (e := e) w' (components' challenges).components)
      (by
        intro i j
        rw [h_view]
        exact airProtocol3Protocol2Oracles_eval_points
          (p := p) (e := e) air g w' (components' challenges).components
          supportQueries i j)
  have h_protocol2 := protocol2FRIViewProbabilityMeasure_eq_of_oracle_inputs
    (p := p) (e := e) (H := H)
    (hdeg := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (Q_D := Q_D) lambda data data' decomp
    (airProtocol3Protocol2Oracles_degree
      (p := p) (e := e) H h_degree (components challenges).h_component_degree)
    (airProtocol3Protocol2Oracles_degree
      (p := p) (e := e) H h_degree' (components' challenges).h_component_degree)
    h_budget_pos h_qd_disjoint
    (airProtocol3Protocol2Oracles_eval_eq_of_transcript_eq
      (p := p) (e := e) h_view)
  let standardData' := airProtocol3Protocol2Data
    (p := p) (e := e) (Q_D := Q_D)
    air g w' (components' challenges).components supportQueries
  have h_values := congrArg
    (fun transcript => airProtocol3Protocol2Values transcript supportQueries) h_view
  have h_batch' :
      protocol2OracleDeepQuotientBatchPart (p := p) (e := e) lambda data' =
        protocol2OracleDeepQuotientBatchPart
          (p := p) (e := e) lambda standardData' := by
    simp [data', standardData', airProtocol3Protocol2Data,
      protocol2OracleDeepQuotientDataOfValues, h_values]
    rfl
  have h_protocol2' := h_protocol2.trans
    (congrArg
      (fun batch => protocol2FRIViewProbabilityMeasure
        (p := p) (e := e) (H := H)
        (hdeg := AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
        Q_D batch decomp)
      h_batch')
  let continueProtocol2 : Protocol2FRIView p e Q_D →
      Measure (AIRProtocol3FullVerifierView
        p e M air.reducedDegree n_F n_D Q_F Q_D) :=
    fun protocol2Transcript => friFoldingChallengeMeasure.bind fun friChallenges =>
      Measure.map
        (fun friQueries =>
          { commitments :=
              { witness_oracles := fun _ => ()
                quotient_oracles := fun _ => ()
                mask_oracle := ()
                protocol2_component_oracles := fun _ => () }
            verifier_coins :=
              { air_challenges := challenges
                deep_queries := deepQueries
                protocol2_lambda := lambda
                fri_queries := friQueries }
            query_and_quotient_values := airProtocol3QueryOpenings
              (airProtocol3TranscriptOfOracles
                air g w (components challenges).components Q_F Q_D)
              deepQueries friQueries
            protocol2_transcript :=
              airProtocol3Protocol2QueryView
                friQueries protocol2Transcript h_QD_subset_D friSchedule
                friChallenges })
        friQueryMeasure
  have h_bound := congrArg (fun μ => μ.bind continueProtocol2) h_protocol2'
  change
    (protocol2FRIViewProbabilityMeasure (H := H) Q_D
      (protocol2OracleDeepQuotientBatchPart
        (p := p) (e := e) lambda data) decomp).bind continueProtocol2 =
    (protocol2FRIViewProbabilityMeasure (H := H) Q_D
      (protocol2OracleDeepQuotientBatchPart
        (p := p) (e := e) lambda standardData') decomp).bind
      continueProtocol2 at h_bound
  unfold protocol2FRIViewProbabilityMeasure
    paperMaskBatchTranscriptProbabilityMeasure at h_bound
  simp_rw [measure_map_bind_eq_bind_comp] at h_bound
  simpa only [maskMeasure, data, data', standardData', continueProtocol2, h_view,
    airProtocol3Protocol2Data] using h_bound

/-- Honest full-view law from a valid witness and its challenge-dependent AIR
quotient witnesses. -/
noncomputable def airProtocol3FullHonestViewMeasure
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (h_QD_subset_D : Q_D ⊆ D)
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    (w : Fin M → Polynomial (ZMod p))
    (quotientProvider : AIRProtocol3HonestQuotientProvider
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H g w) :
    Measure (AIRProtocol3FullVerifierView
      p e M air.reducedDegree n_F n_D Q_F Q_D) :=
  (airProtocol3RandomizerMeasure (p := p) M
      (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D)).bind fun r =>
    airProtocol3FullViewContinuation (g := g) airChallengeMeasure deepQueryMeasure
      protocol2LambdaMeasure h_QD_subset_D friSchedule friFoldingChallengeMeasure
      friQueryMeasure decomp
      (airProtocol3MaskedWitness H w r)
      (fun challenges =>
        { components := (quotientProvider r challenges).quotientWitness.components
          h_component_degree :=
            (quotientProvider r challenges).h_component_degree })

/-- Witness-free simulator law from reconstructed public query state and
bounded interpolating component polynomials. -/
noncomputable def airProtocol3FullSimulatorViewMeasure
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g Q_F Q_D)
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    (h_capacity : Fintype.card
        (AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D) <
      H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D) :
    Measure (AIRProtocol3FullVerifierView
      p e M air.reducedDegree n_F n_D Q_F Q_D) :=
  (airProtocol3RandomizerMeasure (p := p) M
      (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D)).bind fun r =>
    airProtocol3FullViewContinuation (g := g) airChallengeMeasure deepQueryMeasure
      protocol2LambdaMeasure setup.querySetup.h_QD_subset_D friSchedule
      friFoldingChallengeMeasure
      friQueryMeasure decomp
      (airProtocol3MaskedWitness H (fun _ => 0) r)
      (fun challenges =>
        airProtocol3SimulatorBoundedComponentsOfInterpolation
          setup h_capacity r challenges)

/-- Fixed-query-set form of the full view equality. The public Theorem 6 entry
point below samples a safe query realization and applies this result in each
fiber. -/
theorem theorem6_protocol3_fixed_query_hvzk
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
    (setup : AIRPaperProtocol3Setup
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g Q_F Q_D)
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (deepQueryMeasure : Measure (Fin n_F → Q_F))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (friQueryMeasure : Measure (Fin n_D → Q_D))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    (_h_protocol2_budget :
      AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D - 1 ≤ H.card)
    (h_capacity : Fintype.card
        (AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D) <
      H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (quotientProvider : AIRProtocol3HonestQuotientProvider
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H g w)
    (h_upper : AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D ≤ H.card)
    (h_honest_degree : ∀
      (r : AIRProtocol3RandomizerState (p := p) M
        (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D))
      (i : Fin M),
      (airProtocol3MaskedWitness H w r i).natDegree <
        H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_simulator_degree : ∀
      (r : AIRProtocol3RandomizerState (p := p) M
        (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D))
      (i : Fin M),
      (airProtocol3MaskedWitness H (fun _ => 0) r i).natDegree <
        H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_budget_pos :
      2 ≤ H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_qd_disjoint : ∀ (x : Q_D)
        (i : Fin (M + (M + air.reducedDegree)))
        (j : Fin (Fintype.card Q_F)),
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠
        airProtocol3Protocol2Points
          (p := p) (e := e) (M := M) (d := air.reducedDegree)
          g (airProtocol3DeepSupportQueries Q_F) i j) :
    airProtocol3FullSimulatorViewMeasure setup airChallengeMeasure
        deepQueryMeasure protocol2LambdaMeasure friSchedule
        friFoldingChallengeMeasure friQueryMeasure
        decomp h_capacity =
      airProtocol3FullHonestViewMeasure airChallengeMeasure deepQueryMeasure
        protocol2LambdaMeasure setup.querySetup.h_QD_subset_D friSchedule
        friFoldingChallengeMeasure friQueryMeasure
        decomp w quotientProvider := by
  let h := AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D
  let source := airProtocol3RandomizerMeasure (p := p) M h
  choose delta h_delta using fun i : Fin M =>
    setup.correctionInterpolable (w i) 0
  let T := qbarRandomizerTranslation (M := M) (h := h) delta
  have h_map : Measure.map T source = source :=
    qbarRandomizerTranslation_map_pi_uniformPolynomialMeasure delta
  have h_regime : h ≤ H.card ∧
      2 ≤ H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D :=
    ⟨h_upper, h_budget_pos⟩
  unfold airProtocol3FullSimulatorViewMeasure airProtocol3FullHonestViewMeasure
  change source.bind _ = source.bind _
  calc
    source.bind (fun r =>
        airProtocol3FullViewContinuation (g := g) airChallengeMeasure deepQueryMeasure
          protocol2LambdaMeasure setup.querySetup.h_QD_subset_D friSchedule
          friFoldingChallengeMeasure
          friQueryMeasure decomp
          (airProtocol3MaskedWitness H (fun _ => 0) r)
          (fun challenges =>
            airProtocol3SimulatorBoundedComponentsOfInterpolation
              setup h_capacity r challenges)) =
      source.bind (fun r =>
        airProtocol3FullViewContinuation (g := g) airChallengeMeasure deepQueryMeasure
          protocol2LambdaMeasure setup.querySetup.h_QD_subset_D friSchedule
          friFoldingChallengeMeasure
          friQueryMeasure decomp
          (airProtocol3MaskedWitness H (fun _ => 0) (T r))
          (fun challenges =>
            airProtocol3SimulatorBoundedComponentsOfInterpolation
              setup h_capacity (T r) challenges)) :=
      measure_bind_comp_equiv_of_map_eq source T h_map _
    _ = source.bind (fun r =>
        airProtocol3FullViewContinuation (g := g) airChallengeMeasure deepQueryMeasure
          protocol2LambdaMeasure setup.querySetup.h_QD_subset_D friSchedule
          friFoldingChallengeMeasure
          friQueryMeasure decomp
          (airProtocol3MaskedWitness H w r)
          (fun challenges =>
            { components := (quotientProvider r challenges).quotientWitness.components
              h_component_degree :=
                (quotientProvider r challenges).h_component_degree })) := by
      apply Measure.bind_congr_right
      filter_upwards [] with r
      symm
      apply airProtocol3FullViewContinuation_eq_of_transcript_eq
        (p := p) (e := e) airChallengeMeasure deepQueryMeasure
        protocol2LambdaMeasure setup.querySetup.h_QD_subset_D friSchedule
        friFoldingChallengeMeasure
        friQueryMeasure decomp
        (airProtocol3MaskedWitness H w r)
        (airProtocol3MaskedWitness H (fun _ => 0) (T r))
        (fun challenges =>
          { components := (quotientProvider r challenges).quotientWitness.components
            h_component_degree :=
              (quotientProvider r challenges).h_component_degree })
        (fun challenges =>
          airProtocol3SimulatorBoundedComponentsOfInterpolation
            setup h_capacity (T r) challenges)
      · intro challenges
        let honestQw := (quotientProvider r challenges).quotientWitness
        have h_honest := reconstructLayerTwoTranscriptFromQbar_correct
          (K := AIRProtocolField p e) air H g
          (airProtocol3MaskedWitness H w r) challenges honestQw
          (liftedProtocolQueries (p := p) (e := e) (AIRProtocolField p e) Q_F)
          Q_D
          (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
            setup.environment)
        have h_qbar := airProtocol3MaskedWitness_qbar_eval_eq
          (p := p) (e := e) h_delta r
        have h_reconstruct := congrArg
          (setup.reconstructedProtocolFieldTranscript challenges) h_qbar
        have h_honest' :
            setup.reconstructedProtocolFieldTranscript challenges
                (fun z => witnessEvalAt (K := AIRProtocolField p e)
                  (airProtocol3MaskedWitness H w r) z.1) =
              airProtocol3TranscriptOfOracles air g
                (airProtocol3MaskedWitness H w r) honestQw.components Q_F Q_D := by
          let h_queries := liftedProtocolQueries_self (p := p) (e := e) Q_F
          have h_cast := congrArg
            (fun transcript => h_queries ▸ transcript) h_honest
          exact h_cast.trans
            (airProtocol3_cast_layerTwoQueryTranscriptMap
              (p := p) (e := e) air H g (airProtocol3MaskedWitness H w r)
              challenges honestQw
              (liftedProtocolQueries
                (p := p) (e := e) (AIRProtocolField p e) Q_F)
              Q_F Q_D h_queries)
        have h_zero_oracle :
            qbarRandomizedWitnessOracle H
                (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                  setup.environment).Qbar
                (fun _ => 0) (T r) =
              (fun z => witnessEvalAt (K := AIRProtocolField p e)
                (airProtocol3MaskedWitness H (fun _ => 0) (T r)) z.1) := by
          funext z i
          simp [qbarRandomizedWitnessOracle, airProtocol3MaskedWitness,
            witnessEvalAt]
        have h_target := h_honest'.symm.trans h_reconstruct
        have h_target_oracle :
            airProtocol3TranscriptOfOracles air g
                (airProtocol3MaskedWitness H w r) honestQw.components Q_F Q_D =
              setup.reconstructedProtocolFieldTranscript challenges
                (qbarRandomizedWitnessOracle H
                  (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                    setup.environment).Qbar (fun _ => 0) (T r)) := by
          rw [h_zero_oracle]
          exact h_target
        have h_consistent : ∀ j i i',
            airProtocol3ComponentQueryPoint air i =
              airProtocol3ComponentQueryPoint air i' →
            airProtocol3ComponentQueryValue
                (setup.reconstructedProtocolFieldTranscript challenges
                  (qbarRandomizedWitnessOracle H
                    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                      setup.environment).Qbar (fun _ => 0) (T r))) j i =
              airProtocol3ComponentQueryValue
                (setup.reconstructedProtocolFieldTranscript challenges
                  (qbarRandomizedWitnessOracle H
                    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                      setup.environment).Qbar (fun _ => 0) (T r))) j i' := by
          intro j i i' h_point
          have hi := congrArg
            (fun transcript => airProtocol3ComponentQueryValue transcript j i)
            h_target_oracle
          have hi' := congrArg
            (fun transcript => airProtocol3ComponentQueryValue transcript j i')
            h_target_oracle
          calc
            _ = airProtocol3ComponentQueryValue
                (airProtocol3TranscriptOfOracles air g
                  (airProtocol3MaskedWitness H w r) honestQw.components Q_F Q_D)
                j i := hi.symm
            _ = airProtocol3ComponentQueryValue
                (airProtocol3TranscriptOfOracles air g
                  (airProtocol3MaskedWitness H w r) honestQw.components Q_F Q_D)
                j i' := by
              cases i <;> cases i' <;>
                simpa [airProtocol3ComponentQueryValue,
                  airProtocol3ComponentQueryPoint,
                  airProtocol3TranscriptOfOracles] using
                    congrArg (fun x => (honestQw.components j).eval x) h_point
            _ = _ := hi'
        let simState := airProtocol3SimulatorOracleStateOfInterpolation
          setup h_capacity (T r) challenges h_consistent
        apply AIRLayerTwoQueryTranscript.ext
        · funext z
          apply AIRDeepQueryValues.ext
          · let zbar :
                (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                  setup.environment).Qbar :=
              ⟨z.1,
                (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                  setup.environment).h_deep_query_mem z.1
                    (by
                      rw [liftedProtocolQueries_self (p := p) (e := e)]
                      exact z.2)⟩
            exact congrFun h_qbar zbar
          · let gzbar :
                (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                  setup.environment).Qbar :=
              ⟨(embedBasePoint (K := AIRProtocolField p e) g) * z.1,
                (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                  setup.environment).h_deep_shifted_query_mem z.1
                    (by
                      rw [liftedProtocolQueries_self (p := p) (e := e)]
                      exact z.2)⟩
            exact congrFun h_qbar gzbar
          · funext j
            have h_value := congrArg
              (fun transcript =>
                (transcript.deep_values z).quotient_values j) h_target
            have h_simulator := simState.h_deep_reconstructs z j
            rw [h_zero_oracle] at h_simulator
            exact h_value.trans h_simulator.symm
        · funext x
          apply AIRFRIQueryValues.ext
          · let xbar :
                (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                  setup.environment).Qbar :=
              ⟨embedBasePoint (K := AIRProtocolField p e) x.1,
                (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
                  setup.environment).h_fri_query_mem x⟩
            exact congrFun h_qbar xbar
          · funext j
            have h_value := congrArg
              (fun transcript =>
                (transcript.fri_values x).quotient_values j) h_target
            have h_simulator := simState.h_fri_reconstructs x j
            rw [h_zero_oracle] at h_simulator
            exact h_value.trans h_simulator.symm
      · exact h_honest_degree r
      · exact h_simulator_degree (T r)
      · exact h_regime.2
      · exact h_qd_disjoint

/-- One realized set of honest-verifier queries. Its supports contain exactly
the points reached by the ordered query sequences, and its setup certifies that
those supports lie in the full paper-safe domains. -/
structure AIRProtocol3QueryRealization
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (H D : Finset (ZMod p))
    (g : ZMod p) where
  Q_F : Finset (AIRProtocolField p e)
  Q_D : Finset (ZMod p)
  setup : AIRPaperProtocol3Setup
    (p := p) (e := e) (n_F := n_F) (n_D := n_D)
    air H D g Q_F Q_D
  deep_queries : Fin n_F → Q_F
  fri_queries : Fin n_D → Q_D
  h_deep_support : Function.Surjective deep_queries
  h_fri_support : Function.Surjective fri_queries
  h_component_capacity : Fintype.card
      (AIRProtocol3ComponentQueryIndex (p := p) (e := e) Q_F Q_D) <
    H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D

noncomputable instance airProtocol3QueryRealizationMeasurableSpace
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p} :
    MeasurableSpace (AIRProtocol3QueryRealization
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g) :=
  ⊤

instance airProtocol3QueryRealizationDiscreteMeasurableSpace
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p} :
    DiscreteMeasurableSpace (AIRProtocol3QueryRealization
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Full verifier view with the sampled safe query realization retained as the
outer component. -/
abbrev AIRProtocol3SampledFullVerifierView
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolField p e) M C)
    (H D : Finset (ZMod p))
    (g : ZMod p) :=
  (q : AIRProtocol3QueryRealization
    (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g) ×'
    AIRProtocol3FullVerifierView
      p e M air.reducedDegree n_F n_D q.Q_F q.Q_D

/-- Attach a fixed query realization to its dependent verifier view. -/
def airProtocol3AttachQueryRealization
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    (q : AIRProtocol3QueryRealization
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g)
    (view : AIRProtocol3FullVerifierView
      p e M air.reducedDegree n_F n_D q.Q_F q.Q_D) :
    AIRProtocol3SampledFullVerifierView
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g :=
  ⟨q, view⟩

noncomputable instance airProtocol3SampledFullVerifierViewMeasurableSpace
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p} :
    MeasurableSpace (AIRProtocol3SampledFullVerifierView
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g) :=
  ⊤

instance airProtocol3SampledFullVerifierViewDiscreteMeasurableSpace
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p} :
    DiscreteMeasurableSpace (AIRProtocol3SampledFullVerifierView
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Honest full-view law with the safe DEEP and FRI query points sampled inside
the measure. -/
noncomputable def airProtocol3SampledHonestViewMeasure
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    (queryMeasure : Measure (AIRProtocol3QueryRealization
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g))
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    (w : Fin M → Polynomial (ZMod p))
    (quotientProvider : AIRProtocol3HonestQuotientProvider
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H g w) :
    Measure (AIRProtocol3SampledFullVerifierView
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g) :=
  queryMeasure.bind fun q =>
    Measure.map (airProtocol3AttachQueryRealization q)
      (airProtocol3FullHonestViewMeasure airChallengeMeasure
        (Measure.dirac q.deep_queries) protocol2LambdaMeasure
        q.setup.querySetup.h_QD_subset_D friSchedule friFoldingChallengeMeasure
        (Measure.dirac q.fri_queries) decomp w quotientProvider)

/-- Witness-free full-view simulator with the same internal query sampler as
the honest verifier. -/
noncomputable def airProtocol3SampledSimulatorViewMeasure
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    (queryMeasure : Measure (AIRProtocol3QueryRealization
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g))
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    :
    Measure (AIRProtocol3SampledFullVerifierView
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g) :=
  queryMeasure.bind fun q =>
    Measure.map (airProtocol3AttachQueryRealization q)
      (airProtocol3FullSimulatorViewMeasure q.setup airChallengeMeasure
        (Measure.dirac q.deep_queries) protocol2LambdaMeasure friSchedule
        friFoldingChallengeMeasure
        (Measure.dirac q.fri_queries) decomp
        q.h_component_capacity)

/-- Full Theorem 6 pure-IOP view equality. The outer measure packages the
independently sampled safe DEEP and FRI query realizations. Earlier oracle
messages do not depend on that packaging. Each simulator fiber constructs its
quotient components by interpolation, then runs the concrete Protocol 2 mask
and decomposition law used by the honest execution. -/
-- span: paper=thm:zk:air
theorem theorem6_protocol3_hvzk
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H D : Finset (ZMod p)} {g : ZMod p}
    (queryMeasure : Measure (AIRProtocol3QueryRealization
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g))
    (airChallengeMeasure : Measure (AIRChallenges (AIRProtocolField p e)))
    (protocol2LambdaMeasure : Measure (GaloisField p e))
    (friSchedule : AIRProtocol3FRISchedule p e H.card D)
    (friFoldingChallengeMeasure :
      Measure (AIRProtocol3FRIChallenges p e friSchedule.rounds))
    (decomp : Protocol2FRIDecomposition p e H.card
      (AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D))
    (h_protocol2_budget :
      AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D - 1 ≤ H.card)
    (w : Fin M → Polynomial (ZMod p))
    (quotientProvider : AIRProtocol3HonestQuotientProvider
      (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H g w)
    (h_upper : AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D ≤ H.card)
    (h_honest_degree : ∀
      (r : AIRProtocol3RandomizerState (p := p) M
        (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D))
      (i : Fin M),
      (airProtocol3MaskedWitness H w r i).natDegree <
        H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_simulator_degree : ∀
      (r : AIRProtocol3RandomizerState (p := p) M
        (AIRProtocol3MaskingBudget (p := p) (e := e) air n_F n_D))
      (i : Fin M),
      (airProtocol3MaskedWitness H (fun _ => 0) r i).natDegree <
        H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_budget_pos :
      2 ≤ H.card + AIRProtocol3Protocol2Budget (p := p) (e := e) air n_F n_D)
    (h_qd_disjoint : ∀ q : AIRProtocol3QueryRealization
        (p := p) (e := e) (n_F := n_F) (n_D := n_D) air H D g,
      ∀ (x : q.Q_D)
        (i : Fin (M + (M + air.reducedDegree)))
        (j : Fin (Fintype.card q.Q_F)),
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠
        airProtocol3Protocol2Points
          (p := p) (e := e) (M := M) (d := air.reducedDegree)
          g (airProtocol3DeepSupportQueries q.Q_F) i j) :
    airProtocol3SampledSimulatorViewMeasure queryMeasure airChallengeMeasure
        protocol2LambdaMeasure friSchedule friFoldingChallengeMeasure decomp =
      airProtocol3SampledHonestViewMeasure queryMeasure airChallengeMeasure
        protocol2LambdaMeasure friSchedule friFoldingChallengeMeasure decomp
        w quotientProvider := by
  unfold airProtocol3SampledSimulatorViewMeasure
    airProtocol3SampledHonestViewMeasure
  apply Measure.bind_congr_right
  filter_upwards [] with q
  have h_fixed := theorem6_protocol3_fixed_query_hvzk q.setup airChallengeMeasure
    (Measure.dirac q.deep_queries) protocol2LambdaMeasure friSchedule
    friFoldingChallengeMeasure
    (Measure.dirac q.fri_queries) decomp h_protocol2_budget
    q.h_component_capacity w
    quotientProvider h_upper h_honest_degree h_simulator_degree h_budget_pos
    (h_qd_disjoint q)
  exact congrArg
    (fun μ : Measure (AIRProtocol3FullVerifierView
        p e M air.reducedDegree n_F n_D q.Q_F q.Q_D) =>
      Measure.map (airProtocol3AttachQueryRealization q) μ)
    h_fixed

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
