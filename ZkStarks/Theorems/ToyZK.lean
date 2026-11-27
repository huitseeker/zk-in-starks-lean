module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import ZkStarks.Prob.Uniform
public import ZkStarks.Lemmas.Evaluation
public import ZkStarks.Lemmas.Decoupling
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge)

**PAPER REFERENCE:** Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge)
from "A note on adding zero-knowledge to STARK"

**Paper Claim:**
The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge.

**FORMALIZATION STATUS:**
- Witness uniformity: proved from Lemma 1 (Extension field evaluation)
- Witness independence: proved from Lemma 1 (Extension field evaluation)
- Simulator correctness: proved via witness independence on joint measure

Proved properties:
1. Uniformity of witness evaluations (from Lemma 1 (Extension field evaluation))
2. Independence from witness polynomials (from Lemma 1 (Extension field evaluation))
3. Simulator transcript measure equals honest transcript measure
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

section TranscriptSpace

/-- The transcript of a ZK-STARK protocol interaction.

    For Protocol 1 (Toy IOP using FRI), the transcript includes:
    - Challenge values (λ, out-of-domain point z_F, in-domain points x_i from Q_D)
    - Witness evaluations ŵ_i(z) for all query points z ∈ Q_F ∪ Q_D
    - FRI proof transcript (commitments, query responses)

    The baseline `ProtocolTranscript` below is the historical `Q_F`-only model.
    `ToyFullWitnessTranscript` is the paper-shaped witness-query model including
    embedded `Q_D`. -/
def ProtocolTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M : ℕ) (Q_F : Finset (GaloisField p e)) : Type :=
  -- Same as JointEvaluationSpace p e Q_F M
  JointEvaluationSpace p e Q_F M

/-- Paper-shaped toy witness transcript, including both `Q_F` and embedded `Q_D`
    witness evaluations. This still excludes quotient/FRI data, which are not part
    of the toy witness-query component. -/
def ToyFullWitnessTranscript
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (M : ℕ) (qs : QuerySet' p e H hdeg n_F n_D) : Type :=
  JointEvaluationSpace p e (toyWitnessQuerySet qs) M

instance ToyFullWitnessTranscript.measurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D M : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    MeasurableSpace (ToyFullWitnessTranscript M qs) := by
  delta ToyFullWitnessTranscript
  infer_instance

instance ToyFullWitnessTranscript.discreteMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D M : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    DiscreteMeasurableSpace (ToyFullWitnessTranscript M qs) := by
  delta ToyFullWitnessTranscript
  infer_instance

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

The Protocol 1 (Toy IOP using FRI) transcript consists of witness evaluations at query points.
We define the actual measures used in honest execution and simulation.

**Honest execution:** The prover computes ŵ_i = w_i + v_H · r_i with uniform randomizers r_i,
then evaluates at points in the Galois closure of Q_F. This gives measure
`honestTranscriptCountingMeasure`. Normalized probability variants are exposed below
for the theorem-level distribution statement.

**Simulation:** The simulator samples uniform evaluations directly without knowing the witnesses.
By Lemma 1 (Extension field evaluation), this produces the same distribution as honest execution.

The `full*Transcript*` measures below include embedded `Q_D` queries and provide
the normalized probability laws used by the witness-query theorem.
-/

/-- The honest transcript measure for Protocol 1 (Toy IOP using FRI).

    This is the distribution of (ŵ_i(z))_{i ∈ [M], z ∈ Q̄} when:
    - Each ŵ_i = w_i + v_H · r_i with r_i ~ Uniform(F_p[X]^{< hdeg})
    - The randomizers r_i are independent across witnesses

    This equals `jointRandomizedWitnessEvaluationCountingMeasure` on the Galois closure of Q_F. -/
-- span: paper=prot:toy
def honestTranscriptCountingMeasure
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
  jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg

/-- The simulator transcript measure for Protocol 1 (Toy IOP using FRI).

    This is the finite simulator measure on witness-evaluation transcripts.
    The simulator uses zero witnesses; by witness independence, this has the
    same finite law as honest execution for any witness.

    By Lemma 1 (Extension field evaluation), this equals the honest transcript measure
    (witness-independence). -/
-- span: paper=prot:toy
def simulatorTranscriptCountingMeasure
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
  -- The simulator uses the zero witness; by witness independence
  -- (Lemma 1 (Extension field evaluation)),
  -- this produces the same distribution as any other witness
  jointRandomizedWitnessEvaluationCountingMeasure H (fun _ => 0) qs.Q_F hdeg

/-! ## Paper Witness-Query Transcript Including Q_D

The paper's toy theorem also queries witness evaluations at the in-domain set
`Q_D`. Those base-field points are embedded into the extension field and added to
the witness-query set here. The remaining algebraic input is the mixed
degree-reduction fact for `Q_F ∪ Q_D`, which is sharper than the earlier
`e * |Q| ≤ h` sufficient condition because base-field points do not contribute
`e` conjugates.
-/

/-- Honest finite measure on the toy witness-query transcript including `Q_D`. -/
def fullHonestTranscriptCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    Measure (ToyFullWitnessTranscript M qs) :=
  jointRandomizedWitnessEvaluationCountingMeasure H w (toyWitnessQuerySet qs) hdeg

/-- Simulator finite measure on the toy witness-query transcript including `Q_D`. -/
def fullSimulatorTranscriptCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    Measure (ToyFullWitnessTranscript M qs) :=
  jointRandomizedWitnessEvaluationCountingMeasure H (fun _ => 0) (toyWitnessQuerySet qs) hdeg

/-- Honest normalized probability measure on the toy witness-query transcript including `Q_D`. -/
def fullHonestTranscriptProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    Measure (ToyFullWitnessTranscript M qs) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H w (toyWitnessQuerySet qs) hdeg

/-- Simulator normalized probability measure on the toy witness-query transcript including `Q_D`. -/
def fullSimulatorTranscriptProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    Measure (ToyFullWitnessTranscript M qs) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ => 0) (toyWitnessQuerySet qs) hdeg

end TranscriptMeasures

section ToyZKStatement

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns

/-- Strengthened toy theorem surface for the paper's witness-query transcript.

    This includes the embedded `Q_D` query points. The
    mixed-query degree-reduction obligation is discharged by
    `toyWitnessQuerySet_degreeReduction`: extension-field queries cost `e`
    degrees and embedded base-field queries cost one degree. -/
-- span: paper=prot:toy
structure ToyFullWitnessProtocolZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D) where
  /-- Mixed-query degree reduction for the full witness-query set. -/
  h_degree_reduction : EvaluationRangeDegreeReduction (toyWitnessQuerySet qs) hdeg
  /-- The full witness-query set avoids the trace domain. -/
  h_disjoint :
    ∀ q ∈ toyWitnessQuerySet qs,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))
  /-- Finite-measure simulator correctness on `Q_F ∪ Q_D`. -/
  h_full_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [MeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)],
    fullSimulatorTranscriptCountingMeasure (M := M) qs = fullHonestTranscriptCountingMeasure (M := M) qs w
  /-- Probability-measure simulator correctness on `Q_F ∪ Q_D`. -/
  h_full_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [MeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)],
    fullSimulatorTranscriptProbabilityMeasure (M := M) qs =
      fullHonestTranscriptProbabilityMeasure (M := M) qs w

/-- Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge)
    witness-query upgrade: simulator correctness for the Protocol 1 (Toy IOP using FRI) transcript
    containing both `Q_F` and embedded `Q_D` witness evaluations. -/
theorem toy_full_witness_protocol_zk
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_reduce : EvaluationRangeDegreeReduction (toyWitnessQuerySet qs) hdeg)
    (h_disjoint :
      ∀ q ∈ toyWitnessQuerySet qs,
        q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    ToyFullWitnessProtocolZK H hdeg M n_F n_D qs := by
  refine
    { h_degree_reduction := h_reduce
      h_disjoint := h_disjoint
      h_full_simulator_correct := ?_
      h_full_simulator_probability_correct := ?_ }
  · intro w _ _ _ _ _ _
    symm
    exact jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_degreeReduction
      H w (fun _ => 0) (toyWitnessQuerySet qs) hdeg h_reduce h_disjoint
  · intro w _ _ _ _ _ _
    symm
    exact jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
      H w (fun _ => 0) (toyWitnessQuerySet qs) hdeg h_reduce h_disjoint

/-- Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge)
    strengthened to the paper's full witness-query set
    `Q_F ∪ algebraMap(Q_D)`.

    The only extra algebra over the baseline theorem is mixed degree reduction:
    the polynomial used for reduction is a product of minimal polynomials for
    `Q_F` and ordinary linear factors for the embedded base-field `Q_D`. -/
theorem toy_full_witness_protocol_zk_of_bound
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    ToyFullWitnessProtocolZK H hdeg M n_F n_D qs :=
  toy_full_witness_protocol_zk (M := M) qs
    (toyWitnessQuerySet_degreeReduction qs h_bound)
    (toyWitnessQuerySet_disjoint qs)

/-- Public paper-numbered alias for Theorem 4 (The IOP from Protocol 1
(Toy IOP using FRI) is perfect honest-verifier zero-knowledge), on the modeled
Protocol 1 witness-query transcript. -/
-- span: paper=thm:zk
theorem theorem4_protocol1_toy_iop_witness_hvzk
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    ToyFullWitnessProtocolZK H hdeg M n_F n_D qs :=
  toy_full_witness_protocol_zk_of_bound (M := M) qs h_bound

end ToyZKStatement


end ZkStarks
