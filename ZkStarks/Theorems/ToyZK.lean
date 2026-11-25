module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import ZkStarks.Basics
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

/-- The paper's witness-query set for Protocol 1 (Toy IOP using FRI): extension-field queries
    together with embedded base-field `Q_D` queries. -/
def toyWitnessQuerySet
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) : Finset (GaloisField p e) :=
  qs.Q_F ∪ qs.Q_D.image (algebraMap (ZMod p) (GaloisField p e))

/-- The full toy witness-query set avoids the trace domain when the original
    `Q_F` and `Q_D` query sets do. -/
lemma toyWitnessQuerySet_disjoint
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) :
    ∀ q ∈ toyWitnessQuerySet qs,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  intro q hq h_trace
  have h_trace_image : q ∈ H.image (algebraMap (ZMod p) (GaloisField p e)) := h_trace
  simp only [toyWitnessQuerySet, Finset.mem_union, Finset.mem_image] at hq
  simp only [Finset.mem_image] at h_trace
  rcases hq with hqF | ⟨x, hxQD, hxq⟩
  · exact qs.h_Q_F_disjoint q hqF h_trace_image
  · rcases h_trace with ⟨y, hyH, hyq⟩
    have hinj : Function.Injective (algebraMap (ZMod p) (GaloisField p e)) :=
      RingHom.injective (algebraMap (ZMod p) (GaloisField p e))
    have hxy : x = y := hinj (by rw [hxq, hyq])
    exact qs.h_Q_D_disjoint x hxQD (by simpa [hxy] using hyH)

/-- Mixed vanishing polynomial for the toy paper query set.

    Extension-field query points cost up to `e` base-field degrees through their
    minimal polynomials. Embedded base-field query points cost only one degree
    each through the ordinary linear factors. -/
def toyMixedQueryVanishingProduct
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) : Polynomial (ZMod p) :=
  galoisClosureMinpolyProduct qs.Q_F * vanishingPoly qs.Q_D

lemma toyMixedQueryVanishingProduct_monic
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) :
    (toyMixedQueryVanishingProduct qs).Monic := by
  exact (galoisClosureMinpolyProduct_monic qs.Q_F).mul vanishingPoly.monic

lemma toyMixedQueryVanishingProduct_degree_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) :
    (toyMixedQueryVanishingProduct qs).degree ≤ e * qs.Q_F.card + qs.Q_D.card := by
  unfold toyMixedQueryVanishingProduct
  calc
    (galoisClosureMinpolyProduct qs.Q_F * vanishingPoly qs.Q_D).degree
        ≤ (galoisClosureMinpolyProduct qs.Q_F).degree + (vanishingPoly qs.Q_D).degree := by
          exact Polynomial.degree_mul_le _ _
    _ ≤ (e * qs.Q_F.card : WithBot ℕ) + (qs.Q_D.card : WithBot ℕ) := by
          exact add_le_add (galoisClosureMinpolyProduct_degree_le qs.Q_F)
            (by rw [vanishingPoly.degree_eq_card])

lemma toyMixedQueryVanishingProduct_eval₂_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (q : galoisClosure (toyWitnessQuerySet qs)) :
    (toyMixedQueryVanishingProduct qs).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) q = 0 := by
  rcases q with ⟨q, hq⟩
  simp only [galoisClosure, galoisOrbit, toyWitnessQuerySet, Finset.mem_biUnion,
    Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨x, hx, i, _hi, rfl⟩
  rw [toyMixedQueryVanishingProduct, Polynomial.eval₂_mul]
  rcases hx with hxF | ⟨a, haQD, rfl⟩
  · apply mul_eq_zero_of_left
    rw [galoisClosureMinpolyProduct, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero hxF (minpoly_eval₂_frobenius_pow_eq_zero x i)
  · apply mul_eq_zero_of_right
    change (vanishingPoly qs.Q_D).eval₂
        (algebraMap (ZMod p) (GaloisField p e))
        ((algebraMap (ZMod p) (GaloisField p e)) a ^ p ^ i) = 0
    rw [algebraMap_zmod_pow_pow_eq_self (p := p) (e := e) a i]
    rw [vanishingPoly, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero haQD (by simp)

lemma toyWitnessQuerySet_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    EvaluationRangeDegreeReduction (toyWitnessQuerySet qs) hdeg := by
  have h_query_budget : e * qs.Q_F.card + qs.Q_D.card ≤ hdeg := by
    calc
      e * qs.Q_F.card + qs.Q_D.card ≤ e * n_F + n_D := by
        exact Nat.add_le_add (Nat.mul_le_mul_left e qs.h_Q_F_card) qs.h_Q_D_card
      _ ≤ hdeg := h_bound
  have h_degree :
      (toyMixedQueryVanishingProduct qs).degree ≤ (hdeg : WithBot ℕ) := by
    exact (toyMixedQueryVanishingProduct_degree_le qs).trans (by exact_mod_cast h_query_budget)
  exact evaluationRangeDegreeReduction_of_base_vanishing (toyWitnessQuerySet qs) hdeg
    (toyMixedQueryVanishingProduct_monic qs)
    h_degree
    (toyMixedQueryVanishingProduct_eval₂_eq_zero qs)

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

The finite measures are convenient for compatibility with the Layer 2 interfaces.
The corresponding normalized probability measures are
`honestTranscriptProbabilityMeasure` and `simulatorTranscriptProbabilityMeasure`.

The strengthened `full*Transcript*` measures below model the witness-query
transcript with embedded `Q_D`.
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

/-- The normalized honest transcript probability measure for Protocol 1 (Toy IOP using FRI). -/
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

/-- The normalized simulator transcript probability measure for Protocol 1 (Toy IOP using FRI). -/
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

/-- Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge).

    The paper claims there exists a simulator producing transcripts with the same
    distribution as honest execution. This structure captures:

    **Proved (from Lemma 1 (Extension field evaluation)):**
    - Witness evaluation uniformity (h_simulator_uniform)
    - Witness independence (h_simulator_independent)

    **Core ZK property (now explicit):**
    - The simulator transcript measure equals the honest transcript measure
      (h_simulator_correct)
    - The normalized simulator transcript probability measure equals the normalized
      honest transcript probability measure (h_simulator_probability_correct)

    **Gap from paper:**
    - `ToyProtocolZK` is the baseline `Q_F`-only theorem; use
      `ToyFullWitnessProtocolZK` for the `Q_F ∪ Q_D` witness-query surface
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
  /-- Witness evaluations are uniform (from Lemma 1 (Extension field evaluation)).
      Uses Lemma 1 (Extension field evaluation) to prove uniformity. -/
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

      This states that `simulatorTranscriptCountingMeasure qs = honestTranscriptCountingMeasure qs w`.
      The equality follows from witness independence (Lemma 1 (Extension field evaluation)) on the joint measure:
      all witnesses produce the same randomized evaluation distribution. -/
  h_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    simulatorTranscriptCountingMeasure qs = honestTranscriptCountingMeasure qs w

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
      Uses Lemma 1 (Extension field evaluation) to prove independence. -/
  h_simulator_independent :
    ∀ (_w : Fin M → Polynomial (ZMod p)),
    ∀ (_i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsIndependent H qs.Q_F hdeg

/-- Strengthened toy theorem surface for the paper's witness-query transcript.

    Unlike `ToyProtocolZK`, this includes the embedded `Q_D` query points. The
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

/-- Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge).

    This theorem constructs a ToyProtocolZK structure. All fields are now proved:
    - h_simulator_uniform: witness evaluations are uniform
      (Lemma 1 (Extension field evaluation))
    - h_simulator_correct: simulator equals honest measure (witness independence)
    - h_simulator_probability_correct: normalized simulator equals honest distribution
    - h_simulator_independent: evaluations are witness-independent
      (Lemma 1 (Extension field evaluation)) -/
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
  · -- h_simulator_uniform: Witness evaluations are uniform by Lemma 1 (Extension field evaluation)
    intro w i _ _ _ _
    exact evaluationsUniform_of_card_mul_le H (w i) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_correct: The simulator measure equals the honest measure
    -- This follows from witness independence (Lemma 1 (Extension field evaluation)): all witnesses produce
    -- the same randomized evaluation distribution.
    intro w _ _ _ _
    -- Use the joint measure witness independence lemma from the helper layer:
    -- the product measure over all witnesses is independent of the witness choice.
    symm
    exact jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_probability_correct: normalized simulator equals honest distribution
    intro w _ _ _ _
    symm
    exact jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_independent: Evaluations are witness-independent by Lemma 1 (Extension field evaluation)
    intro w i _ _ _ _
    have h_card : (ZkStarks.galoisClosure qs.Q_F).card ≤ hdeg := galoisClosure_card_le_h qs h_bound
    exact ⟨h_card, qs.h_Q_F_disjoint,
           fun w1 w2 => witness_independence_of_card_mul_le H w1 w2 (qs.Q_F) hdeg
             (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint⟩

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

section FullVerifierView

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns

/-! ## The full Protocol 1 verifier view

Theorem 4 covers the verifier's whole view of Protocol 1, which combines the
witness-query layer (Lemma 1 (Extension field evaluation)) with the full
Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) interaction (Lemma 2
(Decoupling Lemma)). We model that view as the product of the witness-query
transcript and the Protocol 2 FRI view, with the verifier's batching challenge
`λ` recorded. -/

/-- The batching challenge space for Protocol 1's Protocol 2 step. -/
abbrev Protocol1ChallengeSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] : Type :=
  GaloisField p e

noncomputable instance protocol1ChallengeSpaceMeasurableSpace :
    MeasurableSpace (Protocol1ChallengeSpace p e) :=
  ⊤

instance protocol1ChallengeSpaceDiscreteMeasurableSpace :
    DiscreteMeasurableSpace (Protocol1ChallengeSpace p e) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The full Protocol 1 verifier view: the witness-query transcript, the
batching challenge `λ`, and the Protocol 2 FRI view (opened mask values and
the component messages `h_0, h_1`). -/
-- span: paper=thm:zk
def Protocol1FullVerifierView
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (M : ℕ) (qs : QuerySet' p e H hdeg n_F n_D) : Type :=
  ToyFullWitnessTranscript M qs ×
    (Protocol1ChallengeSpace p e × Protocol2FRIView p e qs.Q_D)

noncomputable instance protocol1FullVerifierViewMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D M : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    MeasurableSpace (Protocol1FullVerifierView M qs) := by
  delta Protocol1FullVerifierView
  infer_instance

/-- Honest full-verifier-view measure for Protocol 1.

The witness-query transcript is produced by the randomized witnesses `ŵ_i =
w_i + v_H · r_i` (Lemma 1 (Extension field evaluation)); the batching
challenge is the fixed honest-verifier value `λ`; and the Protocol 2 FRI view
is produced from a uniform mask `R` (Lemma 2 (Decoupling Lemma)). The two
layers are composed as a product, mirroring the canonical Layer 2
composition. -/
def protocol1FullHonestViewProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (lambda : GaloisField p e)
    (batchPart : Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    Measure (Protocol1FullVerifierView M qs) :=
  (fullHonestTranscriptProbabilityMeasure qs w).prod
    ((Measure.dirac lambda).prod
      (protocol2FRIViewProbabilityMeasure (H := H) qs.Q_D batchPart decomp))

/-- Simulated full-verifier-view measure for Protocol 1. The simulator samples
the witness-query transcript without the witness (Lemma 1 (Extension field
evaluation)), and the Protocol 2 FRI view from a uniform mask and the claimed
evaluations alone (Lemma 2 (Decoupling Lemma)). -/
def protocol1FullSimulatorViewProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (lambda : GaloisField p e)
    (batchPart : Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    Measure (Protocol1FullVerifierView M qs) :=
  (fullSimulatorTranscriptProbabilityMeasure qs).prod
    ((Measure.dirac lambda).prod
      (protocol2FRIViewProbabilityMeasure (H := H) qs.Q_D batchPart decomp))

/-- Theorem 4 (perfect honest-verifier zero-knowledge) over the full Protocol 1
verifier view. One simulator produces the witness-query transcript, the
batching challenge, and the Protocol 2 FRI view without the witness, and the
resulting product law equals the honest one.

The honest view uses the DEEP-quotient batch part of the actual randomized
witnesses `ŵ_i = w_i + v_H · r_i`; the simulator uses the batch part derived
from the claimed evaluations alone. The two layers are combined: the
witness-query layer by Lemma 1 (Extension field evaluation) (witness
independence), and the Protocol 2 FRI layer by Lemma 2 (Decoupling Lemma)
(witness independence through the derived batch-difference certificate). -/
-- span: paper=thm:zk
theorem theorem4_protocol1_toy_iop_hvzk
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    {m : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (w : Fin M → Polynomial (ZMod p))
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (decomp : Protocol2FRIDecomposition p e hdeg)
    (h_w_deg : ∀ i, (w_hat i).natDegree < H.card + hdeg)
    (h_w_deg' : ∀ i, (w_hat' i).natDegree < H.card + hdeg)
    (h_budget_pos : 2 ≤ H.card + hdeg)
    (h_qd_disjoint : ∀ x : qs.Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : qs.Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [MeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)] :
    protocol1FullSimulatorViewProbabilityMeasure qs lambda
        (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data') decomp =
      protocol1FullHonestViewProbabilityMeasure qs w lambda
        (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data) decomp := by
  -- Witness-query layer: the simulator and honest transcripts agree by
  -- Lemma 1 (Extension field evaluation) (witness independence over the mixed
  -- `Q_F ∪ Q_D` query set).
  have h_wit : fullSimulatorTranscriptProbabilityMeasure (M := M) qs =
      fullHonestTranscriptProbabilityMeasure (M := M) qs w :=
    ToyFullWitnessProtocolZK.h_full_simulator_probability_correct
      (toy_full_witness_protocol_zk_of_bound (M := M) qs h_bound) w
  -- Protocol 2 FRI layer: the two DEEP-quotient batch parts give the same FRI
  -- view law by Lemma 2 (Decoupling Lemma) (the batch difference is derived
  -- from the witness degree budget and vanishes on the opened `Q_D` points).
  have h_fri :
      protocol2FRIViewProbabilityMeasure (H := H) qs.Q_D
          (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data') decomp =
        protocol2FRIViewProbabilityMeasure (H := H) qs.Q_D
          (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data) decomp :=
    protocol2FRIViewProbabilityMeasure_eq_of_protocol2_inputs
      (p := p) (e := e) (H := H) (hdeg := hdeg) (Q_D := qs.Q_D)
      lambda data' data decomp h_w_deg' h_w_deg h_budget_pos
      h_qd_disjoint
      (fun i x => (h_qd_witness_eval i x).symm)
  unfold protocol1FullSimulatorViewProbabilityMeasure protocol1FullHonestViewProbabilityMeasure
  rw [h_wit, h_fri]

end FullVerifierView

end ZkStarks
