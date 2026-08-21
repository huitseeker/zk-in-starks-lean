# ZK in STARKs Lean Formalization Walkthrough

*2026-04-19T17:23:34Z by Showboat 0.6.1*
<!-- showboat-id: 636d9a57-d75b-455d-b541-4dbb8405def1 -->

This walkthrough supports an audit of the Lean formalization against Haböck and Kindi, **"A note on adding zero-knowledge to STARK"**. It starts at the root module and follows the paper in order. Each section identifies the Lean declarations behind the relevant result and its proof-engineering bridge.

Two conventions keep this useful for an auditor:

- Lean snippets show declarations and theorem statements. Structure fields appear when they clarify an interface. Proof terms and tactic bodies are omitted because the Lean type checker is the source of trust for proofs.
- Every Lean snippet is fenced as `lean` for syntax highlighting. Showboat command blocks are used only for reproducible navigation and verification output.

The local terminology bridge from the README is important. `Layer 1` means the witness-evaluation transcript from Lemma 1 (Extension field evaluation). `Layer 2` means the witness-plus-quotient queried transcript for Protocol 3 (IOP for AIR using DEEP-ALI), including Lemma 3 (Quotient components). `Layer 3` covers deterministic FRI and batching transcript maps associated with Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]). A `pushforward` theorem is the measure-theoretic form of the paper's distribution-equality step through a deterministic transcript map.

```bash
rg -n "def paperFacingEntryPoints|theorem theorem4_protocol1_toy_iop_hvzk|theorem theorem6_protocol3_hvzk|theorem theorem8_lagrange_modeled_hvzk" ZkStarks.lean ZkStarks/Theorems/ToyZK.lean ZkStarks/Theorems/AIRZK.lean ZkStarks/Lemmas/Lagrange.lean | sort
```

```output
ZkStarks.lean:71:def paperFacingEntryPoints : List String :=
ZkStarks/Lemmas/Lagrange.lean:5315:theorem theorem8_lagrange_modeled_hvzk
ZkStarks/Theorems/AIRZK.lean:3190:theorem theorem6_protocol3_hvzk
ZkStarks/Theorems/ToyZK.lean:732:theorem theorem4_protocol1_toy_iop_hvzk
```

## Root module and audit spine

The root module imports the complete paper-facing surface and exposes the three short theorem aliases an auditor should eventually reach.

```lean
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.Decoupling
import ZkStarks.Lemmas.AIR
import ZkStarks.Lemmas.AIRSemantics
import ZkStarks.Prob.AIRPaper
import ZkStarks.Prob.Canonical
import ZkStarks.Lemmas.Canonical
import ZkStarks.Lemmas.Lagrange
import ZkStarks.Theorems.ToyZK
import ZkStarks.Theorems.AIRZK
import ZkStarks.Theorems.CanonicalZK

/-- Primary paper-facing theorem aliases for audit navigation. -/
def paperFacingEntryPoints : List String :=
  [ "ZkStarks.theorem4_protocol1_toy_iop_hvzk",
    "ZkStarks.theorem6_protocol3_hvzk",
    "ZkStarks.theorem8_lagrange_modeled_hvzk" ]
```

The linear dependency story is:

1. `Prob/Uniform.lean` and `Lemmas/Evaluation.lean` formalize Lemma 1 (Extension field evaluation).
2. `Lemmas/Decoupling.lean` formalizes Lemma 2 (Decoupling Lemma) and the deterministic transcript transport used for Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]).
3. `Theorems/ToyZK.lean` packages Protocol 1 (Toy IOP using FRI) and Theorem 4.
4. Four AIR files package Protocol 3 (IOP for AIR using DEEP-ALI) and carry Lemma 3 (Quotient components) through Theorem 6. They are `Lemmas/AIRSemantics.lean`, `Prob/AIRPaper.lean`, `Lemmas/AIR.lean`, and `Theorems/AIRZK.lean`.
5. The canonical decomposition path runs through `Lemmas/Canonical.lean` and `Prob/Canonical.lean` before reaching `Theorems/CanonicalZK.lean`.
6. `Lemmas/Lagrange.lean` packages Lemma 5 and Theorem 8.

```bash
find ZkStarks -type f | sort
```

```output
ZkStarks/Basics.lean
ZkStarks/ExtensionField.lean
ZkStarks/LagrangeCode.lean
ZkStarks/Lemmas/AIR.lean
ZkStarks/Lemmas/AIRSemantics.lean
ZkStarks/Lemmas/Canonical.lean
ZkStarks/Lemmas/Decoupling.lean
ZkStarks/Lemmas/Evaluation.lean
ZkStarks/Lemmas/Lagrange.lean
ZkStarks/Polynomials.lean
ZkStarks/Prob.lean
ZkStarks/Prob/AIRPaper.lean
ZkStarks/Prob/AIRQuotient.lean
ZkStarks/Prob/Canonical.lean
ZkStarks/Prob/ProductMeasure.lean
ZkStarks/Prob/Uniform.lean
ZkStarks/Theorems/AIRZK.lean
ZkStarks/Theorems/CanonicalZK.lean
ZkStarks/Theorems/ToyZK.lean
```

## Probability infrastructure for Lemma 1 (Extension field evaluation)

`ZkStarks.Prob.Uniform` supplies the finite polynomial randomizer law and the corrected range-valued evaluation law. The important audit point is that the paper's randomizer has base-field coefficients, so evaluation is uniform on the image/range of the evaluation map, not necessarily on the whole ambient function space.

```lean
/-- The finite type of polynomials of degree < h over ZMod p.
    This is the sample space for randomizers. -/
def PolynomialsDegreeLt (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
  { poly : Polynomial (ZMod p) // poly.degree < h }

/-- Counting measure on polynomials of degree < h. -/
def uniformPolynomialMeasure
    (p : ℕ) [Fact p.Prime] (h : ℕ) :
    Measure (PolynomialsDegreeLt p h)

/-- Normalized counting measure on polynomials of degree < h. -/
def uniformPolynomialProbabilityMeasure
    (p : ℕ) [Fact p.Prime] (h : ℕ)
    (h_pos : h > 0) :
    Measure (PolynomialsDegreeLt p h)
```

The range-valued path is the main theorem path for Lemma 1 (Extension field evaluation):

```lean
/-- The actual image of the bounded-degree base-field evaluation map. -/
def EvaluationRange
    (Q : Finset (GaloisField p e)) (h : ℕ) : Type

/-- Evaluation law valued in the image/range of the evaluation map. -/
def evaluationRangeProbabilityMeasure
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)] :
    Measure (EvaluationRange Q h)

/-- Uniform probability law on the finite evaluation range. -/
def uniformEvaluationRangeProbabilityMeasure
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    Measure (EvaluationRange Q h)
```

The randomized witness distribution is then built from the paper's formula `ŵ = w + v_H · r`.

```lean
/-- Distribution of randomized witness evaluations. -/
def randomizedWitnessEvaluationMeasure
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q)

/-- Normalized randomized witness-evaluation distribution. -/
def randomizedWitnessEvaluationProbabilityMeasure
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q)
```

```bash
rg -n "def PolynomialsDegreeLt|def uniformPolynomialMeasure|def uniformPolynomialProbabilityMeasure|def EvaluationRange|def evaluationRangeProbabilityMeasure|def uniformEvaluationRangeProbabilityMeasure|def randomizedWitnessEvaluationMeasure|def randomizedWitnessEvaluationProbabilityMeasure" ZkStarks/Prob/Uniform.lean
```

```output
97:def PolynomialsDegreeLt (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
105:def PolynomialsDegreeLt.fromCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
122:def PolynomialsDegreeLt.toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
159:def PolynomialsDegreeLt.equivFun {p : ℕ} [Fact p.Prime] {h : ℕ} :
198:def PolynomialsDegreeLt.zero {p : ℕ} [Fact p.Prime] {h : ℕ} : PolynomialsDegreeLt p h :=
204:def PolynomialsDegreeLt.add {p : ℕ} [Fact p.Prime] {h : ℕ}
210:def PolynomialsDegreeLt.neg {p : ℕ} [Fact p.Prime] {h : ℕ}
217:def PolynomialsDegreeLt.sub {p : ℕ} [Fact p.Prime] {h : ℕ}
257:def uniformPolynomialMeasure
267:def uniformPolynomialProbabilityMeasure
458:def EvaluationRange
470:def EvaluationRangeDegreeReduction
635:def EvaluationRange.inclusion
653:def evaluationRangeProbabilityMeasure
665:def uniformEvaluationRangeProbabilityMeasure
855:def randomizedWitnessEvaluationMeasure
870:def randomizedWitnessEvaluationProbabilityMeasure
```

## Lemma 1 (Extension field evaluation)

`ZkStarks.Lemmas.Evaluation` adds the paper's query-set shape and packages the Lemma 1 conclusions. The query set has extension-field queries `Q_F`, base-field queries `Q_D`, cardinality bounds, and trace-domain avoidance.

```lean
/-- The combined query set structure for Lemma 1 (Extension field evaluation). -/
structure QuerySet' (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p)) (h : ℕ) (n_F n_D : ℕ) where
  Q_F : Finset (GaloisField p e)
  Q_D : Finset (ZMod p)
  h_Q_F_card : Q_F.card ≤ n_F
  h_Q_D_card : Q_D.card ≤ n_D
  h_Q_F_disjoint : ∀ q ∈ Q_F,
    q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))
  h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H
```

The theorem path uses the paper's degree budget in the form needed by the range-valued measure layer.

```lean
lemma qF_card_mul_le_h
    (qs : QuerySet' p e H h n_F n_D)
    (h_bound : e * n_F + n_D ≤ h) :
    e * qs.Q_F.card ≤ h
```

The main Lemma 1 theorem exposes uniformity and witness independence for each witness column.

```lean
theorem lemma1_extension_field_evaluation
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    ∀ (i : Fin M),
      EvaluationsUniform H (w i) qs.Q_F hdeg ∧
      EvaluationsIndependent H qs.Q_F hdeg
```

For multi-column protocols, the code also defines the joint distribution of all randomized witness evaluations.

```lean
/-- The joint randomized witness evaluation measure for M witnesses. -/
def jointRandomizedWitnessEvaluationMeasure
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (JointEvaluationSpace p e Q M)

/-- The normalized joint randomized witness evaluation measure. -/
def jointRandomizedWitnessEvaluationProbabilityMeasure
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (JointEvaluationSpace p e Q M)
```

```bash
rg -n "structure QuerySet'|lemma qF_card_mul_le_h|theorem lemma1_extension_field_evaluation|def jointRandomizedWitnessEvaluationMeasure|def jointRandomizedWitnessEvaluationProbabilityMeasure" ZkStarks/Lemmas/Evaluation.lean
```

```output
100:structure QuerySet' (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
157:lemma qF_card_mul_le_h
204:theorem lemma1_extension_field_evaluation
333:def jointRandomizedWitnessEvaluationMeasure
348:def jointRandomizedWitnessEvaluationProbabilityMeasure
```

## Lemma 2 (Decoupling Lemma) and Protocol 2

`ZkStarks.Lemmas.Decoupling` formalizes the masking argument used by Protocol 2. The paper samples a mask polynomial `R`; Lean represents that source law and the pre-FRI transcript as explicit measures.

```lean
/-- Source space for the Protocol 2 mask polynomial `R(X)`. -/
abbrev MaskPolynomialSource (p : ℕ) [Fact p.Prime]
    (H : Finset (ZMod p)) (hdeg : ℕ) : Type :=
  PolynomialsDegreeLt p (H.card + hdeg)

/-- Transcript fragment controlled by Lemma 2: mask evaluations and batch polynomial. -/
structure MaskBatchTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_D : Finset (ZMod p)) where
  mask_evals : Q_D → GaloisField p e
  batch_poly : Polynomial (GaloisField p e)
```

The paper-correct pre-FRI law is a deterministic map from the sampled mask source.

```lean
/-- Paper-correct pre-FRI map for Lemma 2 (Decoupling Lemma). -/
def paperMaskBatchTranscriptMap
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    ExtensionMaskPolynomialSource p e (H.card + hdeg) →
      MaskBatchTranscript p e Q_D

/-- Counting pre-FRI law for the paper-correct Lemma 2 model. -/
def paperMaskBatchTranscriptMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    Measure (MaskBatchTranscript p e Q_D)

/-- Normalized pre-FRI law for the paper-correct Lemma 2 model. -/
def paperMaskBatchTranscriptProbabilityMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    Measure (MaskBatchTranscript p e Q_D)
```

The Protocol 2 DEEP quotient data records the paper equation `(X - z_j) * q_{i,j}(X) = ŵ_i(X) - v_i(z_j)`.

```lean
/-- Protocol 2 DEEP quotient data for the witness family `w_hat`. -/
structure Protocol2DeepQuotientData
    {m M : ℕ}
    (points : Fin m → GaloisField p e)
    (values : Fin M → Fin m → GaloisField p e)
    (w_hat : Fin M → Polynomial (ZMod p)) where
  quotients : Fin M → Fin m → Polynomial (GaloisField p e)
  h_quotient : ∀ i j,
    (Polynomial.X - Polynomial.C (points j)) * quotients i j =
      (w_hat i).map (algebraMap (ZMod p) (GaloisField p e)) -
        Polynomial.C (values i j)

/-- Deterministic witness-dependent batch part in Protocol 2, excluding `R`. -/
def protocol2DeepQuotientBatchPart
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData points values w_hat) :
    Polynomial (GaloisField p e)
```

Finally, the deterministic transcript theorem is the Lean version of the paper's distribution-equality transport step: equal pre-FRI laws remain equal after any deterministic FRI/batching transcript map.

```lean
/-- Generic ZK pushforward step. -/
theorem deterministic_simulator_correct_of_pretranscript_eq
    (transcriptMap : PreTranscript → Transcript)
    {μ_honest μ_simulator : Measure PreTranscript}
    (hμ : μ_honest = μ_simulator) :
    deterministicHonestTranscriptMeasure transcriptMap μ_honest =
      deterministicSimulatorTranscriptMeasure transcriptMap μ_simulator
```

```bash
rg -n "abbrev MaskPolynomialSource|structure MaskBatchTranscript|def paperMaskBatchTranscriptMap|def paperMaskBatchTranscriptMeasure|def paperMaskBatchTranscriptProbabilityMeasure|structure Protocol2DeepQuotientData|def protocol2DeepQuotientBatchPart|theorem deterministic_simulator_correct_of_pretranscript_eq" ZkStarks/Lemmas/Decoupling.lean
```

```output
457:abbrev MaskPolynomialSource (p : ℕ) [Fact p.Prime]
468:structure MaskBatchTranscript
772:def paperMaskBatchTranscriptMap
781:def paperMaskBatchTranscriptMeasure
791:def paperMaskBatchTranscriptProbabilityMeasure
812:structure Protocol2DeepQuotientData
1009:def protocol2DeepQuotientBatchPart
1625:theorem deterministic_simulator_correct_of_pretranscript_eq
```

## Protocol 1 (Toy IOP using FRI) and Theorem 4

`ZkStarks.Theorems.ToyZK` is the smallest full protocol wrapper. It has a baseline witness-query theorem and a strengthened paper-facing witness-query theorem that includes both `Q_F` and embedded `Q_D`.

```lean
/-- The honest transcript measure for Protocol 1. -/
def honestTranscriptMeasure
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (JointEvaluationSpace p e qs.Q_F M)

/-- The simulator transcript measure for Protocol 1. -/
def simulatorTranscriptMeasure
    (qs : QuerySet' p e H hdeg n_F n_D) :
    Measure (JointEvaluationSpace p e qs.Q_F M)
```

The public theorem package exposes exact equality of honest and simulator transcript laws.

```lean
structure ToyFullWitnessProtocolZK
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D) where
  h_degree_reduction : EvaluationRangeDegreeReduction (toyWitnessQuerySet qs) hdeg
  h_disjoint : ∀ q ∈ toyWitnessQuerySet qs,
    q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))
  h_full_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      fullSimulatorTranscriptMeasure (M := M) qs =
        fullHonestTranscriptMeasure (M := M) qs w
  h_full_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      fullSimulatorTranscriptProbabilityMeasure (M := M) qs =
        fullHonestTranscriptProbabilityMeasure (M := M) qs w
```

The paper-numbered alias is the audit endpoint for Theorem 4.

```lean
/-- Public paper-numbered alias for Theorem 4. -/
theorem theorem4_protocol1_toy_iop_hvzk
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    ToyFullWitnessProtocolZK H hdeg M n_F n_D qs
```

```bash
rg -n "def honestTranscriptMeasure|def simulatorTranscriptMeasure|structure ToyFullWitnessProtocolZK|theorem theorem4_protocol1_toy_iop_hvzk" ZkStarks/Theorems/ToyZK.lean
```

```output
243:def honestTranscriptMeasure
267:def simulatorTranscriptMeasure
479:structure ToyFullWitnessProtocolZK
732:theorem theorem4_protocol1_toy_iop_hvzk
```

## Protocol 3 semantic transcript

`ZkStarks.Lemmas.AIRSemantics` defines the semantic transcript that Protocol 3 queries before the FRI/batching layer. It keeps the paper generic over the selected finite field `K`.

```lean
/-- Transcript values returned for each DEEP query `z ∈ Q_F`. -/
structure AIRDeepQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  shifted_witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

/-- Transcript values returned for each in-domain / FRI query `x ∈ Q_D`. -/
structure AIRFRIQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

/-- The full queried transcript before the FRI proof layer. -/
structure AIRLayerTwoQueryTranscript
    (K : Type*) [Field K] (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  deep_values : Q_F → AIRDeepQueryValues K M d
  fri_values : Q_D → AIRFRIQueryValues K M d
```

The core semantic target of Lemma 3 (Quotient components) is reconstruction from the paper's enlarged environment `Qbar`.

```lean
/-- Full queried transcript determined by witness evaluations on `Qbar`. -/
structure AIRTranscriptDeterminedByBarWitnessValues
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  Qbar : Finset K
  transcriptFromBarWitnessValues :
    (Qbar → WitnessValueVector K M) →
      AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D
  h_recovers_layer_two_transcript :
    transcriptFromBarWitnessValues (fun z => witnessEvalAt w z.1) =
      layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D
```

The paper's construction of `Q₁` through `Q₃` and `Qbar` is packaged separately from any concrete sampler.

```lean
/-- The paper's enlarged query environment for AIR Lemma 3. -/
structure AIRBarQueryEnvironment
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (e_base : ℕ)
    (n_F n_D : ℕ) where
  Q1 : Finset K
  Q2 : Finset (ZMod p)
  Q3 : Finset (ZMod p)
  Qbar : Finset K
  h_Qbar_card :
    Qbar.card ≤ 2 * air.reducedDegree * (e_base * n_F + n_D) + n_D

/-- Paper-shaped version of the enlarged environment statement. -/
structure AIRPaperQueryEnvironment
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (e_base : ℕ)
    (n_F n_D : ℕ) where
  barEnvironment : AIRBarQueryEnvironment air H g Q_F Q_D e_base n_F n_D
  determination :
    AIRTranscriptDeterminedByBarWitnessValues air H g w challenges qw Q_F Q_D
```

```bash
rg -n "structure AIRDeepQueryValues|structure AIRFRIQueryValues|structure AIRLayerTwoQueryTranscript|structure AIRTranscriptDeterminedByBarWitnessValues|structure AIRBarQueryEnvironment|structure AIRPaperQueryEnvironment" ZkStarks/Lemmas/AIRSemantics.lean
```

```output
261:structure AIRDeepQueryValues (K : Type*) [Field K] (M d : ℕ) where
280:structure AIRFRIQueryValues (K : Type*) [Field K] (M d : ℕ) where
297:structure AIRLayerTwoQueryTranscript
640:structure AIRTranscriptDeterminedByBarWitnessValues
668:structure AIRBarQueryEnvironment
695:structure AIRPaperQueryEnvironment
```

## Protocol 3 paper field and query packages

The paper does not pick production parameters; it quantifies over a suitable field and safe query sets. Lean mirrors that choice with packages, not concrete instantiations.

```lean
/-- Paper field package for Lemma 3 (Quotient components). -/
structure AIRPaperFieldSetup
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (D : Finset (ZMod p)) where
  h_vD_power_splits :
    (protocolVDPowerPolynomial air.reducedDegree D).Splits
      (algebraMap (AIRProtocolField p e) Ksplit)
  h_degree_pos : 0 < air.reducedDegree
  ζ : Ksplit
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree
```

The query-set package records cardinality and safety assumptions that the paper assumes for Protocol 3.

```lean
/-- Paper query-set package for Lemma 3 (Quotient components). -/
structure AIRPaperQuerySetSetup
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (fieldSetup : AIRPaperFieldSetup Ksplit air D)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  h_nF : Q_F.card ≤ n_F
  h_nD : Q_D.card ≤ n_D
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0
  h_QD_subset_D : Q_D ⊆ D
  h_QF_subset_safe : Q_F ⊆ airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
  h_QD_subset_safe : Q_D ⊆ airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
      (fieldSetup.toGlobalRootProvider.rootBase)
```

These packages are the Lean version of the paper's quantified hypotheses over `K` and `ζ`, together with the domain and query sets. Concrete samplers and deployment parameters remain outside their scope.

```bash
rg -n "structure AIRPaperFieldSetup|structure AIRPaperQuerySetSetup|def airDeepFullQueryDomain|def airFRIFullQueryDomain" ZkStarks/Lemmas/AIRSemantics.lean
```

```output
3874:structure AIRPaperFieldSetup
4194:def airDeepFullQueryDomain
4213:def airFRIFullQueryDomain
4624:structure AIRPaperQuerySetSetup
```

## Protocol 3 measure layer and Lemma 3 (Quotient components)

`ZkStarks.Prob.AIRPaper` turns the semantic reconstruction theorem into measures. The source law is the randomized witness-value law on `Qbar`; the full Protocol 3 queried transcript law is its deterministic image under reconstruction.

```lean
/-- Full semantic AIR Layer 2 quotient transcript. -/
structure AIRLayerTwoQuotientTranscript
    (K : Type*) [Field K] (d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  deep_quotient_values : Q_F → Fin d → K
  fri_quotient_values : Q_D → Fin d → K

/-- Paper-shaped full Layer 2 AIR transcript law. -/
def airPaperLayerTwoJointMeasure
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface air H g Q_F Q_D data)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D)

/-- Paper-shaped quotient-component law, as the quotient marginal. -/
def airPaperLayerTwoQuotientMeasure
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface air H g Q_F Q_D data)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRLayerTwoQuotientTranscript K air.reducedDegree Q_F Q_D)
```

The key distribution-equality statement is witness independence of that full Protocol 3 queried transcript law.

```lean
/-- Witness-independence of the full queried Layer 2 transcript. -/
theorem airPaperLayerTwoJointMeasure_witness_independent
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface air H g Q_F Q_D data)
    (w w' : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure challenges data bar_interface w =
      airPaperLayerTwoJointMeasure challenges data bar_interface w'
```

The implementation constructors explain the main proof pipeline: generalized Lemma 1 on `Qbar`, deterministic reconstruction of Lemma 3, then quotient/joint transcript distribution equality.

```lean
/-- Generic paper-shaped Layer 2 implementation bundle. -/
structure AIRLayerTwoImplementationOver
    (K : Type*) [Field K]
    (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  h_interface : AIRQuotientMeasureInterfaceOver K M d Q_F Q_D

/-- Paper-package exact-budget generic Layer 2 implementation for Protocol 3. -/
noncomputable def airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
    (fieldSetup : AIRPaperFieldSetup Ksplit air D)
    (querySetup : AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D)
    (challenges : AIRChallenges Ksplit) :
    AIRLayerTwoImplementationOver Ksplit M air.reducedDegree
      (liftedProtocolQueries Ksplit Q_F_base) Q_D
```

```bash
rg -n "structure AIRLayerTwoQuotientTranscript|def airPaperLayerTwoJointMeasure|def airPaperLayerTwoQuotientMeasure|theorem airPaperLayerTwoJointMeasure_witness_independent|structure AIRLayerTwoImplementationOver|def airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget" ZkStarks/Prob/AIRPaper.lean
```

```output
66:structure AIRLayerTwoQuotientTranscript
1283:def airPaperLayerTwoJointMeasure
1298:def airPaperLayerTwoQuotientMeasure
1314:theorem airPaperLayerTwoJointMeasure_witness_independent
1498:structure AIRLayerTwoImplementationOver
1718:noncomputable def airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
```

## Protocol 3 Theorem 6 wrapper

`ZkStarks.Theorems.AIRZK` provides the theorem-level packaging. The field and safe query supports are fixed by the paper setup. The verifier challenge and the ordered query samples are drawn inside the view measure.

```lean
/-- Paper inputs for Theorem 6, excluding sampled verifier coins. -/
structure AIRPaperProtocol3Setup
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F_base : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  fieldSetup : AIRPaperFieldSetup Ksplit air D
  querySetup :
    AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D
```

The verifier coins record both challenge rounds and the ordered DEEP and FRI queries. The full view is a pure-IOP view. Its commitment field records the four oracle-submission stages and does not model hashes or authentication paths. It exposes only the values selected by the ordered queries.

```lean
structure AIRProtocol3VerifierCoins where
  air_challenges : AIRChallenges (AIRProtocolField p e)
  deep_queries : Fin n_F → Q_F
  protocol2_lambda : GaloisField p e
  fri_queries : Fin n_D → Q_D

structure AIRProtocol3FullVerifierView where
  commitments : AIRProtocol3IOPCommitments M d
  verifier_coins : AIRProtocol3VerifierCoins p e Q_F Q_D n_F n_D
  query_and_quotient_values : AIRProtocol3QueryOpenings p e M d n_F n_D
  protocol2_transcript : AIRProtocol3Protocol2View p e n_D
```

The complete randomizer state is sampled before the AIR challenge. The honest execution retains the resulting witness polynomials, then constructs quotient data indexed by those exact polynomials. The oracle-submission markers separate the witness, quotient, mask, and Protocol 2 component stages without adding a cryptographic commitment assumption to the paper's IOP theorem.

Protocol 2 receives extension-field oracle polynomials directly. Its degree budget is `ceil((d + 1) * h / d)`, separate from the AIR masking budget `h`. The public theorem states the bound needed for its two-component decomposition. The complete mask is sampled before the batching challenge. A binary FRI schedule starts at the embedded paper domain, defines each next domain as the exact square image, and proves two-point fibers with cardinality halving. It also proves the degree bound after every fold and ends with a constant polynomial. Each query path records membership for the current point, its antipode, and the squared point in the next domain.

The public theorem samples a safe query realization inside the view measure. Its supports are exactly the points reached by the ordered query sequences. For each realization, the simulator reconstructs the public quotient claims and Lagrange-interpolates bounded component polynomials. It does not receive a witness or a quotient-component provider.

```lean
theorem theorem6_protocol3_hvzk (...) :
    airProtocol3SampledSimulatorViewMeasure
        queryMeasure airChallengeMeasure protocol2LambdaMeasure
        friSchedule friFoldingChallengeMeasure decomp =
      airProtocol3SampledHonestViewMeasure
        queryMeasure airChallengeMeasure protocol2LambdaMeasure
        friSchedule friFoldingChallengeMeasure decomp w quotientProvider
```

```bash
rg -n "structure AIRPaperProtocol3Setup|structure AIRProtocol3VerifierCoins|structure AIRProtocol3FullVerifierView|def airProtocol3SampledSimulatorViewMeasure|theorem theorem6_protocol3_hvzk" ZkStarks/Theorems/AIRZK.lean
```

```output
1377:structure AIRPaperProtocol3Setup
1485:structure AIRProtocol3VerifierCoins
1700:structure AIRProtocol3FullVerifierView
3160:noncomputable def airProtocol3SampledSimulatorViewMeasure
3190:theorem theorem6_protocol3_hvzk
```

The narrower `theorem6_protocol3_modeled_layer_two_hvzk` remains available for callers that only need the fixed-challenge Layer 2 result.

## Compatibility adapter for AIR quotient measures

`ZkStarks.Lemmas.AIR` contains an older theorem-wrapper interface over `GaloisField p e`. This compatibility surface can consume the paper-shaped law after specialization.

```lean
/-- Compatibility interface for AIR quotient-evaluation measures. -/
structure AIRQuotientMeasureInterface
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) where
  μ_quotient :
    ∀ [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)],
    (w : Fin M → Polynomial (ZMod p)) →
      Measure (QuotientEvaluationSpace p e d_air qs.Q_D)
  h_quotient_witness_independent :
    ∀ [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)],
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_quotient w = μ_quotient w'
  μ_joint :
    ∀ [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)],
    (w : Fin M → Polynomial (ZMod p)) →
      Measure (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)
  h_joint_witness_independent :
    ∀ [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)],
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_joint w = μ_joint w'
```

The corresponding theorem simply packages Lemma 1 witness uniformity plus the supplied quotient/joint independence.

```lean
structure AIRWitnessQuotientZK
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (q_interface : AIRQuotientMeasureInterface H hdeg M d_air n_F n_D qs h_bound) where
  h_witness_uniform :
    ∀ (w : Fin M → Polynomial (ZMod p)), ∀ (i : Fin M),
      EvaluationsUniform H (w i) qs.Q_F hdeg
  h_quotient_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      q_interface.μ_quotient w = q_interface.μ_quotient w'
  h_joint_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      q_interface.μ_joint w = q_interface.μ_joint w'
```

```bash
rg -n "structure AIRQuotientMeasureInterface|structure AIRWitnessQuotientZK|theorem air_witness_quotient_zk" ZkStarks/Lemmas/AIR.lean
```

```output
215:structure AIRQuotientMeasureInterface
326:structure AIRWitnessQuotientZK
372:theorem air_witness_quotient_zk
```

## Canonical decomposition path

The canonical decomposition path is parallel to the AIR compatibility path, but has a concrete normalized quotient-randomizer law in `ZkStarks.Prob.Canonical`.

```lean
/-- Canonical quotient evaluation space. -/
def CanonicalQuotientSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d : ℕ) (Q_D : Finset (ZMod p)) : Type :=
  Fin (d - 1) → Q_D → GaloisField p e

/-- Joint canonical witness+quotient evaluation space. -/
structure JointCanonicalSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  witness_evals : JointEvaluationSpace p e Q_F M
  quotient_evals : Fin (d - 1) → Q_D → GaloisField p e

/-- Interface for canonical quotient-evaluation measures. -/
structure CanonicalQuotientMeasureInterface
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) where
  μ_quotient :
    (w : Fin M → Polynomial (ZMod p)) →
      Measure (CanonicalQuotientSpace p e d_air qs.Q_D)
  h_quotient_witness_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_quotient w = μ_quotient w'
  μ_joint :
    (w : Fin M → Polynomial (ZMod p)) →
      Measure (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)
  h_joint_witness_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_joint w = μ_joint w'
```

The concrete normalized implementation has exact witness marginal compatibility because the quotient side has total mass one.

```lean
/-- Canonical quotient-measure interface using a normalized quotient randomizer law. -/
def canonicalNormalizedRandomizerQuotientMeasureInterface
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    CanonicalQuotientMeasureInterface H hdeg M d_air n_F n_D qs h_bound

/-- The normalized canonical interface satisfies exact marginal compatibility. -/
def canonicalNormalizedRandomizerMarginalCompatibility
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    CanonicalMarginalCompatibility H hdeg M d_air n_F n_D qs h_bound
```

The theorem wrapper exposes the concrete normalized implementation.

```lean
/-- Concrete canonical Layer 2 implementation using the normalized quotient-randomizer law. -/
def canonical_normalized_randomizer_layer_two_implementation :
    CanonicalLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound

/-- Instantiate all canonical theorem-layer results using the concrete implementation. -/
def canonical_instantiate_normalized_randomizer_layer_two :
    CanonicalLayerTwoZKResults
      (canonical_normalized_randomizer_layer_two_implementation
        (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        (n_F := n_F) (n_D := n_D) (qs := qs) (h_bound := h_bound))
```

```bash
rg -n "def CanonicalQuotientSpace|structure JointCanonicalSpace|structure CanonicalQuotientMeasureInterface|def canonicalNormalizedRandomizerQuotientMeasureInterface|def canonicalNormalizedRandomizerMarginalCompatibility|def canonical_normalized_randomizer_layer_two_implementation|def canonical_instantiate_normalized_randomizer_layer_two" ZkStarks/Lemmas/Canonical.lean ZkStarks/Prob/Canonical.lean ZkStarks/Theorems/CanonicalZK.lean | sort
```

```output
ZkStarks/Lemmas/Canonical.lean:128:def CanonicalQuotientSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
ZkStarks/Lemmas/Canonical.lean:136:structure JointCanonicalSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
ZkStarks/Lemmas/Canonical.lean:166:structure CanonicalQuotientMeasureInterface
ZkStarks/Prob/Canonical.lean:462:def canonicalNormalizedRandomizerQuotientMeasureInterface
ZkStarks/Prob/Canonical.lean:517:def canonicalNormalizedRandomizerMarginalCompatibility
ZkStarks/Theorems/CanonicalZK.lean:1007:def canonical_normalized_randomizer_layer_two_implementation
ZkStarks/Theorems/CanonicalZK.lean:1042:def canonical_instantiate_normalized_randomizer_layer_two
```

## Lemma 5 and Theorem 8 through Lagrange decomposition

`ZkStarks.Lemmas.Lagrange` handles the Lagrange decomposition route. The paper-level package records selector/coset assumptions and the decomposition identity `q = Σᵢ Lᵢ qᵢ`.

```lean
/-- Paper-level Lagrange quotient decomposition facts. -/
structure LagrangePaperQuotientDecompositionFacts
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  selectorData : LagrangePaperCosetSelectorData cosets selector_constants
  h_decomposition :
    q = ∑ i : Fin d,
      (lagrangeBasePaperSelectorFromCosets cosets selector_constants i).map
        (algebraMap (ZMod p) (GaloisField p e)) * components i
  h_q_degree :
    q.degree < (lagrangeCosetUnionImage cosets).card
```

The full queried Lagrange transcript explicitly contains DEEP witness values, shifted DEEP witness values, quotient values, and base-domain FRI query fields.

```lean
/-- Full queried transcript shape for the Lagrange version of Lemma 5 / Theorem 8. -/
structure LagrangeFullLayerTwoTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  deep_witness_values : JointEvaluationSpace p e Q_F M
  deep_shifted_witness_values : Fin M → Q_F → GaloisField p e
  deep_quotient_values : Fin d → Q_F → GaloisField p e
  fri_witness_values : Fin M → Q_D → GaloisField p e
  fri_quotient_values : Fin d → Q_D → GaloisField p e

/-- Polynomial source for the full queried Lagrange transcript. -/
structure LagrangeFullLayerTwoPolynomialSource
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ) where
  witness_polys : Fin M → Polynomial (ZMod p)
  quotient_components : Fin d → Polynomial (GaloisField p e)
```

The public theorem package combines the witness-layer result with the full projected transcript equality.

```lean
/-- Strengthened public Theorem 8 package for the modeled full queried transcript. -/
structure LagrangeFullProtocolZK
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (g : GaloisField p e)
    (Q_all Q_quot : Finset (GaloisField p e))
    ... where
  h_witness_layer :
    LagrangeProtocolZK p e H hdeg M d n_F n_D qs h_bound
  h_full_projected_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure ... =
        lagrangeFullLayerTwoHonestProjectedProbabilityMeasure ... w
```

The paper-numbered alias is the audit endpoint for Theorem 8. Its assumptions stay at the same abstraction level as the paper: query bounds, shifted-query trace avoidance, degree/randomizer bounds, and the Lagrange decomposition facts.

```lean
/-- Public paper-facing Theorem 8 alias. -/
theorem theorem8_lagrange_modeled_hvzk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (g : GaloisField p e)
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts : LagrangePaperQuotientDecompositionFacts q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK ...
```

```bash
rg -n "structure LagrangePaperQuotientDecompositionFacts|structure LagrangeFullLayerTwoTranscript|structure LagrangeFullLayerTwoPolynomialSource|structure LagrangeFullProtocolZK|theorem theorem8_lagrange_modeled_hvzk" ZkStarks/Lemmas/Lagrange.lean
```

```output
2133:structure LagrangePaperQuotientDecompositionFacts
3345:structure LagrangeFullLayerTwoTranscript
3384:structure LagrangeFullLayerTwoPolynomialSource
4484:structure LagrangeFullProtocolZK
5315:theorem theorem8_lagrange_modeled_hvzk
```

## Main paper theorem composition

The key composition pattern is the same throughout the repository:

1. Lemma 1 (Extension field evaluation) proves randomized witness evaluations are uniform and witness-independent.
2. Lemma 3 (Quotient components), or the Lagrange selector decomposition, shows the quotient fields are deterministic functions of a masked/enlarged witness source.
3. Lemma 2 (Decoupling Lemma) and the deterministic transcript pushforward theorem transport distribution equality through Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) maps.
4. Theorem wrappers expose paper-numbered aliases for Theorem 4, Theorem 6, and Theorem 8.

The theorem aliases are intentionally short. They are not separate mathematical assumptions; they package the lower-level declarations into the paper-facing API.

```lean
def paperFacingEntryPoints : List String :=
  [ "ZkStarks.theorem4_protocol1_toy_iop_hvzk",
    "ZkStarks.theorem6_protocol3_hvzk",
    "ZkStarks.theorem8_lagrange_modeled_hvzk" ]
```

```bash
rg -n "theorem theorem4_protocol1_toy_iop_hvzk|theorem theorem6_protocol3_hvzk|theorem theorem8_lagrange_modeled_hvzk|theorem deterministic_simulator_correct_of_pretranscript_eq" ZkStarks/Theorems/ToyZK.lean ZkStarks/Theorems/AIRZK.lean ZkStarks/Lemmas/Lagrange.lean ZkStarks/Lemmas/Decoupling.lean | sort
```

```output
ZkStarks/Lemmas/Decoupling.lean:1625:theorem deterministic_simulator_correct_of_pretranscript_eq
ZkStarks/Lemmas/Lagrange.lean:5315:theorem theorem8_lagrange_modeled_hvzk
ZkStarks/Theorems/AIRZK.lean:3190:theorem theorem6_protocol3_hvzk
ZkStarks/Theorems/ToyZK.lean:732:theorem theorem4_protocol1_toy_iop_hvzk
```

## Audit checks

The walkthrough avoids proof bodies by construction: the Lean snippets above are declaration sketches only. The repository itself is checked by Lean, and the command below is the reproducible build check for the paper-facing import surface.

```bash
lake build
```

```output
Build completed successfully (3142 jobs).
```
