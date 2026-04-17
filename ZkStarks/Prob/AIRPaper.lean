import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import ZkStarks.Lemmas.AIRSemantics

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace ZkStarks

/-! # Paper-shaped AIR Layer 2 transcript measures

This module follows the proof shape of Lemma 3 in the paper.

For the FFT-style AIR quotient decomposition, the paper does not introduce an
independent quotient-evaluation law as primitive data. Instead:

1. choose the enlarged splitting-field environment `Qbar`,
2. sample randomized witness values on `Qbar`,
3. reconstruct the queried witness-plus-quotient Layer 2 transcript
   deterministically from those `Qbar` witness values.

The concrete quotient and joint transcript measures are therefore pushforwards of
the `Qbar` witness-value law through the reconstruction map from
`AIRSemantics.lean`.

The remaining mathematical input is a generalized Lemma 1 measure theorem over
the splitting-field `Qbar`: randomized witness values on `Qbar` have a
witness-independent law. Once that is supplied, this file turns it into
witness-independence of the full Layer 2 AIR transcript by deterministic
pushforward.
-/

variable {p : ℕ} [Fact p.Prime]

section MeasurableInstances

variable {K : Type*} [Field K]

/-- Discrete measurable structure for semantic AIR Layer 2 transcripts.

The semantic transcript type is finite in the concrete finite-field instances
used by the paper, but this file only needs a measurable target for pushforwards.
The discrete structure keeps the measure layer independent of a concrete
`Fintype` instance for the splitting field. -/
noncomputable instance airLayerTwoQueryTranscriptMeasurableSpace
    {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRLayerTwoQueryTranscript K M d Q_F Q_D) :=
  ⊤

noncomputable instance airLayerTwoQueryTranscriptDiscreteMeasurableSpace
    {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRLayerTwoQueryTranscript K M d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Quotient-only projection of the semantic AIR Layer 2 transcript. -/
structure AIRLayerTwoQuotientTranscript
    (K : Type*) [Field K] (d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  /-- DEEP-query quotient component values `q_j(z^d)` for `z ∈ Q_F`. -/
  deep_quotient_values : Q_F → Fin d → K
  /-- FRI-query quotient component values `q_j(x)` for `x ∈ Q_D`. -/
  fri_quotient_values : Q_D → Fin d → K

noncomputable instance airLayerTwoQuotientTranscriptMeasurableSpace
    {d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRLayerTwoQuotientTranscript K d Q_F Q_D) :=
  ⊤

noncomputable instance airLayerTwoQuotientTranscriptDiscreteMeasurableSpace
    {d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRLayerTwoQuotientTranscript K d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Project a full semantic Layer 2 transcript to its quotient-component fields. -/
def projectAIRLayerTwoToQuotient
    {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)}
    (t : AIRLayerTwoQueryTranscript K M d Q_F Q_D) :
    AIRLayerTwoQuotientTranscript K d Q_F Q_D where
  deep_quotient_values := fun z => (t.deep_values z).quotient_values
  fri_quotient_values := fun x => (t.fri_values x).quotient_values

end MeasurableInstances

section AIRPaperLayerTwoMeasures

variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
variable {M C : ℕ}
variable {air : AIRConstraintSystem p K M C}
variable {H : Finset (ZMod p)}
variable {g : ZMod p}
variable {Q_F : Finset K}
variable {Q_D : Finset (ZMod p)}

/-- The remaining measure-theoretic input needed by the paper-shaped AIR proof.

This is the generalized Lemma 1 target over the splitting-field environment:
for every witness family, there is a law on randomized witness values over
`Qbar`, and that law is independent of the underlying witness family.

The paper proves the full Layer 2 quotient transcript by applying deterministic
reconstruction to this law; that pushforward step is implemented below. -/
structure AIRQbarWitnessMeasureInterface
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)] where
  /-- Law of randomized witness values on the enlarged paper environment `Qbar`. -/
  μ_bar :
    (w : Fin M → Polynomial (ZMod p)) →
      Measure (data.Qbar → WitnessValueVector K M)
  /-- Generalized Lemma 1 witness-independence over `Qbar`. -/
  h_bar_witness_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_bar w = μ_bar w'

/-- Paper-shaped full Layer 2 AIR transcript law.

This is the concrete replacement for treating `μ_joint` as primitive: the joint
witness-plus-quotient transcript is obtained by pushing the `Qbar` randomized
witness-value law through the deterministic reconstruction map. -/
def airPaperLayerTwoJointMeasure
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D) :=
  Measure.map
    (reconstructLayerTwoTranscriptFromQbar
      (K := K) air H g challenges Q_F Q_D data)
    (bar_interface.μ_bar w)

/-- Paper-shaped quotient-component law, derived as the quotient marginal of the
full Layer 2 transcript law. -/
def airPaperLayerTwoQuotientMeasure
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRLayerTwoQuotientTranscript K air.reducedDegree Q_F Q_D) :=
  Measure.map projectAIRLayerTwoToQuotient
    (airPaperLayerTwoJointMeasure
      (K := K) (air := air) (H := H) (g := g)
      challenges data bar_interface w)

/-- The paper pushforward step: witness-independence on `Qbar` implies
witness-independence of the full queried Layer 2 transcript. -/
theorem airPaperLayerTwoJointMeasure_witness_independent
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w w' : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w =
      airPaperLayerTwoJointMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w' := by
  exact congrArg
    (Measure.map
      (reconstructLayerTwoTranscriptFromQbar
        (K := K) air H g challenges Q_F Q_D data))
    (bar_interface.h_bar_witness_independent w w')

/-- The quotient-component marginal is also witness-independent, because it is a
deterministic projection of the full Layer 2 transcript law. -/
theorem airPaperLayerTwoQuotientMeasure_witness_independent
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w w' : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoQuotientMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w =
      airPaperLayerTwoQuotientMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w' := by
  exact congrArg (Measure.map projectAIRLayerTwoToQuotient)
    (airPaperLayerTwoJointMeasure_witness_independent
      (K := K) (air := air) (H := H) (g := g)
      challenges data bar_interface w w')

/-- The reconstruction map used by the paper-shaped measure layer recovers the
semantic honest Layer 2 transcript when evaluated on the real witness oracle. -/
theorem airPaperLayerTwoReconstruction_recovers_honest_transcript
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    (w : Fin M → Polynomial (ZMod p))
    (qw : AIRQuotientWitness (K := K) air H g w challenges) :
    reconstructLayerTwoTranscriptFromQbar
        (K := K) air H g challenges Q_F Q_D data
        (fun y => witnessEvalAt (K := K) w y.1) =
      layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D :=
  reconstructLayerTwoTranscriptFromQbar_correct
    (K := K) air H g w challenges qw Q_F Q_D data

end AIRPaperLayerTwoMeasures

end ZkStarks
