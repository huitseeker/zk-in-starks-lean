module
public import Mathlib.MeasureTheory.Measure.Prod
public import ZkStarks.Basics
public import ZkStarks.ExtensionField
public import ZkStarks.Prob.Uniform
public import ZkStarks.Lemmas.Evaluation
public import ZkStarks.Lemmas.AIR
public import ZkStarks.Lemmas.AIRSemantics
public section
@[expose] section

/-! # AIR Quotient Randomizer Foundations

This module provides the honest lower-layer objects that are already available for the
AIR quotient side:

- quotient randomizer spaces over the extension field
- quotient evaluation maps and their pushforward measures
- a joint witness-plus-quotient randomizer space
- a joint transcript map that reuses the existing witness-evaluation machinery
- projection identities relating that joint transcript map back to the witness-only model

What this module intentionally does **not** claim yet:

- a concrete `AIRQuotientMeasureInterface` instance
- witness-independence of quotient evaluations
- `AIRMarginalCompatibility`

Those stronger statements still require real AIR constraint-system semantics tying quotient
polynomials to valid witnesses. The constructions here are auxiliary randomizer-pushforward
laws, not the final protocol semantics.

See `ZkStarks.Lemmas.AIRSemantics` and `ZkStarks.Prob.AIRPaper` for the paper-sourced
path:
- the overall AIR constraint expression from Protocol 3 (IOP for AIR using DEEP-ALI)
- quotient witnesses carrying `Z_H(X) * q(X)` and `q(X) = Σ X^(j-1) q_j(X^d)`
- the deterministic Layer 2 query transcript map induced by such quotient data
- the paper-shaped Layer 2 transcript measure as a pushforward of `Qbar`
  randomized witness values
-/

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

/-- Bounded-degree quotient polynomials over the extension field. -/
def QuotientPolynomialSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (H_card : ℕ) : Type :=
  { poly : Polynomial (GaloisField p e) // poly.degree < H_card }

/-- A quotient randomizer assigns one bounded-degree quotient component to each AIR slot. -/
def QuotientRandomizerSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (d_air H_card : ℕ) : Type :=
  Fin d_air → QuotientPolynomialSpace p e H_card

instance quotientPolynomialSpaceMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {H_card : ℕ} :
    MeasurableSpace (QuotientPolynomialSpace p e H_card) :=
  ⊤

instance quotientPolynomialSpaceDiscrete
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {H_card : ℕ} :
    DiscreteMeasurableSpace (QuotientPolynomialSpace p e H_card) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Quotient evaluation transcripts are treated as discrete finite-function data. -/
instance quotientEvaluationSpaceMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (QuotientEvaluationSpace p e d_air Q_D) :=
  ⊤

instance quotientEvaluationSpaceDiscrete
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (QuotientEvaluationSpace p e d_air Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

instance quotientRandomizerSpaceMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air H_card : ℕ} :
    MeasurableSpace (QuotientRandomizerSpace p e d_air H_card) :=
  ⊤

instance quotientRandomizerSpaceDiscrete
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air H_card : ℕ} :
    DiscreteMeasurableSpace (QuotientRandomizerSpace p e d_air H_card) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The canonical embedding of the base field into the extension field. -/
def embedBaseToExtension
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] (z : ZMod p) : GaloisField p e :=
  algebraMap (ZMod p) (GaloisField p e) z

/-- Evaluate each quotient component at each query point in `Q_D`. -/
def quotientEvaluationMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)} :
    QuotientRandomizerSpace p e d_air H_card → QuotientEvaluationSpace p e d_air Q_D :=
  fun q_randomizers i z =>
    let q_i : Polynomial (GaloisField p e) := (q_randomizers i).1
    q_i.eval (embedBaseToExtension z.1)

lemma measurable_quotientEvaluationMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)} :
    Measurable (@quotientEvaluationMap p _ e _ d_air H_card Q_D) := by
  simpa using (Measurable.of_discrete :
    Measurable (@quotientEvaluationMap p _ e _ d_air H_card Q_D))

/-- Count/product law on quotient randomizers.

This is an auxiliary randomizer measure: each bounded-degree quotient component is sampled
independently with counting measure. It is not yet the AIR quotient law induced by the
constraint system. -/
def quotientRandomizerUniformCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air H_card : ℕ} :
    Measure (QuotientRandomizerSpace p e d_air H_card) :=
  Measure.count

/-- Pushforward of the auxiliary quotient randomizer law through `quotientEvaluationMap`. -/
def airRandomQuotientEvaluationCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)} :
    Measure (QuotientEvaluationSpace p e d_air Q_D) :=
  Measure.map
    (quotientEvaluationMap (d_air := d_air) (H_card := H_card) (Q_D := Q_D))
    (quotientRandomizerUniformCountingMeasure (d_air := d_air) (H_card := H_card))

/-- Product randomizer space for witness randomizers and auxiliary quotient randomizers. -/
def JointRandomizerSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M hdeg d_air H_card : ℕ) : Type :=
  (Fin M → PolynomialsDegreeLt p hdeg) × QuotientRandomizerSpace p e d_air H_card

instance jointRandomizerSpaceMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ} :
    MeasurableSpace (JointRandomizerSpace p e M hdeg d_air H_card) :=
  ⊤

instance jointRandomizerSpaceDiscrete
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ} :
    DiscreteMeasurableSpace (JointRandomizerSpace p e M hdeg d_air H_card) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Projection to the witness randomizer component. -/
def projectJointToWitnessRandomizers
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ} :
    JointRandomizerSpace p e M hdeg d_air H_card → (Fin M → PolynomialsDegreeLt p hdeg) :=
  Prod.fst

/-- Projection to the quotient randomizer component. -/
def projectJointToQuotientRandomizers
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ} :
    JointRandomizerSpace p e M hdeg d_air H_card → QuotientRandomizerSpace p e d_air H_card :=
  Prod.snd

/-- Auxiliary product law on witness randomizers and quotient randomizers. -/
def jointRandomizerUniformCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ} :
    Measure (JointRandomizerSpace p e M hdeg d_air H_card) :=
  Measure.count

/-- Project the enriched transcript back to its quotient-evaluation component. -/
def projectToQuotientOnly
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d_air : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    JointWitnessQuotientSpace p e M d_air Q_F Q_D → QuotientEvaluationSpace p e d_air Q_D :=
  fun t => t.quotient_evals

lemma measurable_projectToWitnessOnly
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d_air : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    Measurable (@projectToWitnessOnly p _ e _ M d_air Q_F Q_D) := by
  simpa using (Measurable.of_discrete :
    Measurable (@projectToWitnessOnly p _ e _ M d_air Q_F Q_D))

lemma measurable_projectToQuotientOnly
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d_air : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    Measurable (@projectToQuotientOnly p _ e _ M d_air Q_F Q_D) := by
  simpa using (Measurable.of_discrete :
    Measurable (@projectToQuotientOnly p _ e _ M d_air Q_F Q_D))

section JointConstruction

variable {H : Finset (ZMod p)} {hdeg : ℕ} {M d_air n_F n_D : ℕ}
variable (qs : QuerySet' p e H hdeg n_F n_D)

/-- Joint transcript map built from the existing witness-evaluation sampler and the auxiliary
quotient randomizer sampler. -/
def jointEvaluationMap
    (w : Fin M → Polynomial (ZMod p)) :
    JointRandomizerSpace p e M hdeg d_air H.card →
      JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D :=
  fun r =>
    { witness_evals :=
        jointRandomizedWitnessEvaluationFun (h := hdeg) H w qs.Q_F r.1
      quotient_evals :=
        quotientEvaluationMap (Q_D := qs.Q_D) (H_card := H.card) r.2 }

lemma measurable_jointEvaluationMap
    (w : Fin M → Polynomial (ZMod p)) :
    Measurable (@jointEvaluationMap p _ e _ H hdeg M d_air n_F n_D qs w) := by
  simpa using (Measurable.of_discrete :
    Measurable (@jointEvaluationMap p _ e _ H hdeg M d_air n_F n_D qs w))

/-- Pushforward of the auxiliary product randomizer law through `jointEvaluationMap`. -/
def airIndependentRandomizerJointCountingMeasure
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D) :=
  Measure.map
    (@jointEvaluationMap p _ e _ H hdeg M d_air n_F n_D qs w)
    (jointRandomizerUniformCountingMeasure (p := p) (e := e) (M := M) (hdeg := hdeg)
      (d_air := d_air) (H_card := H.card))

lemma projectToWitnessOnly_jointEvaluationMap
    (w : Fin M → Polynomial (ZMod p)) :
    (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
        projectToWitnessOnly (jointEvaluationMap (qs := qs) w r)) =
      (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
        jointRandomizedWitnessEvaluationFun (h := hdeg) H w qs.Q_F r.1) := by
  funext r
  rfl

lemma projectToQuotientOnly_jointEvaluationMap
    (w : Fin M → Polynomial (ZMod p)) :
    (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
        projectToQuotientOnly (jointEvaluationMap (qs := qs) w r)) =
      (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
        quotientEvaluationMap (Q_D := qs.Q_D) (H_card := H.card) r.2) := by
  funext r
  rfl

/-- Projection of the auxiliary joint transcript law to the witness component reduces to the
corresponding pushforward along the witness-side factor map. This is a real measure identity,
but it stops short of `AIRMarginalCompatibility` because the source product law is not yet the
protocol's final witness+quotient randomizer law. -/
lemma map_projectToWitnessOnly_airIndependentRandomizerJointCountingMeasure
    (w : Fin M → Polynomial (ZMod p)) :
    Measure.map (@projectToWitnessOnly p _ e _ M d_air qs.Q_F qs.Q_D)
        (@airIndependentRandomizerJointCountingMeasure p _ e _ H hdeg M d_air n_F n_D qs w) =
      Measure.map
        (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
          jointRandomizedWitnessEvaluationFun (h := hdeg) H w qs.Q_F r.1)
        (@jointRandomizerUniformCountingMeasure p _ e _ M hdeg d_air H.card) := by
  rw [airIndependentRandomizerJointCountingMeasure, Measure.map_map]
  · change
      Measure.map
        (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
          projectToWitnessOnly (jointEvaluationMap (qs := qs) w r))
        (@jointRandomizerUniformCountingMeasure p _ e _ M hdeg d_air H.card) =
        Measure.map
          (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
            jointRandomizedWitnessEvaluationFun (h := hdeg) H w qs.Q_F r.1)
          (@jointRandomizerUniformCountingMeasure p _ e _ M hdeg d_air H.card)
    rw [projectToWitnessOnly_jointEvaluationMap (qs := qs) w]
  · exact measurable_projectToWitnessOnly
  · exact @measurable_jointEvaluationMap p _ e _ H hdeg M d_air n_F n_D qs w

/-- The analogous projection identity for the quotient component. -/
lemma map_projectToQuotientOnly_airIndependentRandomizerJointCountingMeasure
    (w : Fin M → Polynomial (ZMod p)) :
    Measure.map (@projectToQuotientOnly p _ e _ M d_air qs.Q_F qs.Q_D)
        (@airIndependentRandomizerJointCountingMeasure p _ e _ H hdeg M d_air n_F n_D qs w) =
      Measure.map
        (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
          quotientEvaluationMap (Q_D := qs.Q_D) (H_card := H.card) r.2)
        (@jointRandomizerUniformCountingMeasure p _ e _ M hdeg d_air H.card) := by
  rw [airIndependentRandomizerJointCountingMeasure, Measure.map_map]
  · change
      Measure.map
        (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
          projectToQuotientOnly (jointEvaluationMap (qs := qs) w r))
        (@jointRandomizerUniformCountingMeasure p _ e _ M hdeg d_air H.card) =
        Measure.map
          (fun r : JointRandomizerSpace p e M hdeg d_air H.card =>
            quotientEvaluationMap (Q_D := qs.Q_D) (H_card := H.card) r.2)
          (@jointRandomizerUniformCountingMeasure p _ e _ M hdeg d_air H.card)
    rw [projectToQuotientOnly_jointEvaluationMap (qs := qs) w]
  · exact measurable_projectToQuotientOnly
  · exact @measurable_jointEvaluationMap p _ e _ H hdeg M d_air n_F n_D qs w

end JointConstruction

end ZkStarks
