module
public import Mathlib.MeasureTheory.Measure.Prod
public import ZkStarks.Lemmas.Canonical
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Paper-shaped Canonical quotient-randomizer measures

The canonical decomposition path in the paper differs from the AIR/FFT path:
the quotient-component transcript is masked by independent canonical quotient
randomizers. This file provides that concrete randomizer-pushforward law and
uses it to instantiate `CanonicalQuotientMeasureInterface`.

The construction is intentionally measure-level only. It does not claim a
soundness theorem or a production FRI implementation.
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

section CanonicalRandomizers

/-- Bounded-degree canonical quotient component polynomial over the extension field. -/
abbrev CanonicalQuotientPolynomialSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (H_card : ℕ) : Type :=
  Polynomial.degreeLT (GaloisField p e) H_card

/-- Independent canonical quotient randomizers, one for each modeled component. -/
def CanonicalQuotientRandomizerSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d_air H_card : ℕ) : Type :=
  Fin (d_air - 1) → CanonicalQuotientPolynomialSpace p e H_card

instance canonicalQuotientPolynomialSpaceMeasurableSpace
    {H_card : ℕ} :
    MeasurableSpace (CanonicalQuotientPolynomialSpace p e H_card) :=
  ⊤

instance canonicalQuotientPolynomialSpaceDiscrete
    {H_card : ℕ} :
    DiscreteMeasurableSpace (CanonicalQuotientPolynomialSpace p e H_card) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

instance canonicalQuotientPolynomialSpaceInhabited
    {H_card : ℕ} :
    Inhabited (CanonicalQuotientPolynomialSpace p e H_card) :=
  ⟨0⟩

instance canonicalQuotientPolynomialSpaceFintype
    {H_card : ℕ} :
    Fintype (CanonicalQuotientPolynomialSpace p e H_card) :=
  Fintype.ofEquiv (Fin H_card → GaloisField p e)
    (Polynomial.degreeLTEquiv (GaloisField p e) H_card).toEquiv.symm

instance canonicalQuotientRandomizerSpaceMeasurableSpace
    {d_air H_card : ℕ} :
    MeasurableSpace (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
  ⊤

instance canonicalQuotientRandomizerSpaceDiscrete
    {d_air H_card : ℕ} :
    DiscreteMeasurableSpace (CanonicalQuotientRandomizerSpace p e d_air H_card) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

instance canonicalQuotientRandomizerSpaceInhabited
    {d_air H_card : ℕ} :
    Inhabited (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
  ⟨fun _ => 0⟩

instance canonicalQuotientRandomizerSpaceFintype
    {d_air H_card : ℕ} :
    Fintype (CanonicalQuotientRandomizerSpace p e d_air H_card) := by
  unfold CanonicalQuotientRandomizerSpace
  infer_instance

instance canonicalQuotientSpaceMeasurableSpace
    {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D) :=
  ⊤

instance canonicalQuotientSpaceDiscrete
    {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (CanonicalQuotientSpace p e d_air Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Embed a base-field query into the canonical extension field. -/
def canonicalEmbedBaseToExtension (z : ZMod p) : GaloisField p e :=
  algebraMap (ZMod p) (GaloisField p e) z

/-- Evaluate canonical quotient randomizer components at the paper's base-domain queries. -/
def canonicalQuotientRandomizerEvaluationMap
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)} :
    CanonicalQuotientRandomizerSpace p e d_air H_card →
      CanonicalQuotientSpace p e d_air Q_D :=
  fun t i z =>
    let t_i : Polynomial (GaloisField p e) := (t i).1
    t_i.eval (canonicalEmbedBaseToExtension z.1)

/-- Counting law on the independent canonical quotient randomizers. -/
def canonicalQuotientRandomizerCountingMeasure
    {d_air H_card : ℕ} :
    Measure (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
  Measure.count

/-- Normalized counting law on the independent canonical quotient randomizers. -/
def canonicalQuotientRandomizerProbabilityMeasure
    {d_air H_card : ℕ} :
    Measure (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
  let card := Fintype.card (CanonicalQuotientRandomizerSpace p e d_air H_card)
  (card : ENNReal)⁻¹ • Measure.count

lemma canonicalQuotientRandomizerProbabilityMeasure_isProbabilityMeasure
    {d_air H_card : ℕ} :
    IsProbabilityMeasure
      (canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card)) := by
  constructor
  rw [canonicalQuotientRandomizerProbabilityMeasure, smul_apply]
  have h_card_pos :
      0 < Fintype.card (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
    Fintype.card_pos_iff.mpr inferInstance
  have h_card_ne_top :
      ((Fintype.card (CanonicalQuotientRandomizerSpace p e d_air H_card) : ℕ) :
          ENNReal) ≠ ⊤ := by
    simp
  simpa using ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.ne_of_gt h_card_pos) h_card_ne_top

/-- The normalized canonical quotient-randomizer law has total mass one. -/
lemma canonicalQuotientRandomizerProbabilityMeasure_univ
    {d_air H_card : ℕ} :
    canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) Set.univ = 1 := by
  have : IsProbabilityMeasure
      (canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card)) :=
    canonicalQuotientRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H_card)
  exact measure_univ

/-- Canonical quotient-evaluation law induced by the independent quotient randomizers. -/
def canonicalQuotientRandomizerEvaluationCountingMeasure
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    Measure (CanonicalQuotientSpace p e d_air Q_D) :=
  Measure.map
    (canonicalQuotientRandomizerEvaluationMap
      (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D))
    (canonicalQuotientRandomizerCountingMeasure (p := p) (e := e)
      (d_air := d_air) (H_card := H_card))

/-- Normalized canonical quotient-evaluation law induced by independent quotient
randomizers. -/
def canonicalQuotientRandomizerEvaluationProbabilityMeasure
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    Measure (CanonicalQuotientSpace p e d_air Q_D) :=
  Measure.map
    (canonicalQuotientRandomizerEvaluationMap
      (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D))
    (canonicalQuotientRandomizerProbabilityMeasure (p := p) (e := e)
      (d_air := d_air) (H_card := H_card))

lemma canonicalQuotientRandomizerEvaluationProbabilityMeasure_isProbabilityMeasure
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    IsProbabilityMeasure
      (canonicalQuotientRandomizerEvaluationProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)) := by
  have : IsProbabilityMeasure
      (canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card)) :=
    canonicalQuotientRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H_card)
  change IsProbabilityMeasure
    (Measure.map
      (canonicalQuotientRandomizerEvaluationMap
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D))
      (canonicalQuotientRandomizerProbabilityMeasure (p := p) (e := e)
        (d_air := d_air) (H_card := H_card)))
  infer_instance

/-- The normalized canonical quotient-evaluation law has total mass one. -/
lemma canonicalQuotientRandomizerEvaluationProbabilityMeasure_univ
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    canonicalQuotientRandomizerEvaluationProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)
        Set.univ = 1 := by
  have : IsProbabilityMeasure
      (canonicalQuotientRandomizerEvaluationProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)) :=
    canonicalQuotientRandomizerEvaluationProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)
  exact measure_univ

/-- Pair witness evaluations with canonical quotient evaluations into the enriched
canonical Layer 2 transcript type. -/
def canonicalPairToJoint
    {M d_air : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    JointEvaluationSpace p e Q_F M × CanonicalQuotientSpace p e d_air Q_D →
      JointCanonicalSpace p e M d_air Q_F Q_D :=
  fun x =>
    { witness_evals := x.1
      quotient_evals := x.2 }

/-- Concrete paper-shaped canonical joint measure: witness randomizers and
canonical quotient randomizers are sampled independently, then paired into the
Layer 2 transcript. -/
def canonicalIndependentRandomizerJointCountingMeasure
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)] :
    Measure (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D) :=
  Measure.map
    (canonicalPairToJoint (p := p) (e := e)
      (M := M) (d_air := d_air) (Q_F := qs.Q_F) (Q_D := qs.Q_D))
    ((jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg).prod
      (canonicalQuotientRandomizerEvaluationCountingMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)))

/-- Canonical joint measure with the quotient-randomizer side normalized.

The witness side intentionally remains the existing unnormalized
`jointRandomizedWitnessEvaluationCountingMeasure`, so projection to the witness component
is exact rather than scaled. -/
def canonicalNormalizedQuotientJointProbabilityMeasure
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)] :
    Measure (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D) :=
  Measure.map
    (canonicalPairToJoint (p := p) (e := e)
      (M := M) (d_air := d_air) (Q_F := qs.Q_F) (Q_D := qs.Q_D))
    ((jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg).prod
      (canonicalQuotientRandomizerEvaluationProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)))

/-- Pairing and then projecting to the witness component is the first projection
on the product source. -/
lemma projectCanonicalToWitness_comp_canonicalPairToJoint
    {M d_air : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    (fun x : JointEvaluationSpace p e Q_F M × CanonicalQuotientSpace p e d_air Q_D =>
        projectCanonicalToWitness
          (canonicalPairToJoint (p := p) (e := e)
            (M := M) (d_air := d_air) (Q_F := Q_F) (Q_D := Q_D) x)) =
      Prod.fst := by
  funext x
  rfl

/-- The unnormalized canonical joint randomizer law projects to the witness law
scaled by the total mass of the quotient-randomizer evaluation law.

This is the precise marginal statement for counting measures. Exact
`CanonicalMarginalCompatibility` requires a normalized quotient-randomizer law
or an additional proof that this quotient mass is `1`. -/
theorem map_projectCanonicalToWitness_canonicalIndependentRandomizerJointCountingMeasure
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [DiscreteMeasurableSpace
      (JointEvaluationSpace p e qs.Q_F M × CanonicalQuotientSpace p e d_air qs.Q_D)]
    [SFinite (canonicalQuotientRandomizerEvaluationCountingMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D))] :
    Measure.map projectCanonicalToWitness
        (canonicalIndependentRandomizerJointCountingMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
          qs w) =
      (canonicalQuotientRandomizerEvaluationCountingMeasure
          (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)
          Set.univ) •
        jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg := by
  rw [canonicalIndependentRandomizerJointCountingMeasure, Measure.map_map]
  · change
      Measure.map
          (fun x : JointEvaluationSpace p e qs.Q_F M ×
              CanonicalQuotientSpace p e d_air qs.Q_D =>
            projectCanonicalToWitness
              (canonicalPairToJoint (p := p) (e := e)
                (M := M) (d_air := d_air) (Q_F := qs.Q_F) (Q_D := qs.Q_D) x))
          ((jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg).prod
            (canonicalQuotientRandomizerEvaluationCountingMeasure
              (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D))) =
        (canonicalQuotientRandomizerEvaluationCountingMeasure
            (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)
            Set.univ) •
          jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg
    rw [projectCanonicalToWitness_comp_canonicalPairToJoint]
    exact Measure.map_fst_prod
  · exact Measurable.of_discrete
  · exact Measurable.of_discrete

/-- The normalized canonical joint randomizer law has the exact witness marginal. -/
theorem map_projectCanonicalToWitness_canonicalNormalizedQuotientJointProbabilityMeasure
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [DiscreteMeasurableSpace
      (JointEvaluationSpace p e qs.Q_F M × CanonicalQuotientSpace p e d_air qs.Q_D)]
    [SFinite (canonicalQuotientRandomizerEvaluationProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D))] :
    Measure.map projectCanonicalToWitness
        (canonicalNormalizedQuotientJointProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
          qs w) =
        jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg := by
  rw [canonicalNormalizedQuotientJointProbabilityMeasure, Measure.map_map]
  · change
      Measure.map
          (fun x : JointEvaluationSpace p e qs.Q_F M ×
              CanonicalQuotientSpace p e d_air qs.Q_D =>
            projectCanonicalToWitness
              (canonicalPairToJoint (p := p) (e := e)
                (M := M) (d_air := d_air) (Q_F := qs.Q_F) (Q_D := qs.Q_D) x))
          ((jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg).prod
            (canonicalQuotientRandomizerEvaluationProbabilityMeasure
              (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D))) =
        jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg
    rw [projectCanonicalToWitness_comp_canonicalPairToJoint]
    have : IsProbabilityMeasure
        (canonicalQuotientRandomizerEvaluationProbabilityMeasure
          (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)) :=
      canonicalQuotientRandomizerEvaluationProbabilityMeasure_isProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · exact Measurable.of_discrete
  · exact Measurable.of_discrete

/-- The canonical quotient-randomizer law is independent of the witness because
it does not use the witness. -/
theorem canonicalQuotientRandomizerEvaluationCountingMeasure_witness_independent
    {H : Finset (ZMod p)} {M d_air n_F n_D hdeg : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (_w _w' : Fin M → Polynomial (ZMod p)) :
    (canonicalQuotientRandomizerEvaluationCountingMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)) =
      canonicalQuotientRandomizerEvaluationCountingMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D) := by
  rfl

/-- The concrete canonical joint randomizer law is witness-independent by
Lemma 1 (Extension field evaluation)
on the witness component and by independence of the quotient-randomizer source. -/
theorem canonicalIndependentRandomizerJointCountingMeasure_witness_independent
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (w w' : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)] :
    canonicalIndependentRandomizerJointCountingMeasure
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs w =
      canonicalIndependentRandomizerJointCountingMeasure
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs w' := by
  have hw :
      jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg =
        jointRandomizedWitnessEvaluationCountingMeasure H w' qs.Q_F hdeg :=
    jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_card_mul_le
      H w w' qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  rw [canonicalIndependentRandomizerJointCountingMeasure,
    canonicalIndependentRandomizerJointCountingMeasure, hw]

/-- The normalized canonical joint randomizer law is witness-independent. -/
-- span: paper=lem:canonicaldecomposition:evaluation
theorem canonicalNormalizedQuotientJointProbabilityMeasure_witness_independent
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (w w' : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)] :
    canonicalNormalizedQuotientJointProbabilityMeasure
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs w =
      canonicalNormalizedQuotientJointProbabilityMeasure
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs w' := by
  have hw :
      jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg =
        jointRandomizedWitnessEvaluationCountingMeasure H w' qs.Q_F hdeg :=
    jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_card_mul_le
      H w w' qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  rw [canonicalNormalizedQuotientJointProbabilityMeasure,
    canonicalNormalizedQuotientJointProbabilityMeasure, hw]

/-- Concrete canonical quotient-measure interface induced by the paper's
independent quotient randomizers. -/
def canonicalRandomizerQuotientMeasureInterface
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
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
    CanonicalQuotientMeasureInterface H hdeg M d_air n_F n_D qs h_bound where
  μ_quotient := by
    intro _inst w
    exact canonicalQuotientRandomizerEvaluationCountingMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)
  h_quotient_witness_independent := by
    intro _inst w w'
    rfl
  μ_joint := by
    intro _inst w
    exact canonicalIndependentRandomizerJointCountingMeasure
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs w
  h_joint_witness_independent := by
    intro _inst w w'
    exact canonicalIndependentRandomizerJointCountingMeasure_witness_independent
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound w w'

/-- Canonical quotient-measure interface using a normalized quotient randomizer law.

This variant has exact witness marginal compatibility because the quotient
component has total mass `1`. -/
-- span: paper=lem:canonicaldecomposition:evaluation
def canonicalNormalizedRandomizerQuotientMeasureInterface
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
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
    CanonicalQuotientMeasureInterface H hdeg M d_air n_F n_D qs h_bound where
  μ_quotient := by
    intro _inst _w
    exact canonicalQuotientRandomizerEvaluationProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)
  h_quotient_witness_independent := by
    intro _inst _w _w'
    rfl
  μ_joint := by
    intro _inst w
    exact canonicalNormalizedQuotientJointProbabilityMeasure
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs w
  h_joint_witness_independent := by
    intro _inst w w'
    exact canonicalNormalizedQuotientJointProbabilityMeasure_witness_independent
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound w w'

/-- The normalized quotient law inside the concrete canonical interface has
total mass one, for every witness parameter. -/
lemma canonicalNormalizedRandomizerQuotientMeasureInterface_quotient_univ
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    (canonicalNormalizedRandomizerQuotientMeasureInterface
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs h_bound).μ_quotient w Set.univ = 1 := by
  exact canonicalQuotientRandomizerEvaluationProbabilityMeasure_univ
    (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)

/-- The normalized canonical interface satisfies exact marginal compatibility. -/
theorem canonicalNormalizedRandomizerMarginalCompatibility
    {H : Finset (ZMod p)}
    {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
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
    CanonicalMarginalCompatibility H hdeg M d_air n_F n_D qs h_bound
      (canonicalNormalizedRandomizerQuotientMeasureInterface
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs h_bound) where
  h_marginal_compatible := by
    intro w
    exact map_projectCanonicalToWitness_canonicalNormalizedQuotientJointProbabilityMeasure
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs w

end CanonicalRandomizers

end ZkStarks
