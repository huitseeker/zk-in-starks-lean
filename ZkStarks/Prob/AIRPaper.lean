module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ZkStarks.Lemmas.AIRSemantics
public import ZkStarks.Lemmas.Evaluation
public import ZkStarks.Lemmas.EnvelopeDescent
public import ZkStarks.Prob.Uniform
public section
@[expose] section

noncomputable section
open scoped BigOperators
open MeasureTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Paper-Shaped AIR Layer 2 Transcript Measures

This module follows the proof shape of Lemma 3 (Quotient components) in the paper.

For the FFT-style AIR quotient decomposition, the paper does not introduce an
independent quotient-evaluation law as primitive data. Instead:

1. choose the enlarged splitting-field environment `Qbar`,
2. sample randomized witness values on `Qbar`,
3. reconstruct the queried witness-plus-quotient Layer 2 transcript
   deterministically from those `Qbar` witness values.

The concrete quotient and joint transcript measures are therefore pushforwards of
the `Qbar` witness-value law through the reconstruction map from
`AIRSemantics.lean`.

The remaining mathematical input is a generalized Lemma 1 (Extension field evaluation) measure theorem over
the splitting-field `Qbar`: randomized witness values on `Qbar` have a
witness-independent law. Once that is supplied, this file turns it into
witness-independence of the full Layer 2 AIR transcript by deterministic
pushforward.

The primary API is generic over the analysis field. `FFTAIRIntegration` connects
these reconstructed laws to actual honest quotient polynomials and supplies
the protocol-field PMF used by Protocol 3.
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

instance airLayerTwoQueryTranscriptCountable
    {p M d : ℕ} {F : Type*} [Field F] [Countable F]
    {QF : Finset F} {QD : Finset (ZMod p)} :
    Countable (AIRLayerTwoQueryTranscript F M d QF QD) := by
  let f := fun v : AIRLayerTwoQueryTranscript F M d QF QD =>
    ((fun z => ((v.deep_values z).witness_values,
      (v.deep_values z).shifted_witness_values, (v.deep_values z).quotient_values)),
      fun x => ((v.fri_values x).witness_values, (v.fri_values x).quotient_values))
  apply Function.Injective.countable (f := f)
  intro a b h
  obtain ⟨hdeep, hfri⟩ := Prod.mk.inj h
  apply AIRLayerTwoQueryTranscript.ext
  · funext z
    obtain ⟨hw, hrest⟩ := Prod.mk.inj (congrFun hdeep z)
    obtain ⟨hs, hq⟩ := Prod.mk.inj hrest
    exact AIRDeepQueryValues.ext hw hs hq
  · funext x
    obtain ⟨hw, hq⟩ := Prod.mk.inj (congrFun hfri x)
    exact AIRFRIQueryValues.ext hw hq

end MeasurableInstances

section GeneralizedLemmaOne

variable {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- The exact correction-interpolation condition needed for generalized
Lemma 1 (Extension field evaluation).

For any two witness polynomials, their evaluation difference on `Qbar` can be
absorbed into the `v_H · r` mask by translating the bounded randomizer. This is
the paper's Lemma 1 (Extension field evaluation) mechanism stated at the level
needed by the measure proof. -/
def QbarWitnessCorrectionInterpolable
    (H : Finset (ZMod p)) (Qbar : Finset K) (h : ℕ) : Prop :=
  ∀ w w' : Polynomial (ZMod p),
    ∃ delta : PolynomialsDegreeLt p h,
      ∀ z : Qbar,
        (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
            delta.val.eval₂ (algebraMap (ZMod p) K) z.1 =
          w.eval₂ (algebraMap (ZMod p) K) z.1 -
            w'.eval₂ (algebraMap (ZMod p) K) z.1

/-- Evaluate a base-field polynomial on the analysis-field query environment. -/
def qbarEvaluation (Qbar : Finset K) (f : Polynomial (ZMod p)) : Qbar → K :=
  fun z => f.eval₂ (algebraMap (ZMod p) K) z.val
lemma qbar_mask_image_eq_full {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (hcorr : QbarWitnessCorrectionInterpolable (p := p) H Qbar h) :
    Set.range (fun r : Polynomial.degreeLT (ZMod p) h => qbarEvaluation Qbar (vanishingPoly H * r.val)) =
      Set.range (qbarEvaluation (p := p) Qbar) := by
  ext v
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨vanishingPoly H * r.val, rfl⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨r, hr⟩ := hcorr f 0
    refine ⟨⟨r.val, Polynomial.mem_degreeLT.mpr r.property⟩, ?_⟩
    funext z
    simpa [qbarEvaluation, Polynomial.eval₂_mul] using hr z
/-- The three actual evaluation images in the paper agree. This is equality
of ranges, without assuming surjectivity onto the whole function space. -/
-- span: paper=eq:air:qbar-evaluation-image
lemma qbar_evaluation_images {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (hcorr : QbarWitnessCorrectionInterpolable (p := p) H Qbar h) :
    Set.range (fun r : Polynomial.degreeLT (ZMod p) h => qbarEvaluation Qbar (vanishingPoly H * r.val)) =
      Set.range (fun f : Polynomial.degreeLT (ZMod p) (H.card + h) => qbarEvaluation Qbar f.val) ∧
    Set.range (fun f : Polynomial.degreeLT (ZMod p) (H.card + h) => qbarEvaluation Qbar f.val) =
      Set.range (qbarEvaluation (p := p) Qbar) := by
  have hfull := qbar_mask_image_eq_full hcorr
  have hbounded : Set.range (fun r : Polynomial.degreeLT (ZMod p) h =>
      qbarEvaluation Qbar (vanishingPoly H * r.val)) ⊆
        Set.range (fun f : Polynomial.degreeLT (ZMod p) (H.card + h) => qbarEvaluation Qbar f.val) := by
    rintro _ ⟨r, rfl⟩
    refine ⟨⟨vanishingPoly H * r.val, Polynomial.mem_degreeLT.mpr ?_⟩, rfl⟩
    rw [Polynomial.degree_mul, vanishingPoly.degree_eq_card]
    simpa only [Nat.cast_add] using
      WithBot.add_lt_add_left (x := (↑H.card : WithBot ℕ)) WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp r.property)
  have hincluded : Set.range (fun f : Polynomial.degreeLT (ZMod p) (H.card + h) =>
      qbarEvaluation Qbar f.val) ⊆ Set.range (qbarEvaluation (p := p) Qbar) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f.val, rfl⟩
  have hmb := Set.Subset.antisymm hbounded (hincluded.trans hfull.symm.le)
  exact ⟨hmb, hmb.symm.trans hfull⟩

/-- Remainder by a monic polynomial preserves evaluation at roots of that polynomial.

This is the generic semantic-field version used by the paper-shaped `Qbar`
correction argument. -/
lemma qbar_eval₂_modByMonic_eq_of_eval₂_eq_zero
    {P f : Polynomial (ZMod p)} {x : K}
    (_hP : P.Monic)
    (hx : P.eval₂ (algebraMap (ZMod p) K) x = 0) :
    (f %ₘ P).eval₂ (algebraMap (ZMod p) K) x =
      f.eval₂ (algebraMap (ZMod p) K) x := by
  have h := congrArg
    (fun poly : Polynomial (ZMod p) =>
      poly.eval₂ (algebraMap (ZMod p) K) x)
    (Polynomial.modByMonic_add_div f P)
  change (f %ₘ P + P * (f /ₘ P)).eval₂
      (algebraMap (ZMod p) K) x =
    f.eval₂ (algebraMap (ZMod p) K) x at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hx, zero_mul, add_zero] at h
  exact h

/-- Paper-shaped correction interpolation from a base-field envelope polynomial
and a pointwise inverse to `v_H` on `Qbar`.

This is the narrow algebraic core needed after constructing the paper's enlarged
environment: if `P` vanishes on `Qbar`, has degree at most `h`, and an inverse
polynomial `vH_inv` satisfies `v_H(z) * vH_inv(z) = 1` on `Qbar`, then every
witness difference is absorbed by translating the degree-`< h` randomizer. -/
theorem qbarWitnessCorrectionInterpolable_of_vanishing_inverse
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    {P vH_inv : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_inv : ∀ z : Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
          vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1) :
    QbarWitnessCorrectionInterpolable (p := p) H Qbar h := by
  intro w w'
  let correction := (w - w') * vH_inv
  let deltaPoly := correction %ₘ P
  have h_delta_degree : deltaPoly.degree < h :=
    (Polynomial.degree_modByMonic_lt correction hP_monic).trans_le hP_degree
  let delta : PolynomialsDegreeLt p h := ⟨deltaPoly, h_delta_degree⟩
  refine ⟨delta, ?_⟩
  intro z
  have h_eval_delta :
      delta.val.eval₂ (algebraMap (ZMod p) K) z.1 =
        correction.eval₂ (algebraMap (ZMod p) K) z.1 := by
    exact qbar_eval₂_modByMonic_eq_of_eval₂_eq_zero
      (K := K) (P := P) (f := correction) hP_monic (hP_vanish z)
  have hinv := h_inv z
  simp [delta, deltaPoly, correction, h_eval_delta, Polynomial.eval₂_mul,
    Polynomial.eval₂_sub] at hinv ⊢
  calc
    (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
        ((w.eval₂ (algebraMap (ZMod p) K) z.1 -
            w'.eval₂ (algebraMap (ZMod p) K) z.1) *
          vH_inv.eval₂ (algebraMap (ZMod p) K) z.1)
        =
          (w.eval₂ (algebraMap (ZMod p) K) z.1 -
              w'.eval₂ (algebraMap (ZMod p) K) z.1) *
            ((vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
              vH_inv.eval₂ (algebraMap (ZMod p) K) z.1) := by ring
    _ = (w.eval₂ (algebraMap (ZMod p) K) z.1 -
          w'.eval₂ (algebraMap (ZMod p) K) z.1) * 1 := by rw [hinv]
    _ = w.eval₂ (algebraMap (ZMod p) K) z.1 -
          w'.eval₂ (algebraMap (ZMod p) K) z.1 := by ring

/-- A complete algebraic certificate that the base-field randomizer mask can
absorb witness differences on `Qbar`. -/
structure QbarVanishingInverseCertificate
    (H : Finset (ZMod p)) (Qbar : Finset K) (h : ℕ) where
  /-- Base-field envelope polynomial that vanishes on `Qbar`. -/
  P : Polynomial (ZMod p)
  /-- The envelope is monic, so remainder reduction has the expected degree bound. -/
  hP_monic : P.Monic
  /-- The envelope fits inside the randomizer degree budget. -/
  hP_degree : P.degree ≤ h
  /-- Every point of `Qbar` is a root of the envelope after base change. -/
  hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0
  /-- A base-field polynomial inverse to `v_H` on `Qbar`. -/
  vH_inv : Polynomial (ZMod p)
  /-- The inverse relation on `Qbar`. -/
  h_inv : ∀ z : Qbar,
    (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
        vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1

/-- Coprimality of the envelope with `v_H` produces the pointwise inverse needed
on `Qbar`. -/
theorem qbar_vanishing_inverse_of_isCoprime
    {H : Finset (ZMod p)} {Qbar : Finset K} {P : Polynomial (ZMod p)}
    (hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_coprime : IsCoprime P (vanishingPoly H)) :
    ∃ vH_inv : Polynomial (ZMod p),
      ∀ z : Qbar,
        (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
            vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1 := by
  rcases h_coprime with ⟨a, b, hbezout⟩
  refine ⟨b, ?_⟩
  intro z
  have h_eval := congrArg
    (fun poly : Polynomial (ZMod p) =>
      poly.eval₂ (algebraMap (ZMod p) K) z.1)
    hbezout
  simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_vanish z] at h_eval
  simpa [mul_comm] using h_eval

/-- Construct the full `Qbar` inverse certificate from an arbitrary base-field
envelope plus a coprimality proof. -/
def qbarVanishingInverseCertificateOfCoprime
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    {P : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_coprime : IsCoprime P (vanishingPoly H)) :
    QbarVanishingInverseCertificate (K := K) H Qbar h :=
  let inv := Classical.choose
    (qbar_vanishing_inverse_of_isCoprime (K := K)
      (H := H) (Qbar := Qbar) hP_vanish h_coprime)
  { P := P
    hP_monic := hP_monic
    hP_degree := hP_degree
    hP_vanish := hP_vanish
    vH_inv := inv
    h_inv := Classical.choose_spec
      (qbar_vanishing_inverse_of_isCoprime (K := K)
        (H := H) (Qbar := Qbar) hP_vanish h_coprime) }

/-- Randomized witness evaluations on an enlarged semantic query environment. -/
def qbarRandomizedWitnessOracle
    {M h : ℕ}
    (H : Finset (ZMod p))
    (Qbar : Finset K)
    (w : Fin M → Polynomial (ZMod p))
    (r : Fin M → PolynomialsDegreeLt p h) :
    Qbar → WitnessValueVector K M :=
  fun z i =>
    (w i).eval₂ (algebraMap (ZMod p) K) z.1 +
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
        (r i).val.eval₂ (algebraMap (ZMod p) K) z.1

/-- Counting-uniform law of randomized witness evaluations on `Qbar`.

This is the paper-shaped Lemma 1 (Extension field evaluation) source law: the randomizer family is sampled
uniformly from all degree `< h` base-field polynomials, one per witness column,
then pushed forward to masked evaluations on `Qbar`. -/
def qbarRandomizedWitnessCountingMeasure
    {M h : ℕ}
    (H : Finset (ZMod p))
    (Qbar : Finset K)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (Qbar → WitnessValueVector K M)]
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (Qbar → WitnessValueVector K M) :=
  Measure.map (qbarRandomizedWitnessOracle H Qbar w)
    (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h))

/-- Normalize the finite witness-mask source before reconstructing the AIR
transcript. Its mass is one for every number of witness columns and mask size. -/
def qbarRandomizedWitnessProbabilityMeasure
    {M h : ℕ} (H : Finset (ZMod p)) (Qbar : Finset K)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (Qbar → WitnessValueVector K M)]
    (w : Fin M → Polynomial (ZMod p)) : Measure (Qbar → WitnessValueVector K M) :=
  (Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal)⁻¹ •
    qbarRandomizedWitnessCountingMeasure (h := h) H Qbar w

lemma qbarRandomizedWitnessProbabilityMeasure_isProbabilityMeasure
    {M h : ℕ} (H : Finset (ZMod p)) (Qbar : Finset K)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (Qbar → WitnessValueVector K M)]
    (w : Fin M → Polynomial (ZMod p)) :
    IsProbabilityMeasure (qbarRandomizedWitnessProbabilityMeasure (h := h) H Qbar w) := by
  let : ∀ _ : Fin M, SigmaFinite (uniformPolynomialCountingMeasure p h) :=
    fun _ => inferInstanceAs (SigmaFinite (Measure.count : Measure (PolynomialsDegreeLt p h)))
  have hsource : IsProbabilityMeasure
      ((Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal)⁻¹ •
        Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h)) := by
    constructor
    rw [smul_apply]
    simp only [Measure.pi_univ, uniformPolynomialCountingMeasure, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, smul_eq_mul]
    have hcard : (∏ _ : Fin M, (Fintype.card (PolynomialsDegreeLt p h) : ENNReal)) =
        (Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal) := by
      simp
    rw [hcard]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [qbarRandomizedWitnessProbabilityMeasure, qbarRandomizedWitnessCountingMeasure,
    ← Measure.map_smul _ Measurable.of_discrete.aemeasurable]
  infer_instance

/-- Translation of every randomizer column by a bounded correction polynomial. -/
def qbarRandomizerTranslation
    {M h : ℕ}
    (delta : Fin M → PolynomialsDegreeLt p h) :
    (Fin M → PolynomialsDegreeLt p h) ≃
      (Fin M → PolynomialsDegreeLt p h) where
  toFun r := fun i => PolynomialsDegreeLt.add (r i) (delta i)
  invFun r := fun i => PolynomialsDegreeLt.sub (r i) (delta i)
  left_inv r := by
    funext i
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]
  right_inv r := by
    funext i
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]

/-- Translation of one bounded-randomizer column. -/
def polynomialDegreeLtTranslation
    {h : ℕ}
    (delta : PolynomialsDegreeLt p h) :
    PolynomialsDegreeLt p h ≃ PolynomialsDegreeLt p h where
  toFun r := PolynomialsDegreeLt.add r delta
  invFun r := PolynomialsDegreeLt.sub r delta
  left_inv r := by
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]
  right_inv r := by
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]

/-- The product source measure for `Qbar` randomizers is invariant under
coordinatewise translation. -/
lemma qbarRandomizerTranslation_map_pi_uniformPolynomialCountingMeasure
    {M h : ℕ}
    (delta : Fin M → PolynomialsDegreeLt p h)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)] :
    Measure.map (qbarRandomizerTranslation (M := M) (h := h) delta)
        (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h)) =
      Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h) := by
  classical
  have h_meas :
      ∀ i : Fin M,
        AEMeasurable (fun r : PolynomialsDegreeLt p h =>
          PolynomialsDegreeLt.add r (delta i)) (uniformPolynomialCountingMeasure p h) := by
    intro i
    exact AEMeasurable.of_discrete
  have h_sigma :
      ∀ i : Fin M,
        SigmaFinite
          (Measure.map
            (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
            (uniformPolynomialCountingMeasure p h)) := by
    intro i
    have : IsFiniteMeasure (uniformPolynomialCountingMeasure p h) := by
      dsimp [uniformPolynomialCountingMeasure]
      infer_instance
    have : IsFiniteMeasure
        (Measure.map
          (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
          (uniformPolynomialCountingMeasure p h)) := by
      exact Measure.isFiniteMeasure_map (uniformPolynomialCountingMeasure p h) _
    infer_instance
  let : ∀ i : Fin M,
      SigmaFinite
        (Measure.map
          (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
          (uniformPolynomialCountingMeasure p h)) := h_sigma
  calc
    Measure.map (qbarRandomizerTranslation (M := M) (h := h) delta)
        (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h))
        =
      Measure.pi (fun i : Fin M =>
        Measure.map
          (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
          (uniformPolynomialCountingMeasure p h)) := by
        simpa [qbarRandomizerTranslation] using
          (Measure.pi_map_pi
            (μ := fun _ : Fin M => uniformPolynomialCountingMeasure p h)
            (f := fun i (r : PolynomialsDegreeLt p h) => PolynomialsDegreeLt.add r (delta i))
            h_meas)
    _ = Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h) := by
        congr
        funext i
        have hmap := map_count_eq_of_equiv
          (polynomialDegreeLtTranslation (p := p) (h := h) (delta i))
        change Measure.map (fun r : PolynomialsDegreeLt p h =>
          PolynomialsDegreeLt.add r (delta i)) Measure.count = Measure.count at hmap
        simpa [uniformPolynomialCountingMeasure] using hmap

/-- Generalized Lemma 1 (Extension field evaluation) over an arbitrary semantic field and enlarged query
environment.

The proof is the paper's source-side translation argument: interpolate the
pointwise correction `(w - w') / v_H` as a bounded randomizer, translate the
randomizer source by that correction, and use invariance of counting measure
under equivalence. -/
theorem qbarRandomizedWitnessCountingMeasure_witness_independent
    {M h : ℕ}
    {H : Finset (ZMod p)}
    {Qbar : Finset K}
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (Qbar → WitnessValueVector K M)]
    (h_corr : QbarWitnessCorrectionInterpolable (p := p) H Qbar h)
    (w w' : Fin M → Polynomial (ZMod p)) :
    qbarRandomizedWitnessCountingMeasure (M := M) (h := h) H Qbar w =
      qbarRandomizedWitnessCountingMeasure (M := M) (h := h) H Qbar w' := by
  classical
  choose delta h_delta using fun i : Fin M => h_corr (w i) (w' i)
  let T := qbarRandomizerTranslation (M := M) (h := h) delta
  have h_oracle :
      qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w =
        fun r =>
          qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w' (T r) := by
    funext r z i
    have hdi := h_delta i z
    simp only [qbarRandomizedWitnessOracle, T, qbarRandomizerTranslation,
      Equiv.coe_fn_mk, PolynomialsDegreeLt.add_val] at hdi ⊢
    simp [Polynomial.eval₂_add, mul_add] at hdi ⊢
    rw [hdi]
    ring
  calc
    qbarRandomizedWitnessCountingMeasure (M := M) (h := h) H Qbar w
        = Measure.map
            (fun r =>
              qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w' (T r))
            (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h)) := by
          rw [qbarRandomizedWitnessCountingMeasure, h_oracle]
    _ = Measure.map
          (qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w')
          (Measure.map T (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h))) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
    _ = qbarRandomizedWitnessCountingMeasure (M := M) (h := h) H Qbar w' := by
          rw [qbarRandomizerTranslation_map_pi_uniformPolynomialCountingMeasure]
          rw [qbarRandomizedWitnessCountingMeasure]

theorem qbarRandomizedWitnessProbabilityMeasure_witness_independent
    {M h : ℕ} {H : Finset (ZMod p)} {Qbar : Finset K}
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (Qbar → WitnessValueVector K M)]
    (h_corr : QbarWitnessCorrectionInterpolable (p := p) H Qbar h)
    (w w' : Fin M → Polynomial (ZMod p)) :
    qbarRandomizedWitnessProbabilityMeasure (h := h) H Qbar w =
      qbarRandomizedWitnessProbabilityMeasure (h := h) H Qbar w' := by
  rw [qbarRandomizedWitnessProbabilityMeasure, qbarRandomizedWitnessProbabilityMeasure,
    qbarRandomizedWitnessCountingMeasure_witness_independent h_corr w w']

end GeneralizedLemmaOne

section AIRPaperLayerTwoMeasures

variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
variable {M C : ℕ}
variable {air : AIRConstraintSystem p K M C}
variable {H : Finset (ZMod p)}
variable {g : ZMod p}
variable {Q_F : Finset K}
variable {Q_D : Finset (ZMod p)}

/-- The remaining measure-theoretic input needed by the paper-shaped AIR proof.

This is the generalized Lemma 1 (Extension field evaluation) target over the splitting-field environment:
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
  h_bar_probability : ∀ w, IsProbabilityMeasure (μ_bar w)
  /-- Generalized Lemma 1 (Extension field evaluation) witness-independence over `Qbar`. -/
  h_bar_witness_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_bar w = μ_bar w'

/-- Instantiate the paper-shaped `Qbar` witness law from the generalized
Lemma 1 (Extension field evaluation)
correction-interpolation hypothesis. -/
def airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_corr : QbarWitnessCorrectionInterpolable (p := p) H data.Qbar h) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data where
  μ_bar w := qbarRandomizedWitnessProbabilityMeasure (M := M) (h := h) H data.Qbar w
  h_bar_probability w :=
    qbarRandomizedWitnessProbabilityMeasure_isProbabilityMeasure (h := h) H data.Qbar w
  h_bar_witness_independent w w' :=
    qbarRandomizedWitnessProbabilityMeasure_witness_independent
      (K := K) (M := M) (h := h) h_corr w w'

/-- The paper-shaped masking degree budget for the AIR Layer 2 `Qbar` argument:

  `2 · d · (e · n_F + n_D) + n_D`.

This is exactly the lower bound of condition (3) in the paper. Choosing the
randomizer degree `h` to be at least this value discharges the numeric
base-field envelope degree budget for a splitting-field environment; the
base-field envelope polynomial `baseFieldEnvelopePolynomial` has degree at most
`2 · d · (e · |Q_F| + |Q_D|) + |Q_D|` by
`baseFieldEnvelopePolynomial_natDegree_le`, so the paper's cardinality bounds
`|Q_F| ≤ n_F`, `|Q_D| ≤ n_D` are all that is needed. No extension-degree
(finrank) factor is required, because the envelope polynomial already has
prime-field coefficients (Galois descent). -/
def airLayerTwoMaskingBudget
    {e : ℕ}
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (n_F n_D : ℕ) : ℕ :=
  2 * air.reducedDegree * (e * n_F + n_D) + n_D

/-- The paper's masking budget satisfies the budget inequality by reflexivity. -/
lemma airLayerTwoMaskingBudget_le
    {e : ℕ}
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (n_F n_D : ℕ) :
    2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤
      airLayerTwoMaskingBudget (Ksplit := Ksplit) (e := e) air n_F n_D := by
  rfl

section BaseFieldEnvelopeMasking

variable {e : ℕ} [Fact (e > 0)]
variable {Ksplit : Type*} [Field Ksplit] [DecidableEq Ksplit]
  [Algebra (ZMod p) Ksplit]
  [Algebra (AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]

omit [DecidableEq Ksplit] in
/-- The descended base-field envelope, base-changed all the way into the
splitting field, equals the paper's envelope polynomial base-changed through
the protocol field `F`. -/
lemma baseFieldEnvelopePolynomial_map_tower
    (g : ZMod p)
    (d_air : ℕ)
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d_air h_d_pos Q_F Q_D).map
        (algebraMap (ZMod p) Ksplit) =
      (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
        (algebraMap (AIRProtocolField p e) Ksplit) := by
  rw [IsScalarTower.algebraMap_eq (ZMod p) (AIRProtocolField p e) Ksplit,
    ← Polynomial.map_map, baseFieldEnvelopePolynomial_map]

/-- The descended base-field envelope vanishes on every point of the
splitting-field environment's enlarged query set `Qbar`. -/
lemma baseFieldEnvelopePolynomial_eval₂_eq_zero_of_mem_Qbar
    {M C : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g air.reducedDegree h_d_pos
        Q_F_base Q_D).eval₂ (algebraMap (ZMod p) Ksplit) z.1 = 0 := by
  have hmem : z.1 ∈ env.splitting.Qbar := z.2
  have hroot := (env.splitting.h_Qbar_roots_envelope z.1).mp hmem
  rw [Polynomial.eval₂_eq_eval_map,
    baseFieldEnvelopePolynomial_map_tower (Ksplit := Ksplit) (p := p) (e := e)
      g air.reducedDegree h_d_pos Q_F_base Q_D]
  exact hroot

/-- The descended base-field envelope is coprime to the trace vanishing
polynomial: every root it would share with `v_H` would be an embedded trace
point inside `Qbar`, which the trace-avoidance hypothesis excludes. -/
lemma baseFieldEnvelopePolynomial_isCoprime_vanishingPoly
    {M C : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (h_trace_avoid :
      ∀ z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar,
        z.1 ∉ embeddedTraceDomain (K := Ksplit) H) :
    IsCoprime
      (baseFieldEnvelopePolynomial (p := p) (e := e) g air.reducedDegree h_d_pos
        Q_F_base Q_D)
      (vanishingPoly H) := by
  classical
  rw [vanishingPoly]
  refine IsCoprime.prod_right ?_
  intro a _ha
  apply IsCoprime.symm
  apply (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
  intro h_dvd
  -- A shared linear factor gives a base-field root of the envelope, whose
  -- image lies in `Qbar` and in the embedded trace domain: contradiction.
  have hroot : (baseFieldEnvelopePolynomial (p := p) (e := e) g
      air.reducedDegree h_d_pos Q_F_base Q_D).eval a = 0 :=
    (Polynomial.dvd_iff_isRoot.mp h_dvd)
  have hz_eval :
      (baseFieldEnvelopePolynomial (p := p) (e := e) g
          air.reducedDegree h_d_pos Q_F_base Q_D).eval₂
        (algebraMap (ZMod p) Ksplit) (algebraMap (ZMod p) Ksplit a) = 0 := by
    rw [Polynomial.eval₂_at_apply, hroot, RingHom.map_zero]
  rw [Polynomial.eval₂_eq_eval_map,
    baseFieldEnvelopePolynomial_map_tower (Ksplit := Ksplit) (p := p) (e := e)
      g air.reducedDegree h_d_pos Q_F_base Q_D] at hz_eval
  have hz_Qbar : algebraMap (ZMod p) Ksplit a ∈ env.splitting.Qbar :=
    (env.splitting.h_Qbar_roots_envelope _).mpr hz_eval
  have hz_trace : algebraMap (ZMod p) Ksplit a ∈ embeddedTraceDomain (K := Ksplit) H :=
    Finset.mem_image.mpr ⟨a, _ha, rfl⟩
  exact h_trace_avoid ⟨algebraMap (ZMod p) Ksplit a, hz_Qbar⟩ hz_trace

/-- The concrete masking-budget reduction for the paper splitting-field
environment, via the descended base-field envelope: its degree is at most the
paper's bound `2·d·(e·n_F + n_D) + n_D`. No extension-degree (finrank) factor
appears, because the envelope is a base-field polynomial by Galois descent. -/
lemma splittingFieldEnvironment_baseFieldEnvelope_natDegree_le
    {M C : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (_env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g air.reducedDegree h_d_pos
        Q_F_base Q_D).degree ≤ h :=
  Polynomial.degree_le_of_natDegree_le
    ((baseFieldEnvelopePolynomial_natDegree_le (p := p) (e := e) g h_d_pos
      Q_F_base Q_D h_nF h_nD).trans
      (by exact_mod_cast h_budget))

/-- The complete `Qbar` inverse certificate from the descended base-field
envelope. Unlike the minpoly-product certificate, its degree obligation is the
paper's bound `2·d·(e·n_F + n_D) + n_D ≤ h` directly. -/
def qbarBaseFieldEnvelopeVanishingInverseCertificate
    {M C : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_trace_avoid :
      ∀ z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar,
        z.1 ∉ embeddedTraceDomain (K := Ksplit) H) :
    QbarVanishingInverseCertificate (K := Ksplit) H
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar h :=
  qbarVanishingInverseCertificateOfCoprime
    (K := Ksplit) (H := H)
    (Qbar := (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar)
    (h := h)
    (baseFieldEnvelopePolynomial_monic (p := p) (e := e) g air.reducedDegree h_d_pos Q_F_base Q_D)
    (splittingFieldEnvironment_baseFieldEnvelope_natDegree_le
      (Ksplit := Ksplit) (p := p) (e := e) env h_nF h_nD h_budget)
    (baseFieldEnvelopePolynomial_eval₂_eq_zero_of_mem_Qbar
      (Ksplit := Ksplit) (p := p) (e := e) env)
    (baseFieldEnvelopePolynomial_isCoprime_vanishingPoly
      (Ksplit := Ksplit) (p := p) (e := e) env h_trace_avoid)

end BaseFieldEnvelopeMasking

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

lemma airPaperLayerTwoJointMeasure_isProbabilityMeasure
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w : Fin M → Polynomial (ZMod p)) :
    IsProbabilityMeasure (airPaperLayerTwoJointMeasure challenges data bar_interface w) := by
  let := bar_interface.h_bar_probability w
  unfold airPaperLayerTwoJointMeasure
  infer_instance

/-- For the concrete source, reconstruction is a pushforward of the same
normalized witness masks used by the honest prover. Discreteness makes the
composition a measurable pushforward with its intended sampling semantics. -/
theorem airPaperLayerTwoJointMeasure_eq_randomizer_map
    {h : ℕ} (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    [DiscreteMeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_corr : QbarWitnessCorrectionInterpolable (p := p) H data.Qbar h)
    (w : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure challenges data
        (airQbarWitnessMeasureInterfaceOfCorrectionInterpolable (h := h) data h_corr) w =
      Measure.map (fun r : Fin M → PolynomialsDegreeLt p h =>
        reconstructLayerTwoTranscriptFromQbar air H g challenges Q_F Q_D data
          (qbarRandomizedWitnessOracle H data.Qbar w r))
        ((Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal)⁻¹ •
          Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h)) := by
  change Measure.map _ ((Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal)⁻¹ •
    Measure.map (qbarRandomizedWitnessOracle H data.Qbar w)
      (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h))) = _
  rw [← Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- The paper pushforward step: witness-independence on `Qbar` implies
witness-independence of the full queried Layer 2 transcript. -/
-- span: paper=lem:air:evaluation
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
