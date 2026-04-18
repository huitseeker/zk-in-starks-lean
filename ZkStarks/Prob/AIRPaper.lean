import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import ZkStarks.Lemmas.AIRSemantics
import ZkStarks.Lemmas.AIR
import ZkStarks.Prob.Uniform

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

The primary API in this file is generic over the semantic splitting field
`Ksplit`: `AIRQuotientMeasureInterfaceOver`, `AIRLayerTwoImplementationOver`,
and the constructors ending in `...Over...`. The `GaloisField p e` adapter
section at the end exists only for legacy theorem wrappers that still use
`QuerySet'`.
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

section GeneralizedLemmaOne

variable {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- A sufficient pointwise degree-reduction hypothesis over an enlarged query
environment.

This says every `K`-valued function on `Qbar` is represented by evaluations of
a base-field polynomial of degree `< h`. The paper usually proves the needed
statement through the image/range of a Reed-Solomon map; this stronger version
is useful as a direct sufficient condition. -/
def QbarPointwiseDegreeReduction
    (Qbar : Finset K) (h : ℕ) : Prop :=
  ∀ f : Qbar → K, ∃ r : PolynomialsDegreeLt p h,
    ∀ z : Qbar, r.val.eval₂ (algebraMap (ZMod p) K) z.1 = f z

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

/-- Pointwise degree reduction plus nonvanishing of `v_H` gives the correction
interpolation condition used by generalized Lemma 1 (Extension field evaluation). -/
theorem qbarWitnessCorrectionInterpolable_of_pointwiseDegreeReduction
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (h_reduce : QbarPointwiseDegreeReduction (p := p) Qbar h)
    (h_nonzero : ∀ z : Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 ≠ 0) :
    QbarWitnessCorrectionInterpolable (p := p) H Qbar h := by
  intro w w'
  classical
  rcases h_reduce
      (fun z : Qbar =>
        (w.eval₂ (algebraMap (ZMod p) K) z.1 -
            w'.eval₂ (algebraMap (ZMod p) K) z.1) /
          (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1) with
    ⟨delta, h_delta⟩
  refine ⟨delta, ?_⟩
  intro z
  rw [h_delta z]
  field_simp [h_nonzero z]

/-- Remainder by a monic polynomial preserves evaluation at roots of that polynomial.

This is the generic semantic-field version used by the paper-shaped `Qbar`
correction argument. -/
lemma qbar_eval₂_modByMonic_eq_of_eval₂_eq_zero
    {P f : Polynomial (ZMod p)} {x : K}
    (hP : P.Monic)
    (hx : P.eval₂ (algebraMap (ZMod p) K) x = 0) :
    (f %ₘ P).eval₂ (algebraMap (ZMod p) K) x =
      f.eval₂ (algebraMap (ZMod p) K) x := by
  have h := congrArg
    (fun poly : Polynomial (ZMod p) =>
      poly.eval₂ (algebraMap (ZMod p) K) x)
    (Polynomial.modByMonic_add_div f hP)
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

/-- Base-field polynomial vanishing on a finite semantic environment: multiply
the minimal polynomials of all points in `Qbar`. -/
def qbarMinpolyProduct
    (Qbar : Finset K) : Polynomial (ZMod p) :=
  Qbar.prod (fun z => minpoly (ZMod p) z)

lemma qbarMinpolyProduct_monic
    [Algebra.IsIntegral (ZMod p) K]
    (Qbar : Finset K) :
    (qbarMinpolyProduct (p := p) Qbar).Monic := by
  rw [qbarMinpolyProduct]
  exact Polynomial.monic_prod_of_monic Qbar (fun z => minpoly (ZMod p) z)
    (fun z _ => minpoly.monic (Algebra.IsIntegral.isIntegral z))

lemma qbarMinpolyProduct_eval₂_eq_zero
    [Algebra.IsIntegral (ZMod p) K]
    {Qbar : Finset K} (z : Qbar) :
    (qbarMinpolyProduct (p := p) Qbar).eval₂
      (algebraMap (ZMod p) K) z.1 = 0 := by
  rw [qbarMinpolyProduct, Polynomial.eval₂_finset_prod]
  refine Finset.prod_eq_zero z.2 ?_
  rw [← Polynomial.aeval_def, minpoly.aeval]

lemma qbarMinpolyProduct_natDegree_le_sum
    (Qbar : Finset K) :
    (qbarMinpolyProduct (p := p) Qbar).natDegree ≤
      ∑ z ∈ Qbar, (minpoly (ZMod p) z).natDegree := by
  simpa [qbarMinpolyProduct] using
    Polynomial.natDegree_prod_le Qbar (fun z => minpoly (ZMod p) z)

lemma qbar_minpoly_natDegree_sum_le_card_mul_finrank
    [FiniteDimensional (ZMod p) K]
    (Qbar : Finset K) :
    (∑ z ∈ Qbar, (minpoly (ZMod p) z).natDegree) ≤
      Module.finrank (ZMod p) K * Qbar.card := by
  calc
    (∑ z ∈ Qbar, (minpoly (ZMod p) z).natDegree)
        ≤ ∑ _z ∈ Qbar, Module.finrank (ZMod p) K := by
          exact Finset.sum_le_sum (fun z _hz => minpoly.natDegree_le z)
    _ = Module.finrank (ZMod p) K * Qbar.card := by
          simp [mul_comm]

lemma qbarMinpolyProduct_degree_le_of_natDegree_sum_le
    {Qbar : Finset K} {h : ℕ}
    (h_sum : (∑ z ∈ Qbar, (minpoly (ZMod p) z).natDegree) ≤ h) :
    (qbarMinpolyProduct (p := p) Qbar).degree ≤ h := by
  exact Polynomial.degree_le_of_natDegree_le
    ((qbarMinpolyProduct_natDegree_le_sum (p := p) Qbar).trans h_sum)

lemma vanishingPoly_eval₂_eq_zero_iff_mem_embeddedTraceDomain
    [DecidableEq K]
    {H : Finset (ZMod p)} {q : K} :
    (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) q = 0 ↔
      q ∈ embeddedTraceDomain (K := K) H := by
  classical
  induction H using Finset.induction_on with
  | empty =>
      simp [vanishingPoly, embeddedTraceDomain]
  | insert a H ha ih =>
      rw [vanishingPoly, Finset.prod_insert ha, Polynomial.eval₂_mul,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change
        (q - algebraMap (ZMod p) K a) *
            (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) q = 0 ↔
          q ∈ embeddedTraceDomain (K := K) (insert a H)
      constructor
      · intro hq
        rcases mul_eq_zero.mp hq with hqa | hH
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_insert_self a H, by
            rw [sub_eq_zero] at hqa
            exact hqa.symm⟩
        · have hmem : q ∈ H.image (embedBasePoint (K := K)) := by
            simpa [embeddedTraceDomain] using ih.mp hH
          rcases Finset.mem_image.mp hmem with ⟨b, hb, hqb⟩
          exact Finset.mem_image.mpr ⟨b, Finset.mem_insert_of_mem hb, hqb⟩
      · intro hq
        have hmem : q ∈ (insert a H).image (embedBasePoint (K := K)) := by
          simpa [embeddedTraceDomain] using hq
        rcases Finset.mem_image.mp hmem with ⟨b, hb, hqb⟩
        rcases Finset.mem_insert.mp hb with rfl | hbH
        · apply mul_eq_zero_of_left
          exact sub_eq_zero.mpr hqb.symm
        · apply mul_eq_zero_of_right
          exact ih.mpr (by
            simpa [embeddedTraceDomain] using Finset.mem_image.mpr ⟨b, hbH, hqb⟩)

lemma vanishingPoly_eval₂_ne_zero_of_not_mem_embeddedTraceDomain
    [DecidableEq K]
    {H : Finset (ZMod p)} {q : K}
    (hq : q ∉ embeddedTraceDomain (K := K) H) :
    (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) q ≠ 0 := by
  simpa [vanishingPoly_eval₂_eq_zero_iff_mem_embeddedTraceDomain
    (K := K) (H := H) (q := q)] using hq

lemma minpoly_isCoprime_vanishingPoly_of_eval₂_ne_zero
    [Algebra.IsIntegral (ZMod p) K]
    {H : Finset (ZMod p)} {z : K}
    (h_nonzero :
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z ≠ 0) :
    IsCoprime (minpoly (ZMod p) z) (vanishingPoly H) := by
  have h_not_dvd : ¬ minpoly (ZMod p) z ∣ vanishingPoly H := by
    intro h_dvd
    have h_zero := (minpoly.dvd_iff (A := ZMod p) (x := z)
      (p := vanishingPoly H)).mp h_dvd
    exact h_nonzero (by simpa [Polynomial.aeval_def] using h_zero)
  exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)).coprime_iff_not_dvd.mpr
    h_not_dvd

lemma qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero
    [Algebra.IsIntegral (ZMod p) K]
    {H : Finset (ZMod p)} {Qbar : Finset K}
    (h_nonzero : ∀ z : Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 ≠ 0) :
    IsCoprime (qbarMinpolyProduct (p := p) Qbar) (vanishingPoly H) := by
  rw [qbarMinpolyProduct]
  refine IsCoprime.prod_left ?_
  intro z hz
  exact minpoly_isCoprime_vanishingPoly_of_eval₂_ne_zero
    (K := K) (H := H) (z := z) (h_nonzero ⟨z, hz⟩)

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

/-- Construct the certificate using the canonical minimal-polynomial envelope
of `Qbar`. The remaining obligations are exactly the paper-specific degree
budget and trace-domain/coprimality proof. -/
def qbarMinpolyProductVanishingInverseCertificate
    [Algebra.IsIntegral (ZMod p) K]
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (hP_degree : (qbarMinpolyProduct (p := p) Qbar).degree ≤ h)
    (h_coprime : IsCoprime (qbarMinpolyProduct (p := p) Qbar) (vanishingPoly H)) :
    QbarVanishingInverseCertificate (K := K) H Qbar h :=
  qbarVanishingInverseCertificateOfCoprime
    (K := K) (H := H) (Qbar := Qbar) (h := h)
    (qbarMinpolyProduct_monic (p := p) Qbar)
    hP_degree
    (qbarMinpolyProduct_eval₂_eq_zero (p := p))
    h_coprime

/-- Construct the minpoly-product certificate from the exact paper obligations:
the sum of minimal-polynomial degrees fits in the masking budget, and `v_H`
does not vanish on the enlarged environment. -/
def qbarMinpolyProductVanishingInverseCertificateOfBounds
    [Algebra.IsIntegral (ZMod p) K]
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (h_sum : (∑ z ∈ Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_nonzero : ∀ z : Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 ≠ 0) :
    QbarVanishingInverseCertificate (K := K) H Qbar h :=
  qbarMinpolyProductVanishingInverseCertificate
    (K := K) (H := H) (Qbar := Qbar) (h := h)
    (qbarMinpolyProduct_degree_le_of_natDegree_sum_le (p := p) h_sum)
    (qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero
      (K := K) (H := H) (Qbar := Qbar) h_nonzero)

/-- A `Qbar` inverse certificate directly implies the correction-interpolation
condition required by generalized Lemma 1 (Extension field evaluation). -/
theorem QbarVanishingInverseCertificate.to_correctionInterpolable
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (cert : QbarVanishingInverseCertificate (K := K) H Qbar h) :
    QbarWitnessCorrectionInterpolable (p := p) H Qbar h :=
  qbarWitnessCorrectionInterpolable_of_vanishing_inverse
    (K := K) (H := H) (Qbar := Qbar) (h := h)
    cert.hP_monic cert.hP_degree cert.hP_vanish cert.h_inv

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
def qbarRandomizedWitnessMeasure
    {M h : ℕ}
    (H : Finset (ZMod p))
    (Qbar : Finset K)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (Qbar → WitnessValueVector K M)]
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (Qbar → WitnessValueVector K M) :=
  Measure.map (qbarRandomizedWitnessOracle H Qbar w)
    (Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h))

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
lemma qbarRandomizerTranslation_map_pi_uniformPolynomialMeasure
    {M h : ℕ}
    (delta : Fin M → PolynomialsDegreeLt p h)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)] :
    Measure.map (qbarRandomizerTranslation (M := M) (h := h) delta)
        (Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h)) =
      Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h) := by
  classical
  have h_meas :
      ∀ i : Fin M,
        AEMeasurable (fun r : PolynomialsDegreeLt p h =>
          PolynomialsDegreeLt.add r (delta i)) (uniformPolynomialMeasure p h) := by
    intro i
    exact AEMeasurable.of_discrete
  have h_sigma :
      ∀ i : Fin M,
        SigmaFinite
          (Measure.map
            (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
            (uniformPolynomialMeasure p h)) := by
    intro i
    haveI : IsFiniteMeasure (uniformPolynomialMeasure p h) := by
      dsimp [uniformPolynomialMeasure]
      infer_instance
    haveI : IsFiniteMeasure
        (Measure.map
          (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
          (uniformPolynomialMeasure p h)) := by
      exact Measure.isFiniteMeasure_map (uniformPolynomialMeasure p h) _
    infer_instance
  letI : ∀ i : Fin M,
      SigmaFinite
        (Measure.map
          (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
          (uniformPolynomialMeasure p h)) := h_sigma
  calc
    Measure.map (qbarRandomizerTranslation (M := M) (h := h) delta)
        (Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h))
        =
      Measure.pi (fun i : Fin M =>
        Measure.map
          (fun r : PolynomialsDegreeLt p h => PolynomialsDegreeLt.add r (delta i))
          (uniformPolynomialMeasure p h)) := by
        simpa [qbarRandomizerTranslation] using
          (Measure.pi_map_pi
            (μ := fun _ : Fin M => uniformPolynomialMeasure p h)
            (f := fun i (r : PolynomialsDegreeLt p h) => PolynomialsDegreeLt.add r (delta i))
            h_meas)
    _ = Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h) := by
        congr
        funext i
        simpa [uniformPolynomialMeasure, polynomialDegreeLtTranslation] using
          (map_count_eq_of_equiv (polynomialDegreeLtTranslation (p := p) (h := h) (delta i)))

/-- Generalized Lemma 1 (Extension field evaluation) over an arbitrary semantic field and enlarged query
environment.

The proof is the paper's source-side translation argument: interpolate the
pointwise correction `(w - w') / v_H` as a bounded randomizer, translate the
randomizer source by that correction, and use invariance of counting measure
under equivalence. -/
theorem qbarRandomizedWitnessMeasure_witness_independent
    {M h : ℕ}
    {H : Finset (ZMod p)}
    {Qbar : Finset K}
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (Qbar → WitnessValueVector K M)]
    (h_corr : QbarWitnessCorrectionInterpolable (p := p) H Qbar h)
    (w w' : Fin M → Polynomial (ZMod p)) :
    qbarRandomizedWitnessMeasure (M := M) (h := h) H Qbar w =
      qbarRandomizedWitnessMeasure (M := M) (h := h) H Qbar w' := by
  classical
  choose delta h_delta using fun i : Fin M => h_corr (w i) (w' i)
  let T := qbarRandomizerTranslation (M := M) (h := h) delta
  have h_oracle :
      qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w =
        fun r =>
          qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w' (T r) := by
    funext r z i
    have hdi := h_delta i z
    simp [qbarRandomizedWitnessOracle, T, qbarRandomizerTranslation,
      PolynomialsDegreeLt.add, Polynomial.eval₂_add, mul_add] at hdi ⊢
    rw [hdi]
    ring
  calc
    qbarRandomizedWitnessMeasure (M := M) (h := h) H Qbar w
        = Measure.map
            (fun r =>
              qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w' (T r))
            (Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h)) := by
          rw [qbarRandomizedWitnessMeasure, h_oracle]
    _ = Measure.map
          (qbarRandomizedWitnessOracle (M := M) (h := h) H Qbar w')
          (Measure.map T (Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h))) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
    _ = qbarRandomizedWitnessMeasure (M := M) (h := h) H Qbar w' := by
          rw [qbarRandomizerTranslation_map_pi_uniformPolynomialMeasure]
          rw [qbarRandomizedWitnessMeasure]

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
  μ_bar w := qbarRandomizedWitnessMeasure (M := M) (h := h) H data.Qbar w
  h_bar_witness_independent w w' :=
    qbarRandomizedWitnessMeasure_witness_independent
      (K := K) (M := M) (h := h) h_corr w w'

/-- A direct sufficient constructor using pointwise degree reduction and
nonvanishing of the trace-domain vanishing polynomial on `Qbar`. -/
def airQbarWitnessMeasureInterfaceOfPointwiseDegreeReduction
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_reduce : QbarPointwiseDegreeReduction (p := p) data.Qbar h)
    (h_nonzero : ∀ z : data.Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 ≠ 0) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    (qbarWitnessCorrectionInterpolable_of_pointwiseDegreeReduction
      (K := K) (H := H) (Qbar := data.Qbar) (h := h) h_reduce h_nonzero)

/-- Instantiate the paper-shaped `Qbar` witness law from a base-field envelope
polynomial and a pointwise inverse to `v_H` on `Qbar`.

This is the preferred algebraic handoff for the paper's enlarged environment:
the proof only needs an envelope that vanishes on `Qbar`, has degree within the
randomizer budget, and makes `v_H` invertible on those points. -/
def airQbarWitnessMeasureInterfaceOfVanishingInverse
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    {P vH_inv : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish : ∀ z : data.Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_inv : ∀ z : data.Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
          vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    (qbarWitnessCorrectionInterpolable_of_vanishing_inverse
      (K := K) (H := H) (Qbar := data.Qbar) (h := h)
      hP_monic hP_degree hP_vanish h_inv)

/-- Instantiate the paper-shaped `Qbar` witness law from a complete envelope
inverse certificate. -/
def airQbarWitnessMeasureInterfaceOfCertificate
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (cert : QbarVanishingInverseCertificate (K := K) H data.Qbar h) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfVanishingInverse
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    cert.hP_monic cert.hP_degree cert.hP_vanish cert.h_inv

/-- Instantiate the paper-shaped `Qbar` witness law from the concrete minpoly
degree budget and a global trace-domain avoidance condition for `Qbar`.

The two hypotheses are the exact algebraic facts needed by the paper's
envelope argument:
- the sum of base-field minimal-polynomial degrees fits in the randomizer
  degree budget, and
- every enlarged query point avoids the trace domain, so `v_H` is invertible
  there. -/
def airQbarWitnessMeasureInterfaceOfMinpolyBounds
    [Algebra.IsIntegral (ZMod p) K]
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_sum : (∑ z ∈ data.Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfCertificate
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    (qbarMinpolyProductVanishingInverseCertificateOfBounds
      (K := K) (H := H) (Qbar := data.Qbar) (h := h)
      h_sum
      (fun z =>
        vanishingPoly_eval₂_ne_zero_of_not_mem_embeddedTraceDomain
          (K := K) (H := H) (q := z.1) (h_trace_avoid z)))

/-- Finite-dimensional variant of `airQbarWitnessMeasureInterfaceOfMinpolyBounds`.

For a finite extension over the base field, every minimal-polynomial degree is
bounded by the extension finrank. Thus a cardinality/finrank budget for `Qbar`
implies the minpoly-degree-sum budget. -/
def airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
    [Algebra.IsIntegral (ZMod p) K]
    [FiniteDimensional (ZMod p) K]
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_budget : Module.finrank (ZMod p) K * data.Qbar.card ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfMinpolyBounds
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    ((qbar_minpoly_natDegree_sum_le_card_mul_finrank
      (p := p) (K := K) data.Qbar).trans h_budget)
    h_trace_avoid

/-- The concrete masking-budget reduction for the paper splitting-field environment.

The paper environment gives `|Qbar| ≤ 2*d*(e*n_F+n_D)+n_D`. In a finite
ambient extension, multiplying by the base-field finrank turns the paper
cardinality bound into the minpoly-degree-sum budget consumed by generalized
Lemma 1 (Extension field evaluation). -/
lemma splittingFieldEnvironment_finrank_Qbar_budget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (h_budget :
      Module.finrank (ZMod p) Ksplit *
          (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤ h) :
    Module.finrank (ZMod p) Ksplit *
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar.card ≤ h :=
  (Nat.mul_le_mul_left (Module.finrank (ZMod p) Ksplit)
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData_Qbar_card
      (p := p) (e := e) env)).trans h_budget

/-- The paper-shaped masking degree budget for the AIR Layer 2 `Qbar` argument.

Choosing the randomizer degree to be this value discharges the numeric
finite-dimensional minpoly-degree budget for a splitting-field environment. -/
def airLayerTwoMaskingBudget
    {e : ℕ}
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (n_F n_D : ℕ) : ℕ :=
  Module.finrank (ZMod p) Ksplit *
    (2 * air.reducedDegree * (e * n_F + n_D) + n_D)

/-- The exact paper-shaped masking budget satisfies the budget inequality by
reflexivity. -/
lemma airLayerTwoMaskingBudget_le
    {e : ℕ}
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (n_F n_D : ℕ) :
    Module.finrank (ZMod p) Ksplit *
        (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤
      airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D := by
  rfl

/-- Paper-environment constructor for the `Qbar` witness law.

The splitting-field environment supplies the paper cardinality bound for
`Qbar`. To turn that into generalized Lemma 1 (Extension field evaluation) over `Qbar`, it remains to supply
a randomizer-degree budget against the ambient finrank and a global proof that
all `Qbar` points avoid the trace domain. -/
def airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_budget :
      Module.finrank (ZMod p) Ksplit *
          (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤ h)
    (h_trace_avoid :
      ∀ z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar,
        z.1 ∉ embeddedTraceDomain (K := Ksplit) H) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) := by
  refine airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
    (K := Ksplit) (air := air) (H := H) (g := g) (h := h)
    (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
    (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) ?_ h_trace_avoid
  exact splittingFieldEnvironment_finrank_Qbar_budget
    (p := p) (e := e) env h_budget

/-- Splitting-field constructor using factorwise envelope trace avoidance.

This is the paper-facing form of the final AIR `Qbar` obligation: instead of
asking directly that every point of `Qbar` avoids the trace domain, it asks that
every trace-domain point avoids each factor of the paper envelope polynomial.
The semantic layer proves that this implies global `Qbar` trace avoidance. -/
def airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeTraceAvoidance
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_budget :
      Module.finrank (ZMod p) Ksplit *
          (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤ h)
    (h_envelope_trace :
      AIREnvelopeTraceAvoidance (p := p) (e := e) Ksplit H g
        air.reducedDegree Q_F_base Q_D) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
    (p := p) (e := e) env h_budget
    (env.splitting.qbar_trace_avoidance_of_envelopeTraceAvoidance
      (H := H) h_envelope_trace)

/-- Splitting-field constructor using finite envelope-value exclusions.

This is the most concrete paper-facing constructor in the measure layer: a
protocol instance supplies the final masking budget and finite disjointness of
the envelope values from trace-domain values; the semantic layer turns those
exclusions into `Qbar` trace avoidance. -/
def airQbarWitnessMeasureInterfaceOfSplittingFieldTraceExclusion
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_budget :
      Module.finrank (ZMod p) Ksplit *
          (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤ h)
    (h_exclusion :
      AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g
        air.reducedDegree Q_F_base Q_D) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeTraceAvoidance
    (p := p) (e := e) env h_budget
    (AIREnvelopeTraceAvoidance.ofTraceExclusion
      (p := p) (e := e) h_exclusion)

/-- Splitting-field constructor from envelope-safe query-domain membership.

This is the query-environment form of the AIR Layer 2 measure constructor:
the DEEP and FRI query sets only need to be subsets of the finite safe domains
that exclude envelope roots on the trace domain, plus the explicit masking
budget. -/
def airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeQueryDomains
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_budget :
      Module.finrank (ZMod p) Ksplit *
          (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤ h)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepEnvelopeQueryDomain (p := p) (e := e) Ksplit H g air.reducedDegree)
    (h_QD_subset :
      Q_D ⊆
        airFRIEnvelopeQueryDomain (p := p) (e := e) Ksplit H g air.reducedDegree) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfSplittingFieldTraceExclusion
    (p := p) (e := e) env h_budget
    (AIREnvelopeTraceExclusion.ofEnvelopeQueryDomains
      (p := p) (e := e) h_QF_subset h_QD_subset)

/-- Splitting-field constructor from full paper-safe query-domain membership.

The full domains combine the quotient-recovery restrictions and the envelope
restrictions. This constructor only consumes the envelope consequence, but using
the full domains lets the same sampler feed both the semantic reconstruction
environment and the `Qbar` measure certificate. -/
def airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    (h_budget :
      Module.finrank (ZMod p) Ksplit *
          (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤ h)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfSplittingFieldTraceExclusion
    (p := p) (e := e) env h_budget
    (AIREnvelopeTraceExclusion.ofFullQueryDomains
      (p := p) (e := e) h_QF_subset h_QD_subset)

/-- Exact-budget variant of
`airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains`.

This is the paper-facing convenience constructor: choose `h` to be the
finite-dimensional paper masking budget and provide full-domain membership for
the query sets. -/
def airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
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
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains
    (p := p) (e := e)
    (h := airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D)
    env
    (airLayerTwoMaskingBudget_le (p := p) (e := e) air n_F n_D)
    h_QF_subset h_QD_subset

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

/-- Generic quotient evaluation space for Protocol 3 (IOP for AIR using DEEP-ALI).

Unlike the legacy `QuotientEvaluationSpace`, this type is generic in the
semantic field `K`. It is the natural codomain for the paper-shaped splitting
field path. -/
def AIRQuotientEvaluationSpaceOver
    (K : Type*) (d : ℕ) (Q_D : Finset (ZMod p)) : Type _ :=
  Fin d → Q_D → K

noncomputable instance airQuotientEvaluationSpaceOverMeasurableSpace
    {K : Type*} {d : ℕ} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D) :=
  ⊤

noncomputable instance airQuotientEvaluationSpaceOverDiscreteMeasurableSpace
    {K : Type*} {d : ℕ} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Generic witness-plus-quotient transcript space for Protocol 3 (IOP for AIR using DEEP-ALI).

The witness component is evaluated on the semantic DEEP query set `Q_F` over
the chosen field `K`; the quotient component is evaluated on the base-field
FRI query set `Q_D`, with values in `K`. -/
structure AIRJointWitnessQuotientSpaceOver
    (K : Type*) (M d : ℕ) (Q_F : Finset K) (Q_D : Finset (ZMod p)) where
  witness_evals : Fin M → Q_F → K
  quotient_evals : Fin d → Q_D → K

noncomputable instance airJointWitnessQuotientSpaceOverMeasurableSpace
    {K : Type*} {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D) :=
  ⊤

noncomputable instance airJointWitnessQuotientSpaceOverDiscreteMeasurableSpace
    {K : Type*} {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Project the paper-shaped semantic transcript to the generic quotient
evaluation space. -/
def projectAIRPaperLayerTwoToQuotientEvaluationSpaceOver
    (d : ℕ)
    (t : AIRLayerTwoQueryTranscript K M d Q_F Q_D) :
    AIRQuotientEvaluationSpaceOver K d Q_D :=
  fun j x => (t.fri_values x).quotient_values j

/-- Project the paper-shaped semantic transcript to the generic
witness-plus-quotient space. -/
def projectAIRPaperLayerTwoToJointWitnessQuotientSpaceOver
    (d : ℕ)
    (t : AIRLayerTwoQueryTranscript K M d Q_F Q_D) :
    AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D where
  witness_evals := fun i z => (t.deep_values z).witness_values i
  quotient_evals := fun j x => (t.fri_values x).quotient_values j

/-- Generic quotient-measure interface for the paper-shaped Protocol 3 (IOP for AIR using DEEP-ALI)
Layer 2 transcript.

This is deliberately generic in the semantic field `K`; it avoids the legacy
`QuerySet'`/`GaloisField p e` specialization and therefore does not need any
transport through `liftedProtocolQueries`. -/
structure AIRQuotientMeasureInterfaceOver
    (K : Type*) [Field K]
    (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  μ_quotient :
    ∀ [MeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D)],
      (w : Fin M → Polynomial (ZMod p)) →
        Measure (AIRQuotientEvaluationSpaceOver K d Q_D)
  h_quotient_witness_independent :
    ∀ [MeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D)],
      ∀ (w w' : Fin M → Polynomial (ZMod p)),
        μ_quotient w = μ_quotient w'
  μ_joint :
    ∀ [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)],
      (w : Fin M → Polynomial (ZMod p)) →
        Measure (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)
  h_joint_witness_independent :
    ∀ [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)],
      ∀ (w w' : Fin M → Polynomial (ZMod p)),
        μ_joint w = μ_joint w'

/-- Instantiate the generic quotient-measure interface from the paper-shaped
`Qbar` pushforward law. -/
def airPaperAIRQuotientMeasureInterfaceOver
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data) :
    AIRQuotientMeasureInterfaceOver K M air.reducedDegree Q_F Q_D where
  μ_quotient := by
    intro _inst w
    exact
      Measure.map
        (projectAIRPaperLayerTwoToQuotientEvaluationSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree)
        (airPaperLayerTwoJointMeasure
          (K := K) (air := air) (H := H) (g := g)
          challenges data bar_interface w)
  h_quotient_witness_independent := by
    intro _inst w w'
    exact congrArg
      (Measure.map
        (projectAIRPaperLayerTwoToQuotientEvaluationSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree))
      (airPaperLayerTwoJointMeasure_witness_independent
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w w')
  μ_joint := by
    intro _inst w
    exact
      Measure.map
        (projectAIRPaperLayerTwoToJointWitnessQuotientSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree)
        (airPaperLayerTwoJointMeasure
          (K := K) (air := air) (H := H) (g := g)
          challenges data bar_interface w)
  h_joint_witness_independent := by
    intro _inst w w'
    exact congrArg
      (Measure.map
        (projectAIRPaperLayerTwoToJointWitnessQuotientSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree))
      (airPaperLayerTwoJointMeasure_witness_independent
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w w')

/-- Generic paper-shaped Layer 2 implementation bundle for Protocol 3 (IOP for AIR using DEEP-ALI). -/
structure AIRLayerTwoImplementationOver
    (K : Type*) [Field K]
    (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  h_interface : AIRQuotientMeasureInterfaceOver K M d Q_F Q_D

/-- Build a generic paper-shaped Layer 2 implementation from any generalized
Lemma 1 (Extension field evaluation) `Qbar` source law. -/
def airPaperLayerTwoImplementationOver
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data) :
    AIRLayerTwoImplementationOver K M air.reducedDegree Q_F Q_D where
  h_interface :=
    airPaperAIRQuotientMeasureInterfaceOver
      (K := K) (air := air) (H := H) (g := g)
      challenges data bar_interface

/-- Generic paper-shaped Layer 2 implementation from minpoly-degree budget and
trace-domain avoidance. -/
def airPaperLayerTwoImplementationOverOfMinpolyBounds
    [Algebra.IsIntegral (ZMod p) K]
    {h : ℕ}
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_sum : (∑ z ∈ data.Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRLayerTwoImplementationOver K M air.reducedDegree Q_F Q_D :=
  airPaperLayerTwoImplementationOver
    (K := K) (air := air) (H := H) (g := g)
    challenges data
    (airQbarWitnessMeasureInterfaceOfMinpolyBounds
      (K := K) (air := air) (H := H) (g := g)
      (Q_F := Q_F) (Q_D := Q_D) (h := h)
      data h_sum h_trace_avoid)

/-- Generic paper-shaped Layer 2 implementation from a finite-dimensional
`Qbar` cardinality budget and trace-domain avoidance. -/
def airPaperLayerTwoImplementationOverOfFiniteDimensionalBounds
    [Algebra.IsIntegral (ZMod p) K]
    [FiniteDimensional (ZMod p) K]
    {h : ℕ}
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_budget : Module.finrank (ZMod p) K * data.Qbar.card ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRLayerTwoImplementationOver K M air.reducedDegree Q_F Q_D :=
  airPaperLayerTwoImplementationOver
    (K := K) (air := air) (H := H) (g := g)
    challenges data
    (airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
      (K := K) (air := air) (H := H) (g := g)
      (Q_F := Q_F) (Q_D := Q_D) (h := h)
      data h_budget h_trace_avoid)

/-- Generic paper-shaped Layer 2 implementation from a splitting-field
environment plus full paper-safe query-domain membership.

This is the transport-free Protocol 3 (IOP for AIR using DEEP-ALI) path: the
semantic field stays as the arbitrary splitting field `Ksplit`, and the DEEP
query set is `liftedProtocolQueries Ksplit Q_F_base` throughout. -/
def airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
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
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase) :
    AIRLayerTwoImplementationOver Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  airPaperLayerTwoImplementationOver
    (K := Ksplit) (air := air) (H := H) (g := g)
    challenges
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
      (p := p) (e := e) env h_QF_subset h_QD_subset)

/-- Generic paper-shaped Layer 2 implementation from a splitting-field setup and
full paper-safe query-domain membership.

This is the sampler-facing constructor for Protocol 3 (IOP for AIR using DEEP-ALI):
callers provide the paper envelope splitting setup, a root provider, and query
sets contained in the full safe domains. The finite-dimensional
masking budget, protocol-side zero conditions, recovery-coset avoidance, and
envelope trace avoidance are assembled internally. -/
noncomputable def airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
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
    AIRLayerTwoImplementationOver Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D := by
  let h_QD_subset_D : Q_D ⊆ D := by
    intro x hx
    exact airFRIFullQueryDomain_subset_baseDomain
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
      provider.rootBase (h_QD_subset hx)
  let roots := provider.toSplittingRootChoices (p := p) h_QD_subset_D
  let sampling :
      AIRQuerySamplingConditions
        (p := p) (e := e) Ksplit air H Q_F_base Q_D n_F n_D roots :=
    AIRQuerySamplingConditions.ofPaperFullQueryDomainsProvider
      (p := p) (e := e) (Ksplit := Ksplit) air H D g Q_F_base Q_D
      n_F n_D provider h_nF h_nD h_degree_base_nonzero h_QF_subset h_QD_subset
  let env :
      AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
        n_F n_D h_d_pos :=
    AIRLayerTwoSplittingFieldEnvironment.ofComponents
      (p := p) (e := e) (Ksplit := Ksplit) (air := air) (H := H)
      (g := g) (Q_F := Q_F_base) (Q_D := Q_D) (n_F := n_F) (n_D := n_D)
      (h_d_pos := h_d_pos)
      splitting
      (AIRQuerySamplingConditions.toProtocolSideConditions
        (p := p) (e := e) sampling)
      roots
      (AIRQuerySamplingConditions.toRecoveryCosetAvoidance
        (p := p) (e := e) sampling)
  letI : MeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D)) :=
    ⊤
  letI : DiscreteMeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D)) :=
    { forall_measurableSet := fun _ => MeasurableSpace.measurableSet_top }
  letI : MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M) :=
    ⊤
  exact
    airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
      (p := p) (e := e) (env := env) challenges h_QF_subset h_QD_subset

/-- Paper-package exact-budget generic Layer 2 implementation for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is the paper-facing constructor: `AIRPaperFieldSetup` records the abstract
finite field `K` and root data used in Lemma 3 (Quotient components), while
`AIRPaperQuerySetSetup` records the paper-safe query-set assumptions. Executable
samplers are optional adapters into this package, not part of this theorem path. -/
noncomputable def airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (querySetup :
      AIRPaperQuerySetSetup
        (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D)
    (challenges : AIRChallenges Ksplit) :
    AIRLayerTwoImplementationOver Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget
    (p := p) (e := e) (h_d_pos := fieldSetup.h_degree_pos)
    (protocolEnvelopeRootSetSetup
      (p := p) (e := e) (Ksplit := Ksplit)
      g air.reducedDegree Q_F_base Q_D n_F n_D
      fieldSetup.h_degree_pos querySetup.h_nF querySetup.h_nD)
    (fieldSetup.toGlobalRootProvider (p := p) (e := e))
    querySetup.h_nF
    querySetup.h_nD
    querySetup.h_degree_base_nonzero
    challenges
    querySetup.h_QF_subset_safe
    querySetup.h_QD_subset_safe

/-- Executable-sampler variant of
`airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget`.

The query sets are produced by filtering candidate streams through the full
paper-safe domains. Cardinality and domain-membership obligations are discharged
by the rejection-sampler lemmas; the caller only supplies the splitting setup
for the sampled query sets, the root provider, and the characteristic-side
degree condition. -/
noncomputable def airPaperLayerTwoImplementationOverOfSplittingSetupFullRejectionSamplerProviderExactBudget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g air.reducedDegree
      (airDeepFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F
        deepCandidates)
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
        provider.rootBase n_D friCandidates)
      n_F n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (challenges : AIRChallenges Ksplit) :
    AIRLayerTwoImplementationOver Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit
        (airDeepFullQueryRejectionSampler
          (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F
          deepCandidates))
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
        provider.rootBase n_D friCandidates) :=
  airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget
    (p := p) (e := e) (h_d_pos := h_d_pos)
    splitting provider
    (airDeepFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F
      deepCandidates)
    (airFRIFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
      provider.rootBase n_D friCandidates)
    h_degree_base_nonzero
    challenges
    (airDeepFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F
      deepCandidates)
    (airFRIFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
      provider.rootBase n_D friCandidates)

end AIRPaperLayerTwoMeasures

section AIRPaperAdapterInterface

variable {e : ℕ} [Fact (e > 0)]
variable {M C : ℕ}
variable {air : AIRConstraintSystem p (GaloisField p e) M C}
variable {H : Finset (ZMod p)}
variable {g : ZMod p}
variable {n_F n_D hdeg : ℕ}
variable {qs : QuerySet' p e H hdeg n_F n_D}

/-- Adapter projection from the paper-shaped semantic Layer 2 transcript to the
legacy quotient-evaluation space used by `AIRQuotientMeasureInterface`.

The legacy quotient interface only records in-domain `Q_D` quotient component
values. The paper-shaped transcript is richer: it also contains DEEP quotient
component values and witness/shifted-witness query values. -/
def projectAIRPaperLayerTwoToQuotientEvaluationSpace
    (d : ℕ)
    (t : AIRLayerTwoQueryTranscript
      (GaloisField p e) M d (Prob.galoisClosure qs.Q_F) qs.Q_D) :
    QuotientEvaluationSpace p e d qs.Q_D :=
  fun j x => (t.fri_values x).quotient_values j

/-- Adapter projection from the paper-shaped semantic Layer 2 transcript to the
legacy witness+quotient space used by theorem wrappers.

The paper transcript is queried on `Prob.galoisClosure qs.Q_F`, exactly the
codomain of the witness-only `EvaluationSpace qs.Q_F`. This makes the witness
component compatible with the existing Layer 1 model, while the quotient
component is the in-domain `Q_D` part of the paper transcript. -/
def projectAIRPaperLayerTwoToJointWitnessQuotientSpace
    (d : ℕ)
    (t : AIRLayerTwoQueryTranscript
      (GaloisField p e) M d (Prob.galoisClosure qs.Q_F) qs.Q_D) :
    JointWitnessQuotientSpace p e M d qs.Q_F qs.Q_D where
  witness_evals := fun i z => (t.deep_values z).witness_values i
  quotient_evals := fun j x => (t.fri_values x).quotient_values j

/-- Project a `Qbar` witness oracle to the legacy witness-only transcript on
`qs.Q_F`.

For the adapter path the semantic DEEP query set is `Prob.galoisClosure qs.Q_F`;
`data.h_deep_query_mem` embeds those points into the enlarged `Qbar`
environment. -/
def projectQbarOracleToJointWitnessEvaluation
    (data : AIRLayerTwoCosetReconstructionData
      (K := GaloisField p e) air H g (Prob.galoisClosure qs.Q_F) qs.Q_D) :
    (data.Qbar → WitnessValueVector (GaloisField p e) M) →
      JointEvaluationSpace p e qs.Q_F M :=
  fun oracle i z => oracle ⟨z.1, data.h_deep_query_mem z.1 z.2⟩ i

/-- The concrete `Qbar` randomized witness law restricts to the existing
witness-only joint law on the DEEP query set.

This discharges the adapter bridge for the paper-shaped Lemma 1 (Extension field evaluation)
source law: both sides are the same product
randomizer measure pushed through the same masked-evaluation function, with the
left side first evaluating on the enlarged `Qbar` environment and then
projecting back to `galoisClosure qs.Q_F`. -/
theorem qbarRandomizedWitnessMeasure_projectQbarOracleToJointWitnessEvaluation_eq
    (data : AIRLayerTwoCosetReconstructionData
      (K := GaloisField p e) air H g (Prob.galoisClosure qs.Q_F) qs.Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [DiscreteMeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    (w : Fin M → Polynomial (ZMod p)) :
    Measure.map (projectQbarOracleToJointWitnessEvaluation
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (qs := qs) data)
      (qbarRandomizedWitnessMeasure (M := M) (h := hdeg) H data.Qbar w) =
    jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg := by
  rw [qbarRandomizedWitnessMeasure, jointRandomizedWitnessEvaluationMeasure]
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Instantiate the legacy AIR quotient-measure interface from the paper-shaped
`Qbar` pushforward measure.

This is an adapter, not a new primitive law: quotient and joint measures are
deterministic projections of `airPaperLayerTwoJointMeasure`. The semantic
transcript is queried on `Prob.galoisClosure qs.Q_F`, so its witness component
has the same domain as the wrapper's witness-only transcript. -/
def airPaperAIRQuotientMeasureInterface
    (challenges : AIRChallenges (GaloisField p e))
    (data : AIRLayerTwoCosetReconstructionData
      (K := GaloisField p e) air H g (Prob.galoisClosure qs.Q_F) qs.Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    (bar_interface :
      AIRQbarWitnessMeasureInterface
        (K := GaloisField p e) (air := air) (H := H) (g := g)
        (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) data)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    AIRQuotientMeasureInterface H hdeg M air.reducedDegree n_F n_D qs h_bound where
  μ_quotient := by
    intro _inst w
    exact
      Measure.map
        (projectAIRPaperLayerTwoToQuotientEvaluationSpace
          (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
          (qs := qs) air.reducedDegree)
        (airPaperLayerTwoJointMeasure
          (K := GaloisField p e) (air := air) (H := H) (g := g)
          challenges data bar_interface w)
  h_quotient_witness_independent := by
    intro _inst w w'
    exact congrArg
      (Measure.map
        (projectAIRPaperLayerTwoToQuotientEvaluationSpace
          (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
          (qs := qs) air.reducedDegree))
      (airPaperLayerTwoJointMeasure_witness_independent
        (K := GaloisField p e) (air := air) (H := H) (g := g)
        challenges data bar_interface w w')
  μ_joint := by
    intro _inst w
    exact
      Measure.map
        (projectAIRPaperLayerTwoToJointWitnessQuotientSpace
          (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
          (qs := qs) air.reducedDegree)
        (airPaperLayerTwoJointMeasure
          (K := GaloisField p e) (air := air) (H := H) (g := g)
          challenges data bar_interface w)
  h_joint_witness_independent := by
    intro _inst w w'
    exact congrArg
      (Measure.map
        (projectAIRPaperLayerTwoToJointWitnessQuotientSpace
          (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
          (qs := qs) air.reducedDegree))
      (airPaperLayerTwoJointMeasure_witness_independent
        (K := GaloisField p e) (air := air) (H := H) (g := g)
        challenges data bar_interface w w')

/-- The paper adapter's witness marginal reduces to the corresponding `Qbar`
oracle marginal.

This theorem isolates the only compatibility fact needed to turn the
paper-shaped quotient interface into a full `AIRLayerTwoImplementation`: the
projection of the `Qbar` witness law to `galoisClosure qs.Q_F` must be the
existing witness-only randomized evaluation law. For the concrete
`qbarRandomizedWitnessMeasure` source this is the expected restriction of the
same randomizer family; keeping it as a named hypothesis avoids hiding that
bridge inside the quotient interface. -/
def airPaperAIRMarginalCompatibilityOfQbarProjection
    (challenges : AIRChallenges (GaloisField p e))
    (data : AIRLayerTwoCosetReconstructionData
      (K := GaloisField p e) air H g (Prob.galoisClosure qs.Q_F) qs.Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [DiscreteMeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    (bar_interface :
      AIRQbarWitnessMeasureInterface
        (K := GaloisField p e) (air := air) (H := H) (g := g)
        (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) data)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (QuotientEvaluationSpace p e air.reducedDegree qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    (h_qbar_witness_marginal :
      ∀ w : Fin M → Polynomial (ZMod p),
        Measure.map (projectQbarOracleToJointWitnessEvaluation
            (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
            (qs := qs) data)
          (bar_interface.μ_bar w) =
        jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg) :
    AIRMarginalCompatibility H hdeg M air.reducedDegree n_F n_D qs h_bound
      (airPaperAIRQuotientMeasureInterface
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (qs := qs) challenges data bar_interface h_bound) where
  h_marginal_compatible := by
    intro w
    calc
      Measure.map projectToWitnessOnly
          ((airPaperAIRQuotientMeasureInterface
            (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
            (qs := qs) challenges data bar_interface h_bound).μ_joint w)
          =
        Measure.map
          (fun t =>
            projectToWitnessOnly
              (projectAIRPaperLayerTwoToJointWitnessQuotientSpace
                (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
                (qs := qs) air.reducedDegree t))
          (airPaperLayerTwoJointMeasure
            (K := GaloisField p e) (air := air) (H := H) (g := g)
            challenges data bar_interface w) := by
            change
              Measure.map projectToWitnessOnly
                (Measure.map
                  (projectAIRPaperLayerTwoToJointWitnessQuotientSpace
                    (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
                    (qs := qs) air.reducedDegree)
                  (airPaperLayerTwoJointMeasure
                    (K := GaloisField p e) (air := air) (H := H) (g := g)
                    challenges data bar_interface w)) =
              Measure.map
                (fun t =>
                  projectToWitnessOnly
                    (projectAIRPaperLayerTwoToJointWitnessQuotientSpace
                      (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
                      (qs := qs) air.reducedDegree t))
                (airPaperLayerTwoJointMeasure
                  (K := GaloisField p e) (air := air) (H := H) (g := g)
                  challenges data bar_interface w)
            rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
            rfl
      _ =
        Measure.map (projectQbarOracleToJointWitnessEvaluation
            (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
            (qs := qs) data)
          (bar_interface.μ_bar w) := by
            rw [airPaperLayerTwoJointMeasure]
            rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
            rfl
      _ = jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg :=
            h_qbar_witness_marginal w

/-- Concrete marginal compatibility for the paper-shaped AIR adapter when the
`Qbar` source law is instantiated by generalized Lemma 1 (Extension field evaluation).

This removes the extra witness-marginal bridge from the main adapter path: for
the concrete `qbarRandomizedWitnessMeasure`, projecting the enlarged `Qbar`
witness oracle back to `galoisClosure qs.Q_F` is exactly the existing
witness-only joint randomized evaluation law. -/
def airPaperAIRMarginalCompatibilityOfCorrectionInterpolable
    (challenges : AIRChallenges (GaloisField p e))
    (data : AIRLayerTwoCosetReconstructionData
      (K := GaloisField p e) air H g (Prob.galoisClosure qs.Q_F) qs.Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [DiscreteMeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (QuotientEvaluationSpace p e air.reducedDegree qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_corr : QbarWitnessCorrectionInterpolable (p := p) H data.Qbar hdeg) :
    AIRMarginalCompatibility H hdeg M air.reducedDegree n_F n_D qs h_bound
      (airPaperAIRQuotientMeasureInterface
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (qs := qs) challenges data
        (airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
          (K := GaloisField p e) (M := M) (air := air) (H := H) (g := g)
          (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) (h := hdeg)
          data h_corr)
        h_bound) :=
  airPaperAIRMarginalCompatibilityOfQbarProjection
    (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
    (air := air) (H := H) (g := g) (qs := qs) challenges data
    (airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
      (K := GaloisField p e) (M := M) (air := air) (H := H) (g := g)
      (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) (h := hdeg)
      data h_corr)
    h_bound
    (fun w => by
      simpa [airQbarWitnessMeasureInterfaceOfCorrectionInterpolable] using
        qbarRandomizedWitnessMeasure_projectQbarOracleToJointWitnessEvaluation_eq
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (air := air) (H := H) (g := g) (qs := qs) data w)

/-- Concrete marginal compatibility for the paper-shaped AIR adapter from the
paper envelope facts: minpoly-degree budget and trace-domain avoidance.

This is the query-environment-facing version of
`airPaperAIRMarginalCompatibilityOfCorrectionInterpolable`. -/
def airPaperAIRMarginalCompatibilityOfMinpolyBounds
    [Algebra.IsIntegral (ZMod p) (GaloisField p e)]
    (challenges : AIRChallenges (GaloisField p e))
    (data : AIRLayerTwoCosetReconstructionData
      (K := GaloisField p e) air H g (Prob.galoisClosure qs.Q_F) qs.Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [DiscreteMeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (QuotientEvaluationSpace p e air.reducedDegree qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_sum : (∑ z ∈ data.Qbar, (minpoly (ZMod p) z).natDegree) ≤ hdeg)
    (h_trace_avoid : ∀ z : data.Qbar,
      z.1 ∉ embeddedTraceDomain (K := GaloisField p e) H) :
    AIRMarginalCompatibility H hdeg M air.reducedDegree n_F n_D qs h_bound
      (airPaperAIRQuotientMeasureInterface
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (qs := qs) challenges data
        (airQbarWitnessMeasureInterfaceOfMinpolyBounds
          (K := GaloisField p e) (M := M) (air := air) (H := H) (g := g)
          (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) (h := hdeg)
          data h_sum h_trace_avoid)
        h_bound) :=
  airPaperAIRMarginalCompatibilityOfQbarProjection
    (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
    (air := air) (H := H) (g := g) (qs := qs) challenges data
    (airQbarWitnessMeasureInterfaceOfMinpolyBounds
      (K := GaloisField p e) (M := M) (air := air) (H := H) (g := g)
      (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) (h := hdeg)
      data h_sum h_trace_avoid)
    h_bound
    (fun w => by
      simpa [airQbarWitnessMeasureInterfaceOfMinpolyBounds,
        airQbarWitnessMeasureInterfaceOfCertificate,
        airQbarWitnessMeasureInterfaceOfVanishingInverse,
        airQbarWitnessMeasureInterfaceOfCorrectionInterpolable] using
        qbarRandomizedWitnessMeasure_projectQbarOracleToJointWitnessEvaluation_eq
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (air := air) (H := H) (g := g) (qs := qs) data w)

/-- Concrete marginal compatibility for the paper-shaped AIR adapter from a
finite-dimensional `Qbar` cardinality budget and trace-domain avoidance.

This is the form consumed by the paper query-environment cardinality theorem:
`|Qbar|` is bounded first, then finite dimensionality turns that into the
minimal-polynomial degree budget needed by Lemma 1 (Extension field evaluation). -/
def airPaperAIRMarginalCompatibilityOfFiniteDimensionalBounds
    [Algebra.IsIntegral (ZMod p) (GaloisField p e)]
    [FiniteDimensional (ZMod p) (GaloisField p e)]
    (challenges : AIRChallenges (GaloisField p e))
    (data : AIRLayerTwoCosetReconstructionData
      (K := GaloisField p e) air H g (Prob.galoisClosure qs.Q_F) qs.Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [DiscreteMeasurableSpace (data.Qbar → WitnessValueVector (GaloisField p e) M)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (QuotientEvaluationSpace p e air.reducedDegree qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointWitnessQuotientSpace p e M air.reducedDegree qs.Q_F qs.Q_D)]
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_budget : Module.finrank (ZMod p) (GaloisField p e) * data.Qbar.card ≤ hdeg)
    (h_trace_avoid : ∀ z : data.Qbar,
      z.1 ∉ embeddedTraceDomain (K := GaloisField p e) H) :
    AIRMarginalCompatibility H hdeg M air.reducedDegree n_F n_D qs h_bound
      (airPaperAIRQuotientMeasureInterface
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (qs := qs) challenges data
        (airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
          (K := GaloisField p e) (M := M) (air := air) (H := H) (g := g)
          (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) (h := hdeg)
          data h_budget h_trace_avoid)
        h_bound) :=
  airPaperAIRMarginalCompatibilityOfQbarProjection
    (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
    (air := air) (H := H) (g := g) (qs := qs) challenges data
    (airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
      (K := GaloisField p e) (M := M) (air := air) (H := H) (g := g)
      (Q_F := Prob.galoisClosure qs.Q_F) (Q_D := qs.Q_D) (h := hdeg)
      data h_budget h_trace_avoid)
    h_bound
    (fun w => by
      simpa [airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds,
        airQbarWitnessMeasureInterfaceOfMinpolyBounds,
        airQbarWitnessMeasureInterfaceOfCertificate,
        airQbarWitnessMeasureInterfaceOfVanishingInverse,
        airQbarWitnessMeasureInterfaceOfCorrectionInterpolable] using
        qbarRandomizedWitnessMeasure_projectQbarOracleToJointWitnessEvaluation_eq
        (p := p) (e := e) (M := M) (hdeg := hdeg) (n_F := n_F) (n_D := n_D)
        (air := air) (H := H) (g := g) (qs := qs) data w)

end AIRPaperAdapterInterface

end ZkStarks
