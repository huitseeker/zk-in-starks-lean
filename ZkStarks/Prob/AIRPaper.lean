module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ZkStarks.Lemmas.AIRSemantics
public import ZkStarks.Lemmas.AIR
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
  rw [qbarMinpolyProduct, Polynomial.eval₂_finsetProd]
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
  μ_bar w := qbarRandomizedWitnessCountingMeasure (M := M) (h := h) H data.Qbar w
  h_bar_witness_independent w w' :=
    qbarRandomizedWitnessCountingMeasure_witness_independent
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

/-- Paper-environment constructor for the `Qbar` witness law.

The splitting-field environment supplies the paper cardinality bound for
`Qbar`. Generalized Lemma 1 (Extension field evaluation) over `Qbar` follows:
the descended base-field envelope polynomial has degree at most the paper's
bound `2·d·(e·n_F + n_D) + n_D`, and the trace-avoidance hypothesis gives the
`v_H` inverse. The budget hypothesis is exactly the paper's lower bound of
condition (3), with no extension-degree factor. -/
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
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_trace_avoid :
      ∀ z : (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar,
        z.1 ∉ embeddedTraceDomain (K := Ksplit) H) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfCertificate
    (K := Ksplit) (air := air) (H := H) (g := g) (h := h)
    (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
    (Q_D := Q_D)
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)
    (qbarBaseFieldEnvelopeVanishingInverseCertificate
      (Ksplit := Ksplit) (p := p) (e := e) env h_nF h_nD h_budget h_trace_avoid)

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
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_envelope_trace :
      AIREnvelopeTraceAvoidance (p := p) (e := e) Ksplit H g
        air.reducedDegree Q_F_base Q_D) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
    (p := p) (e := e) env h_nF h_nD h_budget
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
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (h_exclusion :
      AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g
        air.reducedDegree Q_F_base Q_D) :
    AIRQbarWitnessMeasureInterface
      (K := Ksplit) (air := air) (H := H) (g := g)
      (Q_F := liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base)
      (Q_D := Q_D)
      (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env) :=
  airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeTraceAvoidance
    (p := p) (e := e) env h_nF h_nD h_budget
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
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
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
    (p := p) (e := e) env h_nF h_nD h_budget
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
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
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
    (p := p) (e := e) env h_nF h_nD h_budget
    (AIREnvelopeTraceExclusion.ofFullQueryDomains
      (p := p) (e := e) h_QF_subset h_QD_subset)

/-- Exact-budget variant of
`airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains`.

This is the paper-facing convenience constructor: choose `h` to be exactly the
paper's masking budget `2·d·(e·n_F + n_D) + n_D`
(`airLayerTwoMaskingBudget`, with no extension-degree factor) and provide
full-domain membership for the query sets. -/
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
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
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
    env h_nF h_nD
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
  /-- The full semantic Layer 2 transcript law, including every DEEP and FRI
  witness and quotient opening. -/
  μ_transcript :
    (w : Fin M → Polynomial (ZMod p)) →
      Measure (AIRLayerTwoQueryTranscript K M d Q_F Q_D)
  /-- The full semantic Layer 2 transcript law is witness-independent. -/
  h_transcript_witness_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_transcript w = μ_transcript w'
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
  μ_transcript := by
    intro w
    exact
      airPaperLayerTwoJointMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w
  h_transcript_witness_independent := by
    intro w w'
    exact
      airPaperLayerTwoJointMeasure_witness_independent
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w w'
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
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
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
      (p := p) (e := e) env h_nF h_nD h_QF_subset h_QD_subset)

/-- Generic paper-shaped Layer 2 implementation from a splitting-field setup and
full paper-safe query-domain membership.

This is the sampler-facing constructor for Protocol 3 (IOP for AIR using DEEP-ALI):
callers provide the paper envelope splitting setup, a root provider, and query
sets contained in the full safe domains. The paper masking budget
`2·d·(e·n_F + n_D) + n_D`, protocol-side zero conditions, recovery-coset
avoidance, and envelope trace avoidance are assembled internally. -/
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
      (p := p) (e := e) (env := env) challenges h_nF h_nD h_QF_subset h_QD_subset

/-- Paper-package exact-budget generic Layer 2 implementation for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is the paper-facing constructor: `AIRPaperFieldSetup` records the abstract
finite field `K` and root data used in Lemma 3 (Quotient components), while
`AIRPaperQuerySetSetup` records the paper-safe query-set assumptions. Executable
samplers are optional adapters into this package, not part of this theorem path. -/
-- span: paper=lem:air:evaluation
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

end AIRPaperLayerTwoMeasures

end ZkStarks
