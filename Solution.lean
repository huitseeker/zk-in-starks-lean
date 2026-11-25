module

public import Mathlib

public import ZkStarks

public section

@[expose] section

noncomputable section

/-!
# Solution: randomized STARK witnesses evaluate independently of the witness

This is the proved counterpart to `Challenge.lean` for the formalization of
Ulrich Haböck and Al Kindi, *A note adding zero-knowledge to STARK*
(IACR ePrint 2024/1037), Lemma 1 (extension field evaluation).

The paper randomizes each prover witness polynomial `w` over the prime field
`F_p` by adding a vanishing-polynomial multiple, `ŵ = w + v_H · r`, where
`v_H = ∏_{h ∈ H} (X - h)` vanishes on the trace domain `H` and `r` is a fresh
randomizer of degree below `h`. Lemma 1 of the paper states that evaluating
`ŵ` on a query set `Q` inside the extension field `F_{p^e}` yields a
distribution that does not depend on the witness `w`, provided the query set
is disjoint from the trace domain and the degree budget `e · |Q| ≤ h` holds.

Two theorems below record this witness independence in the two forms used by
the paper's zero-knowledge theorems: as equality of the pushforward counting
measures for a single witness, and as equality of the normalized probability
measures for a whole column of `M` witnesses.

Every definition below is restated directly over Mathlib, identically to
the Challenge module, so the compared declarations have the same types. The
DecidableEq arguments used by the closure construction are pinned explicitly
so both modules elaborate identically, and the measurable structures are the
canonical discrete (top) ones. The proofs delegate to the checked
development in `ZkStarks`, which unfolds definitionally to these
statements.
-/

namespace ZkStarksPaper

open Polynomial MeasureTheory
open scoped Classical

/-! ## Canonical finiteness and order structures on the extension field -/

/-- The extension field `F_{p^e}` is finite. -/
instance instGaloisFieldFintype {p : ℕ} [Fact p.Prime] {e : ℕ} : Fintype (GaloisField p e) :=
  Fintype.ofFinite (GaloisField p e)

/-- A total order on the extension field, lifted from an enumeration
equivalence. This makes set membership and image formation decidable. -/
noncomputable instance instGaloisFieldLinearOrder {p : ℕ} [Fact p.Prime] {e : ℕ} : LinearOrder (GaloisField p e) :=
  letI := Fintype.equivFin (GaloisField p e)
  LinearOrder.lift' (Fintype.equivFin (GaloisField p e)).toEmbedding
    (Fintype.equivFin (GaloisField p e)).injective


/-! ## Statement-level definitions -/

/-- The vanishing polynomial of a finite set: the monic polynomial whose root
set is exactly that set. -/
def vanishingPoly {F : Type*} [Field F] (S : Finset F) : Polynomial F :=
  S.prod (fun s => (X - C s))

/-- The finite type of polynomials over `F_p` of degree strictly less than
`h`. This is the sample space from which the randomizer `r` is drawn. -/
abbrev PolynomialsDegreeLt (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
  { poly : Polynomial (ZMod p) // poly.degree < h }

/-- The monomial basis construction: given coefficients for degrees 0..h-1,
build the polynomial Σᵢ cᵢ·Xⁱ -/
def PolynomialsDegreeLt.fromCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (coeffs : Fin h → ZMod p) : PolynomialsDegreeLt p h :=
  ⟨∑ i : Fin h, Polynomial.monomial i.val (coeffs i), by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h_eq
    · -- Case: m = i.val, but i.val < h ≤ m, contradiction
      omega
    · -- Case: m ≠ i.val, coefficient is 0
      rfl
  ⟩

/-- Extract coefficients from a polynomial of degree < h -/
def PolynomialsDegreeLt.toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (poly : PolynomialsDegreeLt p h) : Fin h → ZMod p :=
  fun i => poly.val.coeff i.val

/-- Reconstructing a bounded-degree polynomial from its coefficients is
exact. -/
lemma PolynomialsDegreeLt.fromCoeffs_toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (poly : PolynomialsDegreeLt p h) :
    PolynomialsDegreeLt.fromCoeffs (PolynomialsDegreeLt.toCoeffs poly) = poly := by
  apply Subtype.ext
  ext m
  change (∑ i : Fin h, Polynomial.monomial i.val (poly.val.coeff i.val)).coeff m =
    poly.val.coeff m
  by_cases hm : m < h
  · let i : Fin h := ⟨m, hm⟩
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hji
      have hne : j.val ≠ m := by
        intro h_eq
        apply hji
        exact Fin.eq_of_val_eq (h_eq.trans rfl)
      simp [Polynomial.coeff_monomial, hne]
    · simp [i]
  · have hzero : poly.val.coeff m = 0 := by
      have hdeg : poly.val.degree < h := poly.2
      rw [Polynomial.degree_lt_iff_coeff_zero] at hdeg
      exact hdeg m (le_of_not_gt hm)
    rw [Polynomial.finsetSum_coeff, hzero]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial]
    by_cases h_eq : i.val = m
    · exfalso
      exact hm (h_eq.symm ▸ i.is_lt)
    · simp [h_eq]

/-- Randomizers of degree below `h` are equivalent to their coefficient
vectors, so the sample space is finite. -/
def PolynomialsDegreeLt.equivFun {p : ℕ} [Fact p.Prime] {h : ℕ} :
    PolynomialsDegreeLt p h ≃ (Fin h → ZMod p) where
  toFun := PolynomialsDegreeLt.toCoeffs
  invFun := PolynomialsDegreeLt.fromCoeffs
  left_inv poly := by
    simpa using PolynomialsDegreeLt.fromCoeffs_toCoeffs poly
  right_inv coeffs := by
    funext i
    simp [toCoeffs, fromCoeffs, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x hx_ne _
      have h_ne : x.val ≠ i.val := by
        intro h_eq
        have h_x_eq_i : x = i := by
          apply Fin.eq_of_val_eq
          exact h_eq
        contradiction
      simp [h_ne]
    · simp

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : Fintype (PolynomialsDegreeLt p h) := by
  have h_eq : PolynomialsDegreeLt p h ≃ (Fin h → ZMod p) := PolynomialsDegreeLt.equivFun
  apply Fintype.ofEquiv (Fin h → ZMod p) h_eq.symm

/-- The Frobenius orbit of a set: for each element, all `e` iterates of the
Frobenius endomorphism `x ↦ x ^ p`. -/
abbrev galoisOrbit
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  @Finset.biUnion (GaloisField p e) (GaloisField p e)
    (fun a b => Classical.propDecidable (a = b)) Q
    (fun x => @Finset.image ℕ (GaloisField p e)
      (fun a b => Classical.propDecidable (a = b))
      (fun i => x ^ (p ^ i)) (Finset.range e))

/-- The Galois closure `Q̄` of a query set: the union of the Frobenius orbits
of its elements. Every `F_p`-linear evaluation functional is determined by its
values on this closure. -/
abbrev galoisClosure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  galoisOrbit Q

/-- The evaluation space over a query set: functions from the Galois closure
`Q̄` to the extension field. A query transcript is an element of this
space. -/
abbrev EvaluationSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Type :=
  galoisClosure Q → GaloisField p e

/-- The randomized witness evaluation at one point: `ŵ(q) = w(q) + v_H(q) ·
r(q)`, evaluated in the extension field. -/
def randomizedWitnessEval
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (r : Polynomial (ZMod p))
    (q : GaloisField p e) : GaloisField p e :=
  let v_H := vanishingPoly H
  let w_eval := w.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q
  let v_H_eval := v_H.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q
  let r_eval := r.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q
  w_eval + v_H_eval * r_eval

/-- The randomized witness evaluation map on the closure: the vector
`(ŵ(z))_{z ∈ Q̄}` for fixed witness `w` and randomizer `r`. -/
def randomizedWitnessEvaluationFun
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) :
    Polynomial (ZMod p) → EvaluationSpace Q :=
  fun r q => randomizedWitnessEval H w r q

/-- The counting measure on randomizers of degree below `h`: every
randomizer has equal weight one. -/
def uniformPolynomialCountingMeasure
    (p : ℕ) [Fact p.Prime] (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)] :
    Measure (PolynomialsDegreeLt p h) :=
  Measure.count

/-- The pushforward counting measure of randomized witness evaluation: draw a
uniform randomizer of degree below `h` and evaluate `ŵ` on the closure
`Q̄`. -/
def randomizedWitnessEvaluationCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q) :=
  Measure.map (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H w Q r.val)
    (uniformPolynomialCountingMeasure p h)

/-- The normalized randomized witness evaluation law: the probability measure
obtained by normalizing the pushforward counting measure. -/
def randomizedWitnessEvaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q) :=
  Measure.map (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H w Q r.val)
    (((Fintype.card (PolynomialsDegreeLt p h) : ENNReal)⁻¹) • Measure.count)

/-- The joint evaluation space for a column of `M` witnesses. -/
abbrev JointEvaluationSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (M : ℕ) : Type :=
  Fin M → EvaluationSpace Q

instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {M : ℕ}
    [MeasurableSpace (EvaluationSpace Q)] :
    MeasurableSpace (JointEvaluationSpace p e Q M) :=
  by
    delta JointEvaluationSpace
    infer_instance

/-- The joint randomized evaluation map: draw independent randomizers
`r_i` of degree below `h` for each witness and evaluate every `ŵ_i` on the
closure. -/
def jointRandomizedWitnessEvaluationFun
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M h : ℕ}
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) :
    (Fin M → PolynomialsDegreeLt p h) → JointEvaluationSpace p e Q M :=
  fun r i => randomizedWitnessEvaluationFun H (w i) Q (r i).val

/-- The joint pushforward counting measure: independent uniform randomizers
for the whole witness column. -/
def jointRandomizedWitnessEvaluationCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M : ℕ}
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (JointEvaluationSpace p e Q M) :=
  Measure.map (jointRandomizedWitnessEvaluationFun (h := h) H w Q)
    (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h))

/-- The normalized joint randomized witness evaluation law. -/
def jointRandomizedWitnessEvaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M : ℕ}
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (JointEvaluationSpace p e Q M) :=
  let card := Fintype.card (Fin M → PolynomialsDegreeLt p h)
  ((card : ENNReal)⁻¹) • jointRandomizedWitnessEvaluationCountingMeasure H w Q h

/-! ## Canonical discrete measurable structures -/

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : MeasurableSpace (PolynomialsDegreeLt p h) :=
  ⊤

instance {p : ℕ} [Fact p.Prime] {h : ℕ} :
    DiscreteMeasurableSpace (PolynomialsDegreeLt p h) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {Q : Finset (GaloisField p e)} :
    MeasurableSpace (EvaluationSpace Q) :=
  ⊤

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {Q : Finset (GaloisField p e)} :
    DiscreteMeasurableSpace (EvaluationSpace Q) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-! ## Witness independence (Lemma 1) -/

/-- Count-measure witness independence from the paper's degree budget: if the
degree budget `e · |Q| ≤ h` holds and the query set avoids the embedded trace
domain, then the randomized evaluation counting measure does not depend on
the witness. -/
theorem witness_independence_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationCountingMeasure H w1 Q h =
      randomizedWitnessEvaluationCountingMeasure H w2 Q h := by
  exact ZkStarks.Prob.witness_independence_of_card_mul_le H w1 w2 Q h h_card h_disjoint

/-- Normalized joint witness independence from the paper's degree budget: the
joint randomized evaluation probability law for a whole column of `M`
witnesses does not depend on the witness column, under the same degree budget
and disjointness hypotheses. -/
theorem jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
    {M p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h := by
  exact ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
    H w w' Q h h_card h_disjoint

end ZkStarksPaper
