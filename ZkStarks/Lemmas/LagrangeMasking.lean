module
public import ZkStarks.Lemmas.CanonicalMasking
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace ZkStarks

/-! Lagrange masks hide any component family with the same weighted quotient
values. The first `n` masks are independent. The final component preserves the
quotient identity. Interpolation realizes changes between different component
families using actual degree-bounded polynomial masks. -/

variable {F : Type*} [Field F] {n : ℕ}

/-- The paper's masks for `n + 1` Lagrange quotient components at one point.
`v i` is the coset vanishing polynomial value and `c i` its selector constant. -/
def lagrangeMaskValues (v c q : Fin (n + 1) → F) (t : Fin n → F) :
    Fin (n + 1) → F :=
  Fin.snoc (fun i => q i.castSucc + v i.castSucc * t i)
    (q (Fin.last n) - v (Fin.last n) *
      ((c (Fin.last n))⁻¹ * ∑ i, c i.castSucc * t i))

/-- Divide the selector identity by the common product of coset vanishing
values. This is valid at points outside every decomposition coset. -/
def lagrangeValueSum (v c q : Fin (n + 1) → F) : F :=
  ∑ i, c i / v i * q i

theorem lagrangeMaskValues_add
    (v c q : Fin (n + 1) → F) (t u : Fin n → F) :
    lagrangeMaskValues v c (lagrangeMaskValues v c q t) u =
      lagrangeMaskValues v c q (t + u) := by
  funext i
  cases i using Fin.lastCases <;>
    simp [lagrangeMaskValues, mul_add, Finset.sum_add_distrib] <;> ring

theorem lagrangeValueSum_mask
    (v c q : Fin (n + 1) → F) (t : Fin n → F)
    (hv : ∀ i, v i ≠ 0) (hc : c (Fin.last n) ≠ 0) :
    lagrangeValueSum v c (lagrangeMaskValues v c q t) =
      lagrangeValueSum v c q := by
  have hfirst :
      (∑ i : Fin n, c i.castSucc / v i.castSucc * (v i.castSucc * t i)) =
        ∑ i : Fin n, c i.castSucc * t i :=
    Finset.sum_congr rfl fun i _ => by field_simp [hv i.castSucc]
  have hlast :
      c (Fin.last n) / v (Fin.last n) *
        (v (Fin.last n) * ((c (Fin.last n))⁻¹ *
          ∑ i : Fin n, c i.castSucc * t i)) =
        ∑ i : Fin n, c i.castSucc * t i := by
    field_simp [hv (Fin.last n), hc]
  simp only [lagrangeValueSum, Fin.sum_univ_castSucc, lagrangeMaskValues,
    Fin.snoc_castSucc, Fin.snoc_last, mul_add, mul_sub, Finset.sum_add_distrib,
    hfirst, hlast]
  ring

/-- Any two component families with the same quotient value differ by one
Lagrange mask. Nonvanishing is needed for the first `n` free coordinates and
for recovering the final component from the quotient identity. -/
theorem lagrangeMaskValues_exists_of_sum_eq
    (v c q q' : Fin (n + 1) → F) (hv : ∀ i, v i ≠ 0) (hc : c (Fin.last n) ≠ 0)
    (h : lagrangeValueSum v c q' = lagrangeValueSum v c q) :
    ∃ delta : Fin n → F, lagrangeMaskValues v c q' delta = q :=
  let delta : Fin n → F := fun i =>
    (q i.castSucc - q' i.castSucc) / v i.castSucc
  have hfirst (i : Fin n) :
      lagrangeMaskValues v c q' delta i.castSucc = q i.castSucc := by
    simp only [lagrangeMaskValues, Fin.snoc_castSucc, delta]
    field_simp [hv i.castSucc]
    ring
  have hsum : lagrangeValueSum v c (lagrangeMaskValues v c q' delta) =
      lagrangeValueSum v c q :=
    h ▸ lagrangeValueSum_mask v c q' delta hv hc
  have hlast : lagrangeMaskValues v c q' delta (Fin.last n) = q (Fin.last n) := by
    apply mul_left_cancel₀ (div_ne_zero hc (hv (Fin.last n)))
    simp only [lagrangeValueSum, Fin.sum_univ_castSucc, hfirst] at hsum
    exact add_left_cancel hsum
  ⟨delta, funext fun i => Fin.lastCases hlast hfirst i⟩

/-- A reference component family determined only by the quotient value. -/
def lagrangeDecode (v c : Fin (n + 1) → F) (total : F) : Fin (n + 1) → F :=
  Fin.snoc (fun _ => 0) (v (Fin.last n) / c (Fin.last n) * total)

theorem lagrangeValueSum_decode
    (v c : Fin (n + 1) → F) (total : F)
    (hv : v (Fin.last n) ≠ 0) (hc : c (Fin.last n) ≠ 0) :
    lagrangeValueSum v c (lagrangeDecode v c total) = total := by
  simp only [lagrangeValueSum, Fin.sum_univ_castSucc, lagrangeDecode,
    Fin.snoc_castSucc, Fin.snoc_last, mul_zero, Finset.sum_const_zero, zero_add]
  field_simp

/-- Product-form selectors used by the Lagrange decomposition. -/
def lagrangeSelectorPolynomial
    (vanishing : Fin (n + 1) → Polynomial F) (c : Fin (n + 1) → F)
    (i : Fin (n + 1)) : Polynomial F :=
  Polynomial.C (c i) * ∏ j ∈ Finset.univ.erase i, vanishing j

theorem lagrangeSelectorPolynomial_mul_vanishing
    (vanishing : Fin (n + 1) → Polynomial F) (c : Fin (n + 1) → F)
    (i : Fin (n + 1)) :
    lagrangeSelectorPolynomial vanishing c i * vanishing i =
      Polynomial.C (c i) * ∏ j, vanishing j := by
  rw [lagrangeSelectorPolynomial, mul_assoc,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- Actual masked polynomials, including the final selector correction. -/
def lagrangeMaskPolynomials
    (vanishing : Fin (n + 1) → Polynomial F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial F) : Fin (n + 1) → Polynomial F :=
  Fin.snoc (fun i => q i.castSucc + vanishing i.castSucc * t i)
    (q (Fin.last n) - vanishing (Fin.last n) *
      (Polynomial.C ((c (Fin.last n))⁻¹) * ∑ i, Polynomial.C (c i.castSucc) * t i))

theorem eval_lagrangeMaskPolynomials
    (vanishing : Fin (n + 1) → Polynomial F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial F) (z : F) :
    (fun i => (lagrangeMaskPolynomials vanishing c q t i).eval z) =
      lagrangeMaskValues (fun i => (vanishing i).eval z) c
        (fun i => (q i).eval z) (fun i => (t i).eval z) := by
  funext i
  cases i using Fin.lastCases <;>
    simp [lagrangeMaskPolynomials, lagrangeMaskValues, Polynomial.eval_finsetSum]

/-- Masking preserves the full polynomial identity, including at coset nodes. -/
theorem lagrangeMaskPolynomials_preserves_decomposition
    (vanishing : Fin (n + 1) → Polynomial F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial F)
    (hc : c (Fin.last n) ≠ 0) : (∑ i, lagrangeSelectorPolynomial vanishing c i *
      lagrangeMaskPolynomials vanishing c q t i) =
        ∑ i, lagrangeSelectorPolynomial vanishing c i * q i := by
  have hfirst :
      (∑ i : Fin n, lagrangeSelectorPolynomial vanishing c i.castSucc *
        (vanishing i.castSucc * t i)) =
      (∏ j, vanishing j) * (∑ i : Fin n, Polynomial.C (c i.castSucc) * t i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, lagrangeSelectorPolynomial_mul_vanishing]
    ring
  have hlast :
      lagrangeSelectorPolynomial vanishing c (Fin.last n) *
        (vanishing (Fin.last n) * (Polynomial.C ((c (Fin.last n))⁻¹) *
          ∑ i : Fin n, Polynomial.C (c i.castSucc) * t i)) =
      (∏ j, vanishing j) * (∑ i : Fin n, Polynomial.C (c i.castSucc) * t i) := by
    rw [← mul_assoc, lagrangeSelectorPolynomial_mul_vanishing]
    have hC : Polynomial.C (c (Fin.last n)) *
        Polynomial.C ((c (Fin.last n))⁻¹) = (1 : Polynomial F) := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
    calc
      _ = (Polynomial.C (c (Fin.last n)) * Polynomial.C ((c (Fin.last n))⁻¹)) *
          ((∏ j, vanishing j) * ∑ i : Fin n, Polynomial.C (c i.castSucc) * t i) := by ring
      _ = _ := by rw [hC, one_mul]
  simp only [Fin.sum_univ_castSucc, lagrangeMaskPolynomials,
    Fin.snoc_castSucc, Fin.snoc_last, mul_add, mul_sub, Finset.sum_add_distrib,
    hfirst, hlast]
  ring

/-- The full quotient identity determines the weighted total at every query
outside the decomposition cosets. Individual components remain unrestricted. -/
theorem lagrangeValueSum_of_decomposition
    (vanishing : Fin (n + 1) → Polynomial F) (c : Fin (n + 1) → F)
    (q : Polynomial F) (components : Fin (n + 1) → Polynomial F)
    (h_decomposition : q = ∑ i, lagrangeSelectorPolynomial vanishing c i * components i)
    (z : F) (hv : ∀ i, (vanishing i).eval z ≠ 0) :
    lagrangeValueSum (fun i => (vanishing i).eval z) c (fun i => (components i).eval z) =
      q.eval z / ∏ i, (vanishing i).eval z := by
  have hi (i : Fin (n + 1)) :
      (lagrangeSelectorPolynomial vanishing c i).eval z =
        (c i * ∏ j, (vanishing j).eval z) / (vanishing i).eval z := by
    apply (eq_div_iff (hv i)).2
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] using
      congrArg (Polynomial.eval z) (lagrangeSelectorPolynomial_mul_vanishing vanishing c i)
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => hv i))).2
  rw [lagrangeValueSum, h_decomposition, Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, hi]
  ring

open scoped Classical

/-- On a coset the selector identity fixes one component. Elsewhere use
the quotient divided by the common product of the vanishing values. -/
def lagrangeObservation (v c q : Fin (n + 1) → F) : F :=
  if h : ∃ j, v j = 0 then q h.choose else lagrangeValueSum v c q

def lagrangeReference (v c : Fin (n + 1) → F) (total : F) : Fin (n + 1) → F :=
  if ∃ j, v j = 0 then fun _ => total else lagrangeDecode v c total

lemma lagrangeReference_observation (v c : Fin (n + 1) → F) (total : F)
    (hc : ∀ i, c i ≠ 0) :
    lagrangeObservation v c (lagrangeReference v c total) = total := by
  unfold lagrangeObservation lagrangeReference
  split
  · simp_all
  · rename_i h
    exact lagrangeValueSum_decode _ _ _ (fun he => h ⟨_, he⟩) (hc _)

/-- Construct the translation on the whole affine hyperplane. If a first
coordinate is fixed by its selector, its mask is free to adjust the last
coordinate. Disjointness ensures this coefficient is nonzero. -/
theorem lagrangeMaskValues_transitive (v c q q' : Fin (n + 1) → F)
    (hv : ∀ i j, v i = 0 → v j = 0 → i = j) (hc : ∀ i, c i ≠ 0)
    (h : lagrangeObservation v c q' = lagrangeObservation v c q) :
    ∃ t, lagrangeMaskValues v c q' t = q := by
  by_cases hit : ∃ j, v j = 0
  · have fixed : ∀ i, v i = 0 → q' i = q i := by
      intro i hi
      rw [hv i hit.choose hi hit.choose_spec]
      simpa only [lagrangeObservation, dite_eq_left hit] using h
    let t := fun i : Fin n => (q i.castSucc - q' i.castSucc) / v i.castSucc
    have first (i : Fin n) : lagrangeMaskValues v c q' t i.castSucc = q i.castSucc := by
      simp only [lagrangeMaskValues, Fin.snoc_castSucc, t]
      by_cases hi : v i.castSucc = 0
      · simp [hi, fixed _ hi]
      · rw [mul_div_cancel₀ _ hi]; ring
    let l := Fin.last n
    by_cases hl : v l = 0
    · refine ⟨t, funext fun i => Fin.lastCases ?_ first i⟩
      change lagrangeMaskValues v c q' t l = q l
      simpa only [l, lagrangeMaskValues, Fin.snoc_last, show v (Fin.last n) = 0 from hl,
        zero_mul, sub_zero] using fixed l hl
    obtain ⟨j, hj⟩ : ∃ j : Fin n, v j.castSucc = 0 := by
      obtain ⟨i, hi⟩ := hit
      cases i using Fin.lastCases with
      | last => exact False.elim (hl hi)
      | cast j => exact ⟨j, hi⟩
    let r := lagrangeMaskValues v c q' t
    let b := v l * (c l)⁻¹ * c j.castSucc
    have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero hl (inv_ne_zero (hc l))) (hc _)
    let u := fun i : Fin n => if i = j then (r l - q l) / b else 0
    refine ⟨t + u, ?_⟩
    rw [← lagrangeMaskValues_add]
    change lagrangeMaskValues v c r u = q
    funext i
    cases i using Fin.lastCases with
    | last =>
      have hs : ∑ i, c i.castSucc * u i = c j.castSucc * ((r l - q l) / b) := by
        simp [u]
      simp only [lagrangeMaskValues, Fin.snoc_last, hs, ← mul_assoc]
      change r l - b * ((r l - q l) / b) = q l
      rw [mul_div_cancel₀ _ hb]; ring
    | cast i =>
      have hr : r i.castSucc = q i.castSucc := first i
      by_cases he : i = j
      · subst i
        simp [lagrangeMaskValues, hj, hr]
      · simp [lagrangeMaskValues, u, he, hr]
  · exact lagrangeMaskValues_exists_of_sum_eq v c q q' (fun i hi => hit ⟨i, hi⟩) (hc _)
      (by simpa only [lagrangeObservation, dite_eq_right hit] using h)

section PolynomialMasks

variable {hp : ℕ}

/-- Evaluate masks sampled as bounded-degree polynomials at the query points. -/
def lagrangePolynomialMaskValues
    (Q : Finset F) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Q → F) (t : Fin n → Polynomial.degreeLT F hp) : Fin (n + 1) → Q → F :=
  fun i z => lagrangeMaskValues (fun j => v j z) c (fun j => q j z)
    (fun j => (t j).val.eval z.val) i

/-- The value-level masking law is exactly evaluation of the actual masked
polynomials sampled by the prover. -/
theorem lagrangePolynomialMaskValues_eq_polynomial_openings
    (Q : Finset F) (vanishing : Fin (n + 1) → Polynomial F) (c : Fin (n + 1) → F)
    (components : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial.degreeLT F hp) :
    lagrangePolynomialMaskValues Q (fun i z => (vanishing i).eval z.val) c
        (fun i z => (components i).eval z.val) t =
      fun i z => (lagrangeMaskPolynomials vanishing c components (fun j => (t j).val) i).eval z.val :=
  funext fun i => funext fun z => (congrFun (eval_lagrangeMaskPolynomials vanishing c
    components (fun j => (t j).val) z.val) i).symm

variable [Fintype F] [MeasurableSpace F]


variable [MeasurableSpace (Polynomial.degreeLT F hp)]
variable [DiscreteMeasurableSpace (Polynomial.degreeLT F hp)]

def lagrangePolynomialMaskMeasure
    (Q : Finset F) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Q → F) : Measure (Fin (n + 1) → Q → F) :=
  Measure.map (lagrangePolynomialMaskValues (hp := hp) Q v c q)
    (canonicalUniformMasks (Polynomial.degreeLT F hp) n)

omit [DiscreteMeasurableSpace (Polynomial.degreeLT F hp)] in
theorem lagrangePolynomialMaskMeasure_isProbabilityMeasure
    (Q : Finset F) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Q → F) :
    IsProbabilityMeasure (lagrangePolynomialMaskMeasure (hp := hp) Q v c q) := by
  let := canonicalUniformMasks_isProbabilityMeasure (n := n) (Polynomial.degreeLT F hp)
  exact inferInstanceAs (IsProbabilityMeasure (Measure.map
    (lagrangePolynomialMaskValues (hp := hp) Q v c q)
    (canonicalUniformMasks (Polynomial.degreeLT F hp) n)))

/-- The quotient-mask budget permits interpolation of the pointwise
translation between two different unmasked component families. -/
theorem lagrangePolynomialMaskLaw_eq_of_sum_eq
    (Q : Finset F) (hQ : Q.card ≤ hp) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q q' : Fin (n + 1) → Q → F)
    (hv : ∀ z i j, v i z = 0 → v j z = 0 → i = j) (hc : ∀ i, c i ≠ 0)
    (h : ∀ z, lagrangeObservation (fun i => v i z) c (fun i => q' i z) =
      lagrangeObservation (fun i => v i z) c (fun i => q i z)) :
    lagrangePolynomialMaskMeasure (hp := hp) Q v c q =
      lagrangePolynomialMaskMeasure (hp := hp) Q v c q' := by
  choose delta hdelta using fun z =>
    lagrangeMaskValues_transitive (fun i => v i z) c
      (fun i => q i z) (fun i => q' i z) (hv z) hc (h z)
  choose correction hcorrection using fun i =>
    canonical_bounded_interpolation Q hQ (fun z => delta z i)
  let translate := Equiv.addRight correction
  have hshift (t : Fin n → Polynomial.degreeLT F hp) :
      lagrangePolynomialMaskValues Q v c q t =
        lagrangePolynomialMaskValues Q v c q' (translate t) := by
    funext i z
    have heval : (fun j => ((translate t) j).val.eval z.val) =
        delta z + (fun j => (t j).val.eval z.val) := by
      funext j
      simp [translate, Polynomial.eval_add, hcorrection, add_comm]
    simp only [lagrangePolynomialMaskValues, heval, ← lagrangeMaskValues_add, hdelta z]
  have he : Measure.map translate
      (canonicalUniformMasks (Polynomial.degreeLT F hp) n) =
        canonicalUniformMasks (Polynomial.degreeLT F hp) n := by
    rw [canonicalUniformMasks, Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Prob.map_count_eq_of_equiv]
  have hf : lagrangePolynomialMaskValues (hp := hp) Q v c q =
      lagrangePolynomialMaskValues Q v c q' ∘ translate := funext hshift
  simp only [lagrangePolynomialMaskMeasure, hf, ← Measure.map_map Measurable.of_discrete
    Measurable.of_discrete, he]

/-- The reference opening law uses the quotient value without an unmasked
component family as input. -/
def lagrangePolynomialMaskKernel
    (Q : Finset F) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (total : Q → F) : Measure (Fin (n + 1) → Q → F) :=
  lagrangePolynomialMaskMeasure (hp := hp) Q v c
    (fun i z => lagrangeReference (fun j => v j z) c (total z) i)

theorem lagrangePolynomialMaskMeasure_eq_kernel
    (Q : Finset F) (hQ : Q.card ≤ hp) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Q → F)
    (hv : ∀ z i j, v i z = 0 → v j z = 0 → i = j) (hc : ∀ i, c i ≠ 0) :
    lagrangePolynomialMaskMeasure (hp := hp) Q v c q =
      lagrangePolynomialMaskKernel (hp := hp) Q v c
        (fun z => lagrangeObservation (fun i => v i z) c (fun i => q i z)) :=
  lagrangePolynomialMaskLaw_eq_of_sum_eq Q hQ v c _ _ hv hc
    (fun _ => lagrangeReference_observation _ _ _ hc)

variable {S V : Type*}
variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Sample the full prover state, followed by independent polynomial masks.
The unmasked components may depend on the entire state. -/
def lagrangePolynomialJointLaw
    (Q : Finset F) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (mu : Measure S) (observe : S → V)
    (components : S → Fin (n + 1) → Q → F) : Measure (V × (Fin (n + 1) → Q → F)) :=
  mu.bind fun s => Measure.map (fun q => (observe s, q))
    (lagrangePolynomialMaskMeasure (hp := hp) Q v c (components s))

/-- Once the quotient identity determines the weighted total, the joint law
depends only on observed witness values. This does not require the individual
unmasked components to be determined by those observations. -/
theorem lagrangePolynomialJointLaw_factor
    (Q : Finset F) (hQ : Q.card ≤ hp) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (hv : ∀ z i j, v i z = 0 → v j z = 0 → i = j) (hc : ∀ i, c i ≠ 0)
    (mu : Measure S) (observe : S → V)
    (components : S → Fin (n + 1) → Q → F) (total : V → Q → F)
    (h_total : ∀ s z, lagrangeObservation (fun i => v i z) c
      (fun i => components s i z) = total (observe s) z) :
    lagrangePolynomialJointLaw (hp := hp) Q v c mu observe components =
      (Measure.map observe mu).bind (fun w => Measure.map (fun q => (w, q))
        (lagrangePolynomialMaskKernel (hp := hp) Q v c (total w))) := calc
    _ = mu.bind (fun s => Measure.map (fun q => (observe s, q))
        (lagrangePolynomialMaskKernel (hp := hp) Q v c (total (observe s)))) := by
      apply Measure.bind_congr_right
      filter_upwards [] with s
      rw [lagrangePolynomialMaskMeasure_eq_kernel Q hQ v c _ hv hc,
        funext (h_total s)]
    _ = _ := by
      unfold Measure.bind
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl

end PolynomialMasks

end ZkStarks
