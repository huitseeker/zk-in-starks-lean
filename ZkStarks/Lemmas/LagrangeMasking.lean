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
        ∑ i : Fin n, c i.castSucc * t i := by
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hv i.castSucc]
  have hlast :
      c (Fin.last n) / v (Fin.last n) *
        (v (Fin.last n) * ((c (Fin.last n))⁻¹ *
          ∑ i : Fin n, c i.castSucc * t i)) =
        ∑ i : Fin n, c i.castSucc * t i := by
    field_simp [hv (Fin.last n), hc]
  simp only [lagrangeValueSum, Fin.sum_univ_castSucc, lagrangeMaskValues,
    Fin.snoc_castSucc, Fin.snoc_last, mul_add, mul_sub, Finset.sum_add_distrib]
  rw [hfirst, hlast]
  ring

/-- Any two component families with the same quotient value differ by one
Lagrange mask. Nonvanishing is needed for the first `n` free coordinates and
for recovering the final component from the quotient identity. -/
theorem lagrangeMaskValues_exists_of_sum_eq
    (v c q q' : Fin (n + 1) → F)
    (hv : ∀ i, v i ≠ 0) (hc : c (Fin.last n) ≠ 0)
    (h : lagrangeValueSum v c q' = lagrangeValueSum v c q) :
    ∃ delta : Fin n → F, lagrangeMaskValues v c q' delta = q := by
  let delta : Fin n → F := fun i =>
    (q i.castSucc - q' i.castSucc) / v i.castSucc
  have hfirst (i : Fin n) :
      lagrangeMaskValues v c q' delta i.castSucc = q i.castSucc := by
    simp only [lagrangeMaskValues, Fin.snoc_castSucc, delta]
    field_simp [hv i.castSucc]
    ring
  have hsum : lagrangeValueSum v c (lagrangeMaskValues v c q' delta) =
      lagrangeValueSum v c q := by
    rw [lagrangeValueSum_mask v c q' delta hv hc, h]
  have hlast : lagrangeMaskValues v c q' delta (Fin.last n) = q (Fin.last n) := by
    apply mul_left_cancel₀ (div_ne_zero hc (hv (Fin.last n)))
    simp only [lagrangeValueSum, Fin.sum_univ_castSucc, hfirst] at hsum
    exact add_left_cancel hsum
  exact ⟨delta, funext (fun i => Fin.lastCases hlast hfirst i)⟩

section PolynomialMasks

variable [Fintype F] [MeasurableSpace F] {hp : ℕ}

attribute [local instance] boundedPolynomialFintype

variable [MeasurableSpace (Polynomial.degreeLT F hp)]
variable [DiscreteMeasurableSpace (Polynomial.degreeLT F hp)]

/-- Evaluate masks sampled as bounded-degree polynomials at the query points. -/
def lagrangePolynomialMaskValues
    (Q : Finset F) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Q → F) (t : Fin n → Polynomial.degreeLT F hp) :
    Fin (n + 1) → Q → F :=
  fun i z => lagrangeMaskValues (fun j => v j z) c (fun j => q j z)
    (fun j => (t j).val.eval z.val) i

def lagrangePolynomialMaskMeasure
    (Q : Finset F) (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q : Fin (n + 1) → Q → F) : Measure (Fin (n + 1) → Q → F) :=
  Measure.map (lagrangePolynomialMaskValues (hp := hp) Q v c q)
    (canonicalUniformMasks (Polynomial.degreeLT F hp) n)

/-- The quotient-mask budget permits interpolation of the pointwise
translation between two different unmasked component families. -/
theorem lagrangePolynomialMaskLaw_eq_of_sum_eq
    (Q : Finset F) (hQ : Q.card ≤ hp)
    (v : Fin (n + 1) → Q → F) (c : Fin (n + 1) → F)
    (q q' : Fin (n + 1) → Q → F)
    (hv : ∀ i z, v i z ≠ 0) (hc : c (Fin.last n) ≠ 0)
    (h : ∀ z, lagrangeValueSum (fun i => v i z) c (fun i => q' i z) =
      lagrangeValueSum (fun i => v i z) c (fun i => q i z)) :
    lagrangePolynomialMaskMeasure (hp := hp) Q v c q =
      lagrangePolynomialMaskMeasure (hp := hp) Q v c q' := by
  classical
  choose delta hdelta using fun z =>
    lagrangeMaskValues_exists_of_sum_eq (fun i => v i z) c
      (fun i => q i z) (fun i => q' i z) (fun i => hv i z) hc (h z)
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
    simp only [lagrangePolynomialMaskValues]
    rw [heval, ← lagrangeMaskValues_add, hdelta z]
  have he : Measure.map translate
      (canonicalUniformMasks (Polynomial.degreeLT F hp) n) =
        canonicalUniformMasks (Polynomial.degreeLT F hp) n := by
    rw [canonicalUniformMasks, Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Prob.map_count_eq_of_equiv]
  have hf : lagrangePolynomialMaskValues (hp := hp) Q v c q =
      lagrangePolynomialMaskValues Q v c q' ∘ translate := funext hshift
  unfold lagrangePolynomialMaskMeasure
  rw [hf, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, he]

end PolynomialMasks

end ZkStarks
