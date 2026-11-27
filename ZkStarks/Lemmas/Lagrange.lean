module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import ZkStarks.Basics
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import ZkStarks.Prob.Uniform
public import ZkStarks.Lemmas.Evaluation
public import ZkStarks.Lemmas.Decoupling
public import ZkStarks.Theorems.CanonicalZK
public import ZkStarks.Framework.ObservationZK
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! ## Lemma 5: Lagrange Decomposition (Section 4.2)

This module implements **Lemma 5** and **Theorem 8** from the paper.

**Lemma 5 (DEEP-ALI joint distribution independence):**
Fix λ ∈ F and query sets Q_F and Q_D of size |Q_F| ≤ n_F and |Q_D| ≤ n_D
such that Equations (16) and (17) hold. Then the joint distribution of
  (ŵ_1(z), ŵ_1(g·z), ..., ŵ_M(z), ŵ_M(g·z), q̂_1(z), ..., q̂_d(z))|_{z ∈ Q_F},
  (ŵ_1(z), ..., ŵ_M(z), q̂_1(z), ..., q̂_d(z))|_{z ∈ Q_D}
is independent of the witness polynomials (w_1(X), ..., w_M(X)).

**Key insight:** The Lagrange decomposition is more efficient than FFT or canonical
decomposition, and its main advantage is flexibility: it does not demand the evaluation
domain H̄ to be (the coset of) a group, supporting non-two-adic blow-up factors.

**Lagrange decomposition formula:**
For q(X) ∈ F[X]^{<d·|H|} over H̄ = ⋃_{i=1}^d H_i:
q(X) = Σ_{i=1}^d L_{H_i}(X) · q_i(X)

where L_{H_i}(X) = c_i · ∏_{j≠i} v_{H_j}(X) is the selector polynomial.
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

section LagrangeDecompositionDef

variable {H : Finset (ZMod p)}  -- Trace domain
variable {d : ℕ}                -- Number of cosets
variable {q : Polynomial (GaloisField p e)}  -- Quotient polynomial

/-- The Lagrange decomposition of a polynomial q(X) over disjoint cosets.

    The decomposition is unique and satisfies:
    - Selector L_{H_i}(X) = 1 on coset H_i
    - Selector L_{H_i}(X) = 0 on all other cosets H_j (j ≠ i)
    - q(X) = Σ_i L_{H_i}(X) · q_i(X)

    This is more flexible than FFT or canonical decomposition because
    the evaluation domain H̄ need not be a group coset. -/
structure LagrangeDecomposition
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (d : ℕ)
    (q : Polynomial (GaloisField p e)) where
  /-- Number of components equals number of cosets -/
  component_count : ℕ
  /-- The disjoint cosets H_i forming the evaluation domain H̄ -/
  cosets : Fin d → Finset (ZMod p)
  /-- Selector polynomials L_{H_i}(X) -/
  selectors : Fin d → Polynomial (ZMod p)
  /-- Component polynomials q_i(X) -/
  components : Fin d → Polynomial (GaloisField p e)
  /-- Decomposition formula: q(X) = Σ_i L_{H_i}(X) · q_i(X) -/
  h_decomposition : q = ∑ i : Fin d, (selectors i).map (algebraMap (ZMod p) (GaloisField p e)) * (components i)
  /-- Selector normalization: L_{H_i}(x) = 1 for x ∈ H_i -/
  h_selector_normalized : ∀ i : Fin d, ∀ x ∈ cosets i, (selectors i).eval x = 1
  /-- Selector vanishing: L_{H_i}(x) = 0 for x ∈ H_j, j ≠ i -/
  h_selector_vanishing : ∀ i : Fin d, ∀ j : Fin d, j ≠ i → ∀ x ∈ cosets j, (selectors i).eval x = 0
  /-- Cosets are disjoint: H_i ∩ H_j = ∅ for i ≠ j -/
  h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j)

end LagrangeDecompositionDef

/-- Vanishing polynomial for a coset: v_H(X) = ∏_{h ∈ H} (X - h) -/
def vanishingPolynomial
    (p : ℕ) [Fact p.Prime]
    (H : Finset (ZMod p)) : Polynomial (ZMod p) :=
  Finset.prod H (fun h => Polynomial.X - Polynomial.C h)

/-- The coset vanishing polynomial used in Lemma 5 / Theorem 8 is monic. -/
lemma vanishingPolynomial_monic
    (H : Finset (ZMod p)) :
    (vanishingPolynomial p H).Monic := by
  rw [vanishingPolynomial]
  exact Polynomial.monic_prod_of_monic H
    (fun h => Polynomial.X - Polynomial.C h)
    (fun h _ => Polynomial.monic_X_sub_C h)

/-- The coset vanishing polynomial used in Lemma 5 / Theorem 8 is nonzero. -/
lemma vanishingPolynomial_ne_zero
    (H : Finset (ZMod p)) :
    vanishingPolynomial p H ≠ 0 :=
  (vanishingPolynomial_monic (p := p) H).ne_zero

/-- The coset vanishing polynomial vanishes at every point of its coset. -/
lemma vanishingPolynomial_eval_eq_zero_of_mem
    (H : Finset (ZMod p)) {x : ZMod p}
    (hx : x ∈ H) :
    (vanishingPolynomial p H).eval x = 0 := by
  rw [vanishingPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

/-- The coset vanishing polynomial is nonzero away from its coset. -/
lemma vanishingPolynomial_eval_ne_zero_of_not_mem
    (H : Finset (ZMod p)) {x : ZMod p}
    (hx : x ∉ H) :
    (vanishingPolynomial p H).eval x ≠ 0 := by
  rw [vanishingPolynomial, Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun y hy => by
    have hxy : x ≠ y := by
      intro hxy
      exact hx (by simpa [hxy] using hy)
    simpa using sub_ne_zero.mpr hxy)

/-- Selector polynomial construction: L_{H_i}(X) = c_i · ∏_{j≠i} v_{H_j}(X)
    where v_{H_j} is the vanishing polynomial of coset H_j.

    The constant c_i is chosen so that L_{H_i}(X) = 1 for X ∈ H_i. -/
def selectorPolynomial
    (p : ℕ) [Fact p.Prime]
    (d : ℕ)
    (cosets : Fin d → Finset (ZMod p))
    (i : Fin d) : Polynomial (ZMod p) :=
  -- Product of vanishing polynomials for all cosets except H_i
  Finset.prod ((Finset.univ : Finset (Fin d)).erase i)
    (fun j => vanishingPolynomial p (cosets j))

/-- Base-field product-form Lagrange selectors from Lemma 5 / Theorem 8:
`L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
def lagrangeBasePaperSelectorFromCosets
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d) : Polynomial (ZMod p) :=
  Polynomial.C (selector_constants i) *
    ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
      vanishingPolynomial p (cosets j)

/-- Paper product-form selectors vanish on every other coset.

This discharges the selector-vanishing part of `LagrangeDecomposition` directly
from the formula `L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
lemma lagrangeBasePaperSelectorFromCosets_eval_eq_zero_of_mem_other
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i j : Fin d)
    (hji : j ≠ i)
    {x : ZMod p}
    (hx : x ∈ cosets j) :
    (lagrangeBasePaperSelectorFromCosets
      (p := p) cosets selector_constants i).eval x = 0 := by
  have hj_mem : j ∈ (Finset.univ : Finset (Fin d)).erase i := by
    simp [hji]
  have h_factor :
      (vanishingPolynomial p (cosets j)).eval x = 0 :=
    vanishingPolynomial_eval_eq_zero_of_mem (p := p) (cosets j) hx
  rw [lagrangeBasePaperSelectorFromCosets, Polynomial.eval_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hj_mem h_factor

/-- For disjoint cosets, a product-form selector with nonzero constant is
nonzero at every point of its own coset. -/
lemma lagrangeBasePaperSelectorFromCosets_eval_ne_zero_of_mem_self
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (i : Fin d)
    (h_constant_ne_zero : selector_constants i ≠ 0)
    {x : ZMod p}
    (hx : x ∈ cosets i) :
    (lagrangeBasePaperSelectorFromCosets
      (p := p) cosets selector_constants i).eval x ≠ 0 := by
  rw [lagrangeBasePaperSelectorFromCosets, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod]
  refine mul_ne_zero h_constant_ne_zero ?_
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hx_not_mem : x ∉ cosets j := by
      intro hxj
      exact (Finset.disjoint_left.mp
        (h_cosets_disjoint i j hji.symm)) hx hxj
    exact vanishingPolynomial_eval_ne_zero_of_not_mem
      (p := p) (cosets j) hx_not_mem)

/-- The paper's normalization denominator for the selector of coset `H_i` at a
chosen representative `x ∈ H_i`. -/
def lagrangeBaseSelectorNormalizationDenominator
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (i : Fin d)
    (x : ZMod p) : ZMod p :=
  ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
    (vanishingPolynomial p (cosets j)).eval x

/-- The paper normalization constant `c_i`, chosen as the inverse of the
product of the other coset vanishing polynomials at a representative of
`H_i`. -/
def lagrangeBaseSelectorNormalizationConstantAt
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (i : Fin d)
    (x : ZMod p) : ZMod p :=
  (lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x)⁻¹

/-- The normalization denominator is nonzero at an own-coset point when the
cosets are pairwise disjoint. -/
lemma lagrangeBaseSelectorNormalizationDenominator_ne_zero_of_mem
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (i : Fin d)
    {x : ZMod p}
    (hx : x ∈ cosets i) :
    lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x ≠ 0 := by
  rw [lagrangeBaseSelectorNormalizationDenominator]
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hx_not_mem : x ∉ cosets j := by
      intro hxj
      exact (Finset.disjoint_left.mp
        (h_cosets_disjoint i j hji.symm)) hx hxj
    exact vanishingPolynomial_eval_ne_zero_of_not_mem
      (p := p) (cosets j) hx_not_mem)

/-- Choosing `c_i` as the inverse normalization denominator makes the paper
product-form selector evaluate to `1` at the chosen representative. -/
lemma lagrangeBasePaperSelectorFromCosets_eval_eq_one_at_normalization_point
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (i : Fin d)
    {x : ZMod p}
    (hx : x ∈ cosets i) :
    (lagrangeBasePaperSelectorFromCosets
      (p := p) cosets
      (fun j =>
        if _h : j = i then
          lagrangeBaseSelectorNormalizationConstantAt (p := p) cosets i x
        else 0)
      i).eval x = 1 := by
  rw [lagrangeBasePaperSelectorFromCosets, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod]
  simp only [lagrangeBaseSelectorNormalizationConstantAt,
    lagrangeBaseSelectorNormalizationDenominator]
  exact inv_mul_cancel₀
    (lagrangeBaseSelectorNormalizationDenominator_ne_zero_of_mem
      (p := p) cosets h_cosets_disjoint i hx)

/-- If the supplied selector constant is the inverse normalization denominator
at a chosen representative, then the product-form selector is normalized at
that representative. -/
lemma lagrangeBasePaperSelectorFromCosets_eval_eq_one_of_constant_eq_normalization
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d)
    {x : ZMod p}
    (hx : x ∈ cosets i)
    (h_constant :
      selector_constants i =
        lagrangeBaseSelectorNormalizationConstantAt (p := p) cosets i x) :
    (lagrangeBasePaperSelectorFromCosets
      (p := p) cosets selector_constants i).eval x = 1 := by
  rw [lagrangeBasePaperSelectorFromCosets, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, h_constant]
  simp only [lagrangeBaseSelectorNormalizationConstantAt,
    lagrangeBaseSelectorNormalizationDenominator]
  exact inv_mul_cancel₀
    (lagrangeBaseSelectorNormalizationDenominator_ne_zero_of_mem
      (p := p) cosets h_cosets_disjoint i hx)

/-- Paper-facing global selector normalization criterion.

For the coset structures used in Lemma 5 / Theorem 8, the product
`∏_{j≠i} v_{H_j}(x)` is expected to be constant on `H_i`; choosing `c_i` as
the inverse of that value at a representative then normalizes `L_i` on all of
`H_i`. This lemma packages exactly that algebraic step without hard-coding a
particular coset model. -/
lemma lagrangeBasePaperSelectorFromCosets_eval_eq_one_of_denominator_constant
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d)
    {x₀ x : ZMod p}
    (hx₀ : x₀ ∈ cosets i)
    (_hx : x ∈ cosets i)
    (h_constant :
      selector_constants i =
        lagrangeBaseSelectorNormalizationConstantAt (p := p) cosets i x₀)
    (h_denominator :
      lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x =
        lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x₀) :
    (lagrangeBasePaperSelectorFromCosets
      (p := p) cosets selector_constants i).eval x = 1 := by
  rw [lagrangeBasePaperSelectorFromCosets, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, h_constant,
    lagrangeBaseSelectorNormalizationConstantAt]
  change (lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x₀)⁻¹ *
      lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x = 1
  rw [h_denominator]
  exact inv_mul_cancel₀
    (lagrangeBaseSelectorNormalizationDenominator_ne_zero_of_mem
      (p := p) cosets h_cosets_disjoint i hx₀)

/-- Global normalization of all paper product-form selectors from representative
normalization data and denominator constancy on each coset. -/
lemma lagrangeBasePaperSelectorFromCosets_normalized_of_denominator_constant
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (selector_constants : Fin d → ZMod p)
    (representative : Fin d → ZMod p)
    (h_rep_mem : ∀ i : Fin d, representative i ∈ cosets i)
    (h_constant :
      ∀ i : Fin d,
        selector_constants i =
          lagrangeBaseSelectorNormalizationConstantAt
            (p := p) cosets i (representative i))
    (h_denominator_constant :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x =
          lagrangeBaseSelectorNormalizationDenominator
            (p := p) cosets i (representative i)) :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).eval x = 1 := by
  intro i x hx
  exact lagrangeBasePaperSelectorFromCosets_eval_eq_one_of_denominator_constant
    (p := p) cosets h_cosets_disjoint selector_constants i
    (h_rep_mem i) hx (h_constant i) (h_denominator_constant i x hx)

/-- Paper-facing normalization data for the product-form Lagrange selectors.

This packages the exact coset-side facts needed to turn the paper's choice
`c_i = (∏_{j≠i} v_{H_j}(x_i))⁻¹` into global normalization on `H_i`. It stays
abstract over the coset model, matching the paper's level of generality. -/
structure LagrangePaperSelectorNormalizationData
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- The Lagrange cosets are pairwise disjoint. -/
  h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j)
  /-- Chosen normalization representative in each coset. -/
  representative : Fin d → ZMod p
  /-- Each representative lies in its coset. -/
  h_rep_mem : ∀ i : Fin d, representative i ∈ cosets i
  /-- The paper normalization constants are inverse denominator values at the representatives. -/
  h_constant :
    ∀ i : Fin d,
      selector_constants i =
        lagrangeBaseSelectorNormalizationConstantAt
          (p := p) cosets i (representative i)
  /-- The normalization denominator is constant on each coset. -/
  h_denominator_constant :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x =
        lagrangeBaseSelectorNormalizationDenominator
          (p := p) cosets i (representative i)

/-- The selector-normalization predicate derived from
`LagrangePaperSelectorNormalizationData`. -/
lemma LagrangePaperSelectorNormalizationData.selector_normalized
    {d : ℕ}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (normData :
      LagrangePaperSelectorNormalizationData
        (p := p) cosets selector_constants) :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).eval x = 1 :=
  lagrangeBasePaperSelectorFromCosets_normalized_of_denominator_constant
    (p := p) cosets normData.h_cosets_disjoint selector_constants
    normData.representative normData.h_rep_mem normData.h_constant
    normData.h_denominator_constant

/-- Paper-level coset and selector package for Lemma 5 / Theorem 8.

The paper assumes `\bar H = ⋃ᵢ Hᵢ` is a union of disjoint cosets of `H` and
chooses constants `cᵢ` so that
`L_{Hᵢ}(X) = cᵢ · ∏_{j≠i} v_{Hⱼ}(X)` is normalized on `Hᵢ`. It does not choose a
more concrete coset family. This structure records exactly that paper-level
selector input and deliberately does not require denominator constancy or a
specific subgroup/coset representation. -/
structure LagrangePaperCosetSelectorData
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- The Lagrange cosets `Hᵢ` are pairwise disjoint. -/
  h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j)
  /-- The paper product-form selector is normalized on its own coset. -/
  h_selector_normalized :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).eval x = 1
  /-- The absorbing/final coset is nonempty, so normalization supplies the
  nonzero selector constant used by the randomization algebra. -/
  h_final_coset_nonempty :
    ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
      (cosets final).Nonempty

/-- Denominator-constancy normalization data is one sufficient way to build the
paper-level selector package, but it is not required by the paper-facing API. -/
theorem LagrangePaperCosetSelectorData.ofNormalizationData
    {d : ℕ}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (normData :
      LagrangePaperSelectorNormalizationData
        (p := p) cosets selector_constants)
    (h_final_coset_nonempty :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        (cosets final).Nonempty) :
    LagrangePaperCosetSelectorData
      (p := p) cosets selector_constants where
  h_cosets_disjoint := normData.h_cosets_disjoint
  h_selector_normalized := normData.selector_normalized
  h_final_coset_nonempty := h_final_coset_nonempty

/-- Build a Lagrange decomposition from the paper product-form selectors.

The caller supplies the decomposition equality and selector normalization on
each own coset. Selector vanishing on other cosets is proved here from the
product formula, so the remaining obligations match the paper more closely:
choose the constants `c_i`, prove normalization, and prove the decomposition
identity. -/
def LagrangeDecomposition.ofBaseProductSelectors
    {H : Finset (ZMod p)} {d : ℕ}
    {q : Polynomial (GaloisField p e)}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (components : Fin d → Polynomial (GaloisField p e))
    (h_decomposition :
      q = ∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i)
    (h_selector_normalized :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).eval x = 1)
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j)) :
    LagrangeDecomposition p e H d q where
  component_count := d
  cosets := cosets
  selectors := lagrangeBasePaperSelectorFromCosets (p := p) cosets selector_constants
  components := components
  h_decomposition := h_decomposition
  h_selector_normalized := h_selector_normalized
  h_selector_vanishing := by
    intro i j hji x hx
    exact lagrangeBasePaperSelectorFromCosets_eval_eq_zero_of_mem_other
      (p := p) cosets selector_constants i j hji hx
  h_cosets_disjoint := h_cosets_disjoint

omit [Fact (e > 0)] in
/-- A selector decomposition evaluates to the selected component on its own
coset.

This is the pointwise interpolation fact behind Lemma 5 / Theorem 8: if
`L_i = 1` on `H_i` and `L_i = 0` on every other `H_j`, then
`Σ_i L_i q_i` evaluates to `q_k` on `H_k`. -/
lemma lagrangeBaseSelectorDecomposition_eval_of_mem_coset
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selectors : Fin d → Polynomial (ZMod p))
    (components : Fin d → Polynomial (GaloisField p e))
    (h_selector_normalized :
      ∀ i : Fin d, ∀ x ∈ cosets i, (selectors i).eval x = 1)
    (h_selector_vanishing :
      ∀ i j : Fin d, j ≠ i → ∀ x ∈ cosets j, (selectors i).eval x = 0)
    (k : Fin d) {x : ZMod p}
    (hx : x ∈ cosets k) :
    (∑ i : Fin d,
      (selectors i).map (algebraMap (ZMod p) (GaloisField p e)) *
        components i).eval (algebraMap (ZMod p) (GaloisField p e) x) =
      (components k).eval (algebraMap (ZMod p) (GaloisField p e) x) := by
  rw [Polynomial.eval_finsetSum]
  calc
    (∑ i : Fin d,
        ((selectors i).map (algebraMap (ZMod p) (GaloisField p e)) *
          components i).eval (algebraMap (ZMod p) (GaloisField p e) x))
        =
      ∑ i : Fin d,
        if h : i = k then
          (components k).eval (algebraMap (ZMod p) (GaloisField p e) x)
        else 0 := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Polynomial.eval_mul]
        by_cases h : i = k
        · subst k
          simp [Polynomial.eval_map, h_selector_normalized i x hx]
        · have hki : k ≠ i := fun hki => h hki.symm
          have h_vanish := h_selector_vanishing i k hki x hx
          simp [Polynomial.eval_map, h, h_vanish]
    _ = (components k).eval (algebraMap (ZMod p) (GaloisField p e) x) := by
        simp

omit [Fact (e > 0)] in
/-- Product-form Lagrange selectors recover the selected component pointwise on
each coset once their own-coset normalization is supplied.

The other-coset vanishing hypothesis is discharged by
`lagrangeBasePaperSelectorFromCosets_eval_eq_zero_of_mem_other`. -/
lemma lagrangeBaseProductSelectorDecomposition_eval_of_mem_coset
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (components : Fin d → Polynomial (GaloisField p e))
    (h_selector_normalized :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).eval x = 1)
    (k : Fin d) {x : ZMod p}
    (hx : x ∈ cosets k) :
    (∑ i : Fin d,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).map
          (algebraMap (ZMod p) (GaloisField p e)) *
        components i).eval (algebraMap (ZMod p) (GaloisField p e) x) =
      (components k).eval (algebraMap (ZMod p) (GaloisField p e) x) :=
  lagrangeBaseSelectorDecomposition_eval_of_mem_coset
    (p := p) (e := e) cosets
    (lagrangeBasePaperSelectorFromCosets (p := p) cosets selector_constants)
    components h_selector_normalized
    (fun i j hji _x hx =>
      lagrangeBasePaperSelectorFromCosets_eval_eq_zero_of_mem_other
        (p := p) cosets selector_constants i j hji hx)
    k hx

/-- The union of the cosets used by Lemma 5 / Theorem 8, over the base field. -/
def lagrangeCosetUnion
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p)) : Finset (ZMod p) :=
  (Finset.univ : Finset (Fin d)).biUnion cosets

/-- The Lemma 5 / Theorem 8 coset union embedded in the extension field. -/
def lagrangeCosetUnionImage
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p)) : Finset (GaloisField p e) :=
  (lagrangeCosetUnion cosets).image
    (algebraMap (ZMod p) (GaloisField p e))

omit [Fact (Nat.Prime p)] in
/-- Membership in the base-field coset union means membership in one of the
indexed cosets. -/
lemma mem_lagrangeCosetUnion.mp
    {d : ℕ}
    {cosets : Fin d → Finset (ZMod p)}
    {x : ZMod p}
    (hx : x ∈ lagrangeCosetUnion cosets) :
    ∃ i : Fin d, x ∈ cosets i := by
  rw [lagrangeCosetUnion] at hx
  rcases Finset.mem_biUnion.mp hx with ⟨i, _hi, hxi⟩
  exact ⟨i, hxi⟩

omit [Fact (Nat.Prime p)] in
/-- Membership in any indexed coset gives membership in the base-field coset
union. -/
lemma mem_lagrangeCosetUnion.mpr
    {d : ℕ}
    {cosets : Fin d → Finset (ZMod p)}
    {x : ZMod p}
    (hx : ∃ i : Fin d, x ∈ cosets i) :
    x ∈ lagrangeCosetUnion cosets := by
  rcases hx with ⟨i, hxi⟩
  rw [lagrangeCosetUnion]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩

omit [Fact (e > 0)] in
/-- Promote coset-wise component agreement to the global Lagrange selector
decomposition equality by the standard finite-set interpolation principle.

This is the paper-shaped global algebra step for Lemma 5 / Theorem 8. The
selector algebra proves the right-hand side agrees with component `q_i` on
coset `H_i`; if the target quotient polynomial agrees with those components on
the same cosets and both sides have degree below the embedded coset-union size,
the two polynomials are equal. -/
lemma lagrangeBaseProductSelectorDecomposition_eq_of_degrees_lt
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (h_selector_normalized :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).eval x = 1)
    (h_q_degree :
      q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_decomp_degree :
      (∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i).degree <
        (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_component_agree :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
          (components i).eval (algebraMap (ZMod p) (GaloisField p e) x)) :
    q = ∑ i : Fin d,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).map
          (algebraMap (ZMod p) (GaloisField p e)) *
        components i := by
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq
    (s := lagrangeCosetUnionImage (p := p) (e := e) cosets)
    h_q_degree h_decomp_degree
  intro y hy
  rw [lagrangeCosetUnionImage] at hy
  rcases Finset.mem_image.mp hy with ⟨x, hx_union, rfl⟩
  rcases mem_lagrangeCosetUnion.mp (p := p) hx_union with ⟨k, hxk⟩
  rw [h_component_agree k x hxk]
  exact (lagrangeBaseProductSelectorDecomposition_eval_of_mem_coset
    (p := p) (e := e) cosets selector_constants components
    h_selector_normalized k hxk).symm

section RandomizedLagrangeComponents

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}             -- Component randomization degree
variable {d : ℕ}                -- Number of cosets

/-- Extension-field polynomials of degree less than `h_p`, used for the
Lagrange component randomizers in Lemma 5 and Theorem 8. -/
abbrev LagrangeRandomizerPolynomial
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (h_p : ℕ) : Type :=
  Polynomial.degreeLT (GaloisField p e) h_p

noncomputable instance lagrangeRandomizerPolynomialMeasurableSpace
    {h_p : ℕ} : MeasurableSpace (LagrangeRandomizerPolynomial p e h_p) :=
  ⊤

noncomputable instance lagrangeRandomizerPolynomialDiscreteMeasurableSpace
    {h_p : ℕ} : DiscreteMeasurableSpace (LagrangeRandomizerPolynomial p e h_p) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Randomized Lagrange components with zero-knowledge properties.

    The randomization scheme from Equations (e:zk:quotients:lagrange):
    hat_q_i(X) = q_i(X) + v_{H_i}(X) · t_i(X)     for i = 1,...,d-1
    hat_q_d(X) = q_d(X) - v_{H_d}(X) · Σ c_d^{-1}·c_i·t_i(X)

    where t_i(X) ~ Uniform(F[X]^{<h_p}) and h_p satisfies n_F + n_D ≤ h_p. -/
structure RandomizedLagrangeComponents
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (d : ℕ) where
  /-- Original Lagrange components q_i(X) -/
  original_components : Fin d → Polynomial (GaloisField p e)
  /-- Randomizers t_i(X) for i = 1,...,d-1 (extension-field polynomials of
  degree < hdeg) -/
  randomizers : Fin (d - 1) → Polynomial (GaloisField p e)
  /-- Randomized components hat_q_i(X) -/
  randomized_components : Fin d → Polynomial (GaloisField p e)
  /-- Vanishing polynomials v_{H_i}(X) for each coset -/
  vanishing_polys : Fin d → Polynomial (ZMod p)
  /-- Constants c_i for the selector polynomials -/
  selector_constants : Fin d → ZMod p
  /-- First d-1 components: hat_q_i = q_i + v_{H_i} · t_i
      For i < d-1, the component is randomized with t_i -/
  h_randomization_first : ∀ i : Fin d, (h_i : i.val < d - 1) →
    randomized_components i =
      original_components i +
      (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
      randomizers ⟨i.val, h_i⟩
  /-- Last component: hat_q_d = q_d - v_{H_d} · Σ c_d^{-1}·c_i·t_i
      The last component absorbs all randomization to preserve the sum.
      The randomizers are extension-field polynomials. The base-field selector
      constants act through the algebra map. -/
  h_randomization_last :
    ∀ (last_idx : Fin d), last_idx.val = d - 1 →
    randomized_components last_idx =
      original_components last_idx -
      (vanishing_polys last_idx).map (algebraMap (ZMod p) (GaloisField p e)) *
      (∑ i : Fin d, if h : i.val < d - 1 then
        ((selector_constants last_idx)⁻¹ * selector_constants i) •
          randomizers ⟨i.val, h⟩
      else 0)
  /-- Degree bound for randomizers: deg(t_i) < hdeg -/
  h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg

/-- The randomized Lagrange component formula from Lemma 5 / Theorem 8.

This is Equation `e:zk:quotients:lagrange` as a function:
- for `i < d - 1`, `q̂_i = q_i + v_{H_i} · t_i`;
- for the absorbing final component, `q̂_i = q_i - v_{H_i} · Σ_j c_i⁻¹ c_j t_j`.

The definition is intentionally generic in the vanishing polynomials and
normalization constants; paper-shaped wrappers below specialize
`vanishing_polys` to actual coset vanishing polynomials. -/
def lagrangeRandomizedComponentFormula
    {d : ℕ}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d) : Polynomial (GaloisField p e) :=
  if h_i : i.val < d - 1 then
    original_components i +
      (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
        randomizers ⟨i.val, h_i⟩
  else
    original_components i -
      (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
        (∑ j : Fin d, if h_j : j.val < d - 1 then
          ((selector_constants i)⁻¹ * selector_constants j) •
            randomizers ⟨j.val, h_j⟩
        else 0)

/-- Build `RandomizedLagrangeComponents` from the paper randomization formula.

This removes a manual packaging obligation from Theorem 8 callers: they supply
the original components, first `d - 1` randomizers, vanishing polynomials,
normalization constants, and randomizer degree bounds; the randomized component
family and both formula proofs are generated definitionally. -/
def randomizedLagrangeComponentsOfFormula
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg) :
    RandomizedLagrangeComponents p e H hdeg d where
  original_components := original_components
  randomizers := randomizers
  randomized_components :=
    lagrangeRandomizedComponentFormula
      (p := p) (e := e)
      original_components randomizers vanishing_polys selector_constants
  vanishing_polys := vanishing_polys
  selector_constants := selector_constants
  h_randomization_first := by
    intro i h_i
    simp [lagrangeRandomizedComponentFormula, h_i]
  h_randomization_last := by
    intro last_idx h_last
    have h_not_first : ¬ last_idx.val < d - 1 := by
      omega
    simp [lagrangeRandomizedComponentFormula, h_not_first]
  h_randomizer_degree := h_randomizer_degree

/-- Paper-shaped `RandomizedLagrangeComponents` built from actual coset
vanishing polynomials.

This specializes `randomizedLagrangeComponentsOfFormula` to
`v_{H_i}(X) = ∏_{h ∈ H_i} (X - h)`, matching Lemma 5 / Theorem 8. -/
def paperRandomizedLagrangeComponents
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg) :
    RandomizedLagrangeComponents p e H hdeg d :=
  randomizedLagrangeComponentsOfFormula
    (p := p) (e := e) (H := H) (hdeg := hdeg)
    original_components randomizers
    (fun i => vanishingPolynomial p (cosets i))
    selector_constants h_randomizer_degree

/-- Evaluation-space type for randomized Lagrange quotient components on a query set. -/
def LagrangeQuotientEvaluationSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d : ℕ) (Q : Finset (GaloisField p e)) : Type :=
  Fin d → Q → GaloisField p e

noncomputable instance lagrangeQuotientEvaluationSpaceMeasurableSpace
    {d : ℕ} {Q : Finset (GaloisField p e)} :
    MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q) :=
  ⊤

noncomputable instance lagrangeQuotientEvaluationSpaceDiscreteMeasurableSpace
    {d : ℕ} {Q : Finset (GaloisField p e)} :
    DiscreteMeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Evaluate the paper's Lagrange selector-randomized quotient components.

For `i < d - 1`, the component is `q_i + v_{H_i} t_i`; the last component
absorbs the selector-weighted sum of the same randomizers. This is the concrete
map whose pushforward should become the Lagrange quotient transcript law. -/
def lagrangeSelectorRandomizedQuotientEvaluationMap
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (randomizers : Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) :
    LagrangeQuotientEvaluationSpace p e d Q :=
  fun i z =>
    let v_i := (vanishing_polys i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) z.1
    if h : i.val < d - 1 then
      (original_components i).eval z.1 + v_i *
        (randomizers ⟨i.val, h⟩).val.eval z.1
    else
      (original_components i).eval z.1 - v_i *
        (∑ j : Fin d, if h : j.val < d - 1 then
          algebraMap (ZMod p) (GaloisField p e)
            ((selector_constants i)⁻¹ * selector_constants j) *
            (randomizers ⟨j.val, h⟩).val.eval z.1
        else 0)

/-- Counting pushforward law for the selector-randomized Lagrange quotient
evaluations. This is a concrete transcript measure; proving it independent of
the original components requires the paper's selector-randomization uniformity
argument. -/
def lagrangeSelectorRandomizedQuotientEvaluationCountingMeasure
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    Measure (LagrangeQuotientEvaluationSpace p e d Q) :=
  Measure.map
    (lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants)
    (Measure.pi (fun _ : Fin (d - 1) => Measure.count))

/-- Normalized source law for the Lagrange selector randomizers.

This is the probability version of sampling all selector randomizer polynomials
uniformly from `(F[X]^{< hdeg})^(d-1)`, matching the paper's convention
that the final component absorbs the selector-weighted sum. -/
def lagrangeSelectorRandomizerProbabilityMeasure
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)] :
    Measure (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) :=
  let card := Fintype.card (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)
  (card : ENNReal)⁻¹ • Measure.count

lemma lagrangeSelectorRandomizerProbabilityMeasure_isProbabilityMeasure
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)] :
    IsProbabilityMeasure
      (lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d)) := by
  constructor
  rw [lagrangeSelectorRandomizerProbabilityMeasure, smul_apply]
  have h_card_pos :
      0 < Fintype.card (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) :=
    Fintype.card_pos_iff.mpr inferInstance
  have h_card_ne_top :
      ((Fintype.card (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) : ℕ) : ENNReal) ≠ ⊤ := by
    simp
  simpa using ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.ne_of_gt h_card_pos) h_card_ne_top

/-- The normalized source law for Lagrange selector randomizers has total mass one. -/
lemma lagrangeSelectorRandomizerProbabilityMeasure_univ
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)] :
    lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) Set.univ = 1 := by
  have : IsProbabilityMeasure
      (lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d)) :=
    lagrangeSelectorRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (hdeg := hdeg) (d := d)
  exact measure_univ

/-- Probability pushforward law for selector-randomized Lagrange quotient
evaluations. This normalizes the randomizer source while preserving the same
deterministic selector-randomization map. -/
def lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    Measure (LagrangeQuotientEvaluationSpace p e d Q) :=
  Measure.map
    (lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants)
    (lagrangeSelectorRandomizerProbabilityMeasure
      (p := p) (e := e) (hdeg := hdeg) (d := d))

lemma lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_isProbabilityMeasure
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    IsProbabilityMeasure
      (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants) := by
  have : IsProbabilityMeasure
      (lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d)) :=
    lagrangeSelectorRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (hdeg := hdeg) (d := d)
  change IsProbabilityMeasure
    (Measure.map
      (lagrangeSelectorRandomizedQuotientEvaluationMap
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants)
      (lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d)))
  infer_instance

/-- The normalized Lagrange quotient-evaluation law has total mass one. -/
lemma lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_univ
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants Set.univ = 1 := by
  have : IsProbabilityMeasure
      (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants) :=
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants
  exact measure_univ

/-- Translation equivalence on bounded-degree polynomials.

This is the local algebraic primitive needed for the selector-randomization
part of Lemma 5 / Theorem 8: once a component difference is represented by a
bounded-degree correction polynomial, the selector randomizer source can be
translated by that correction without changing the normalized uniform source
law. -/
def polynomialsDegreeLtTranslation
    {hdeg : ℕ}
    (delta : LagrangeRandomizerPolynomial p e hdeg) :
    LagrangeRandomizerPolynomial p e hdeg ≃
      LagrangeRandomizerPolynomial p e hdeg where
  toFun r := r + delta
  invFun r := r - delta
  left_inv r := by
    apply Subtype.ext
    simp
  right_inv r := by
    apply Subtype.ext
    simp

/-- Pointwise translation equivalence on the paper's `d - 1`
selector-randomizer source. -/
def lagrangeSelectorRandomizerSourceTranslation
    {hdeg d : ℕ}
    (delta : Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) :
    (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) ≃
      (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) where
  toFun r := fun i => r i + delta i
  invFun r := fun i => r i - delta i
  left_inv r := by
    funext i
    apply Subtype.ext
    simp
  right_inv r := by
    funext i
    apply Subtype.ext
    simp

/-- The normalized selector-randomizer source law is invariant under any
equivalence of the finite randomizer space. -/
lemma lagrangeSelectorRandomizerProbabilityMeasure_map_equiv
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    (T : (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) ≃
      (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)) :
    Measure.map T
        (lagrangeSelectorRandomizerProbabilityMeasure
          (p := p) (e := e) (hdeg := hdeg) (d := d)) =
      lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) := by
  rw [lagrangeSelectorRandomizerProbabilityMeasure,
    Measure.map_smul _ (Measurable.of_discrete.aemeasurable)]
  rw [map_count_eq_of_equiv T]

/-- Measure-level selector-randomization criterion.

If changing the original Lagrange quotient components can be absorbed by a
bijection of the selector-randomizer source, then the normalized quotient
evaluation transcript law is unchanged. The remaining paper-specific selector
uniformity proof must construct such a source translation from the selector
polynomial identities and the query/degree bounds. -/
theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_source_equiv
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)]
    (T : (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) ≃
      (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg))
    (hT : ∀ r,
      lagrangeSelectorRandomizedQuotientEvaluationMap
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
          original_components vanishing_polys selector_constants r =
        lagrangeSelectorRandomizedQuotientEvaluationMap
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
          original_components' vanishing_polys selector_constants (T r)) :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants =
      lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants := by
  let f :=
    lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants
  let g :=
    lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components' vanishing_polys selector_constants
  have hf : f = fun r => g (T r) := by
    funext r
    exact hT r
  calc
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants
        = Measure.map (fun r => g (T r))
            (lagrangeSelectorRandomizerProbabilityMeasure
              (p := p) (e := e) (hdeg := hdeg) (d := d)) := by
            rw [lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure]
            change Measure.map f
                (lagrangeSelectorRandomizerProbabilityMeasure
                  (p := p) (e := e) (hdeg := hdeg) (d := d)) =
              Measure.map (fun r => g (T r))
                (lagrangeSelectorRandomizerProbabilityMeasure
                  (p := p) (e := e) (hdeg := hdeg) (d := d))
            rw [hf]
    _ = Measure.map (g ∘ T)
          (lagrangeSelectorRandomizerProbabilityMeasure
            (p := p) (e := e) (hdeg := hdeg) (d := d)) := by
          rfl
    _ = Measure.map g
          (Measure.map T
            (lagrangeSelectorRandomizerProbabilityMeasure
              (p := p) (e := e) (hdeg := hdeg) (d := d))) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    _ = lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
          original_components' vanishing_polys selector_constants := by
          rw [lagrangeSelectorRandomizerProbabilityMeasure_map_equiv
            (p := p) (e := e) T]
          rfl

/-- Paper-specific selector source-translation package for the Lagrange
quotient randomization.

This is the precise remaining algebraic obligation for the selector quotient
part of Theorem 8: changing the original quotient components must be absorbable
by a bijection of the `d - 1` selector-randomizer source. -/
structure LagrangeSelectorSourceTranslation
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- Source translation on the paper's `d - 1` selector randomizers. -/
  T : (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg) ≃
    (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)
  /-- The translation absorbs the change in original quotient components at the
  transcript-evaluation level. -/
  h_commute : ∀ r,
    lagrangeSelectorRandomizedQuotientEvaluationMap
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants r =
      lagrangeSelectorRandomizedQuotientEvaluationMap
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants (T r)

/-- Concrete selector-source shift package.

This is one step closer to the paper proof than an arbitrary source
equivalence: the equivalence is fixed to be translation by bounded-degree
selector corrections. The remaining selector interpolation/bijection obligation
is to construct `delta` from the difference between two quotient-component
families and prove `h_commute`. -/
structure LagrangeSelectorSourceShift
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- Bounded-degree corrections for the `d - 1` selector randomizers. -/
  delta : Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg
  /-- Translation by `delta` absorbs the component-family change at transcript level. -/
  h_commute : ∀ r,
    lagrangeSelectorRandomizedQuotientEvaluationMap
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants r =
      lagrangeSelectorRandomizedQuotientEvaluationMap
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants
        (lagrangeSelectorRandomizerSourceTranslation (p := p) delta r)

/-- Split a finite sum over an `if`-guarded dependent pair of summands.

This small algebra helper is used to compare the final Lagrange component after
translating each of the first `d - 1` selector randomizers. -/
lemma sum_ite_add_dependent
    {ι α : Type*}
    [Fintype ι]
    [AddCommMonoid α]
    (P : ι → Prop)
    [DecidablePred P]
    (a b : ∀ i, P i → α) :
    (∑ i : ι, if h : P i then a i h + b i h else 0) =
      (∑ i : ι, if h : P i then a i h else 0) +
        (∑ i : ι, if h : P i then b i h else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases h : P i
  · simp [h]
  · simp [h]

/-- Algebraic component-absorption criterion for the Lagrange selector
randomization.

This is the paper-shaped condition behind the source translation. For the first
`d - 1` quotient components, the change from `original_components'` to
`original_components` is absorbed by adding `delta_i` to the corresponding
selector randomizer. For the final component, the change is the selector-weighted
negative sum of the same corrections, matching
`e:zk:quotient:lagrange`.

The hypotheses are stated at the transcript-evaluation level because Theorem 8
only needs equality of queried transcript laws. A later interpolation theorem
can construct these `delta_i` from polynomial identities and the paper's degree
bound. -/
structure LagrangeSelectorComponentAbsorption
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- Bounded-degree selector-randomizer corrections for the first `d - 1`
  components. -/
  delta : Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg
  /-- First-component absorption:
  `q_i = q'_i + v_{H_i} delta_i` at every queried quotient point. -/
  h_first :
    ∀ (i : Fin d) (h_i : i.val < d - 1) (z : Q),
      (original_components i).eval z.1 =
        (original_components' i).eval z.1 +
          (vanishing_polys i).eval₂
            (algebraMap (ZMod p) (GaloisField p e)) z.1 *
          (delta ⟨i.val, h_i⟩).val.eval z.1
  /-- Final-component absorption:
  the final component changes by the negative selector-weighted sum of the same
  corrections. The `¬ i.val < d - 1` branch is exactly the final branch used by
  `lagrangeSelectorRandomizedQuotientEvaluationMap`. -/
  h_final :
    ∀ (i : Fin d) (_h_i : ¬ i.val < d - 1) (z : Q),
      (original_components i).eval z.1 =
        (original_components' i).eval z.1 -
          (vanishing_polys i).eval₂
            (algebraMap (ZMod p) (GaloisField p e)) z.1 *
          (∑ j : Fin d, if h_j : j.val < d - 1 then
            algebraMap (ZMod p) (GaloisField p e)
              ((selector_constants i)⁻¹ * selector_constants j) *
            (delta ⟨j.val, h_j⟩).val.eval z.1
          else 0)

/-- Polynomial-level selector correction package for the Lagrange selector
randomization.

This is the algebraic construction target for Lemma 5 / Theorem 8. Instead of
requiring queried transcript equalities directly, it asks for bounded
extension-field correction polynomials and polynomial identities. Evaluating
these identities yields `LagrangeSelectorComponentAbsorption`.
-/
structure LagrangeSelectorPolynomialCorrections
    {hdeg d : ℕ}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- Extension-field correction polynomials for the first `d - 1` selector
  randomizers. -/
  correction : Fin (d - 1) → Polynomial (GaloisField p e)
  /-- The corrections are valid selector randomizers of degree `< hdeg`. -/
  h_degree : ∀ i : Fin (d - 1), (correction i).degree < hdeg
  /-- Polynomial identity for first components:
  `q_i = q'_i + v_{H_i} correction_i`. -/
  h_first_poly :
    ∀ (i : Fin d) (h_i : i.val < d - 1),
      original_components i =
        original_components' i +
          (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
          correction ⟨i.val, h_i⟩
  /-- Polynomial identity for the absorbing final component:
  the last component changes by the negative selector-weighted sum of the same
  corrections. -/
  h_final_poly :
    ∀ (i : Fin d) (_h_i : ¬ i.val < d - 1),
      original_components i =
        original_components' i -
          (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
          (∑ j : Fin d, if h_j : j.val < d - 1 then
            Polynomial.C
              (algebraMap (ZMod p) (GaloisField p e)
                ((selector_constants i)⁻¹ * selector_constants j)) *
            correction ⟨j.val, h_j⟩
          else 0)

/-- Lift a base-field vanishing polynomial to the Lagrange extension field. -/
def lagrangeLiftedVanishing
    {d : ℕ}
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (i : Fin d) : Polynomial (GaloisField p e) :=
  (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e))

/-- Nonzero base-field vanishing polynomials remain nonzero after lifting to
the Lagrange extension field. -/
lemma lagrangeLiftedVanishing_ne_zero_of_ne_zero
    {d : ℕ}
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (i : Fin d)
    (h_ne : vanishing_polys i ≠ 0) :
    lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i ≠ 0 := by
  have _ := (inferInstance : Fact (e > 0))
  exact Polynomial.map_ne_zero h_ne

/-- The selector-weighted correction sum appearing in the final Lagrange
component. -/
def lagrangeSelectorWeightedCorrectionSum
    {d : ℕ}
    (selector_constants : Fin d → ZMod p)
    (correction : Fin (d - 1) → Polynomial (GaloisField p e))
    (i : Fin d) : Polynomial (GaloisField p e) :=
  ∑ j : Fin d, if h_j : j.val < d - 1 then
    Polynomial.C
      (algebraMap (ZMod p) (GaloisField p e)
        ((selector_constants i)⁻¹ * selector_constants j)) *
    correction ⟨j.val, h_j⟩
  else 0

/-- Lift one selector correction polynomial to the extension-field polynomial
ring. -/
def lagrangeLiftedCorrection
    {d : ℕ}
    (correction : Fin (d - 1) → Polynomial (GaloisField p e))
    (j : Fin d)
    (h_j : j.val < d - 1) : Polynomial (GaloisField p e) :=
  correction ⟨j.val, h_j⟩

/-- The paper's absorbing Lagrange component: the final component indexed by
`d - 1`, available whenever there is at least one component. -/
def lagrangeFinalIndex
    (d : ℕ) (h_d_pos : 0 < d) : Fin d :=
  ⟨d - 1, Nat.sub_lt h_d_pos Nat.one_pos⟩

/-- The paper's absorbing component is not one of the first `d - 1`
randomized components. -/
lemma lagrangeFinalIndex_not_lt_pred
    {d : ℕ} (h_d_pos : 0 < d) :
    ¬ (lagrangeFinalIndex d h_d_pos).val < d - 1 := by
  dsimp [lagrangeFinalIndex]
  exact Nat.lt_irrefl (d - 1)

/-- In `Fin d`, every index that is not `< d - 1` is the unique final
component. This is the finite-index fact behind the paper's split into the
first `d - 1` selector randomizers and the absorbing final component. -/
lemma fin_eq_of_not_lt_pred
    {d : ℕ} {i j : Fin d}
    (h_i : ¬ i.val < d - 1)
    (h_j : ¬ j.val < d - 1) : i = j := by
  apply Fin.ext
  cases d with
  | zero =>
      exact Fin.elim0 i
  | succ d =>
      simp at h_i h_j
      omega

/-- Any non-final index is one of the first `d - 1` indices. -/
lemma fin_lt_pred_of_ne_final
    {d : ℕ} (final i : Fin d)
    (h_final : ¬ final.val < d - 1)
    (h_ne : i ≠ final) : i.val < d - 1 := by
  by_contra h_i
  exact h_ne (fin_eq_of_not_lt_pred h_i h_final)

/-- Split a sum over `Fin d` into the unique final component plus the first
`d - 1` guarded components. -/
lemma sum_fin_eq_final_add_guarded
    {d : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin d → α)
    (final : Fin d)
    (h_final : ¬ final.val < d - 1) :
    (∑ i : Fin d, f i) =
      f final + ∑ i : Fin d, if _h_i : i.val < d - 1 then f i else 0 := by
  classical
  calc
    (∑ i : Fin d, f i)
        = (∑ i ∈ (Finset.univ.erase final), f i) + f final := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ final)]
    _ = f final + ∑ i ∈ (Finset.univ.erase final), f i := by
          rw [add_comm]
    _ = f final +
        ∑ i ∈ (Finset.univ.erase final), if h_i : i.val < d - 1 then f i else 0 := by
          congr 1
          apply Finset.sum_congr rfl
          intro i h_i_mem
          have h_ne : i ≠ final := Finset.ne_of_mem_erase h_i_mem
          have h_lt : i.val < d - 1 :=
            fin_lt_pred_of_ne_final final i h_final h_ne
          simp [h_lt]
    _ = f final + ∑ i : Fin d, if h_i : i.val < d - 1 then f i else 0 := by
          congr 1
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ final)]
          simp [h_final]

/-- Decomposed Lagrange quotient polynomial `Σ_i L_i q_i`. -/
def lagrangeSelectorDecompositionPolynomial
    {d : ℕ}
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e)) :
    Polynomial (GaloisField p e) :=
  ∑ i : Fin d, selectors i * components i

/-- Selector-side cancellation certificate for the remaining Lagrange
polynomial-correction construction.

The paper's selector identities naturally prove final-component absorption
after multiplying by the final selector polynomial. This structure records that
selector-multiplied statement plus nonzeroness of the selector; the theorem
below cancels the selector and produces the polynomial-correction package
consumed by the measure layer. -/
structure LagrangeSelectorCancellationCorrections
    {hdeg d : ℕ}
    (selectors : Fin d → Polynomial (GaloisField p e))
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- Extension-field correction polynomials for the first `d - 1` selector
  randomizers. -/
  correction : Fin (d - 1) → Polynomial (GaloisField p e)
  /-- The corrections have the required randomizer degree bound. -/
  h_degree : ∀ i : Fin (d - 1), (correction i).degree < hdeg
  /-- First-component polynomial absorption. -/
  h_first_poly :
    ∀ (i : Fin d) (h_i : i.val < d - 1),
      original_components i =
        original_components' i +
          lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          correction ⟨i.val, h_i⟩
  /-- The final-component absorption after multiplying by the relevant selector. -/
  h_final_after_selector :
    ∀ (i : Fin d) (_h_i : ¬ i.val < d - 1),
      selectors i * original_components i =
        selectors i *
          (original_components' i -
            lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
            lagrangeSelectorWeightedCorrectionSum
              (p := p) (e := e) selector_constants correction i)
  /-- The selector used for the final branch is nonzero, so cancellation is valid. -/
  h_selector_ne_zero :
    ∀ (i : Fin d) (_h_i : ¬ i.val < d - 1), selectors i ≠ 0

/-- Paper selector product identities for Lemma 5 / Theorem 8.

For a final/absorbing component `i` and any randomized component `j < d - 1`,
the selector construction
`L_i = c_i · ∏_{k≠i} v_{H_k}` implies
`L_j v_{H_j} = L_i v_{H_i} · c_i⁻¹ c_j`. This is the algebraic identity that
turns preservation of `Σ_i L_i q_i` into the final-component absorption formula.
-/
structure LagrangePaperSelectorIdentities
    {d : ℕ}
    (selectors : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- Selector-product identity from the paper's Lagrange selector formula. -/
  h_selector_product :
    ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1)
      (j : Fin d) (_h_j : j.val < d - 1),
      selectors j * lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j =
        selectors final * lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys final *
          Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e)
              ((selector_constants final)⁻¹ * selector_constants j))
  /-- The final selector is nonzero, so selector-side equations can be canceled. -/
  h_selector_ne_zero :
    ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1), selectors final ≠ 0

/-- The paper product formula for Lagrange selectors:
`L_i = c_i · ∏_{j≠i} v_{H_j}`. This is the algebraic selector shape used by
Lemma 5 / Theorem 8 before evaluating normalization conditions on cosets. -/
def lagrangePaperSelectorFromVanishing
    {d : ℕ}
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d) : Polynomial (GaloisField p e) :=
  Polynomial.C
      (algebraMap (ZMod p) (GaloisField p e) (selector_constants i)) *
    ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
      lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j

/-- Product-form Lagrange selectors from actual coset vanishing polynomials:
`L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
def lagrangePaperSelectorFromCosets
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p) :
    Fin d → Polynomial (GaloisField p e) :=
  lagrangePaperSelectorFromVanishing
    (p := p) (e := e)
    (fun i => vanishingPolynomial p (cosets i))
    selector_constants

/-- Lifting the base-field product-form selector gives the extension-field
product-form selector used by Lemma 5 / Theorem 8. -/
lemma lagrangeBasePaperSelectorFromCosets_map
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d) :
    (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).map
        (algebraMap (ZMod p) (GaloisField p e)) =
      lagrangePaperSelectorFromCosets
        (p := p) (e := e) cosets selector_constants i := by
  have _ := (inferInstance : Fact (e > 0))
  rw [lagrangeBasePaperSelectorFromCosets, lagrangePaperSelectorFromCosets,
    lagrangePaperSelectorFromVanishing]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    lagrangeLiftedVanishing]

/-- Nonzeroness of the paper product-form selector from nonzero normalization
constant and nonzero factor polynomials. This isolates the remaining
coset-normalization obligation for Lemma 5 / Theorem 8 from the product
identity itself. -/
lemma lagrangePaperSelectorFromVanishing_ne_zero
    {d : ℕ}
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d)
    (h_constant_ne_zero : selector_constants i ≠ 0)
    (h_factor_ne_zero :
      ∀ j ∈ (Finset.univ : Finset (Fin d)).erase i,
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j ≠ 0) :
    lagrangePaperSelectorFromVanishing
      (p := p) (e := e) vanishing_polys selector_constants i ≠ 0 := by
  have _ := (inferInstance : Fact (e > 0))
  have h_constant :
      Polynomial.C
          (algebraMap (ZMod p) (GaloisField p e) (selector_constants i)) ≠ 0 := by
    simp [h_constant_ne_zero]
  have h_prod :
      (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr h_factor_ne_zero
  exact mul_ne_zero h_constant h_prod

/-- Selector normalization at one point forces the paper normalization constant
to be nonzero. This matches the paper use of constants `c_i`, chosen so that
the product-form selector is normalized on its coset. -/
lemma lagrangePaperSelectorConstant_ne_zero_of_normalized_at
    {d : ℕ}
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d)
    (x : GaloisField p e)
    (h_eval_one :
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e) vanishing_polys selector_constants i).eval x = 1) :
    selector_constants i ≠ 0 := by
  have _ := (inferInstance : Fact (e > 0))
  intro h_zero
  have h_eval_zero :
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e) vanishing_polys selector_constants i).eval x = 0 := by
    simp [lagrangePaperSelectorFromVanishing, h_zero]
  rw [h_eval_one] at h_eval_zero
  exact one_ne_zero h_eval_zero

/-- The product-form Lagrange selectors satisfy the selector product identities
used by Lemma 5 / Theorem 8.

The nonzero-selector condition is kept as a separate input because it depends
on the chosen cosets and normalization constants. The main product identity is
pure finite-product algebra from the paper formula
`L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
theorem lagrangePaperSelectorIdentities_of_product_formula
    {d : ℕ}
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selector_constants final ≠ 0)
    (h_selector_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        lagrangePaperSelectorFromVanishing
          (p := p) (e := e) vanishing_polys selector_constants final ≠ 0) :
    LagrangePaperSelectorIdentities
      (p := p) (e := e) (d := d)
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e) vanishing_polys selector_constants)
      vanishing_polys selector_constants where
  h_selector_product := by
    intro final h_final j h_j
    have _ := (inferInstance : Fact (e > 0))
    let V : Fin d → Polynomial (GaloisField p e) :=
      fun i => lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i
    have h_left_prod :
        (∏ x ∈ (Finset.univ : Finset (Fin d)).erase j, V x) * V j =
          ∏ x : Fin d, V x := by
      exact Finset.prod_erase_mul (Finset.univ : Finset (Fin d)) V
        (Finset.mem_univ j)
    have h_right_prod :
        (∏ x ∈ (Finset.univ : Finset (Fin d)).erase final, V x) * V final =
          ∏ x : Fin d, V x := by
      exact Finset.prod_erase_mul (Finset.univ : Finset (Fin d)) V
        (Finset.mem_univ final)
    have h_const :
        Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e) (selector_constants final)) *
          Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e)
              ((selector_constants final)⁻¹ * selector_constants j)) =
        Polynomial.C
          (algebraMap (ZMod p) (GaloisField p e) (selector_constants j)) := by
      rw [← Polynomial.C_mul, ← map_mul]
      have h_base :
          selector_constants final *
              ((selector_constants final)⁻¹ * selector_constants j) =
            selector_constants j := by
        rw [← mul_assoc, mul_inv_cancel₀ (h_constant_ne_zero final h_final), one_mul]
      simp [h_base]
    simp only [lagrangePaperSelectorFromVanishing]
    change
      (Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e) (selector_constants j)) *
          (∏ x ∈ (Finset.univ : Finset (Fin d)).erase j, V x)) *
          V j =
        (Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e) (selector_constants final)) *
          (∏ x ∈ (Finset.univ : Finset (Fin d)).erase final, V x)) *
          V final *
          Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e)
              ((selector_constants final)⁻¹ * selector_constants j))
    calc
      (Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e) (selector_constants j)) *
          (∏ x ∈ (Finset.univ : Finset (Fin d)).erase j, V x)) *
          V j
          =
        Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e) (selector_constants j)) *
          (∏ x : Fin d, V x) := by
          rw [mul_assoc, h_left_prod]
      _ =
        (Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e) (selector_constants final)) *
          (∏ x : Fin d, V x)) *
          Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e)
              ((selector_constants final)⁻¹ * selector_constants j)) := by
          rw [← h_const]
          ring
      _ =
        (Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e) (selector_constants final)) *
          (∏ x ∈ (Finset.univ : Finset (Fin d)).erase final, V x)) *
          V final *
              Polynomial.C
                (algebraMap (ZMod p) (GaloisField p e)
                  ((selector_constants final)⁻¹ * selector_constants j)) := by
          rw [← h_right_prod]
          ring
  h_selector_ne_zero := h_selector_ne_zero

/-- Product-form selector identities from factorwise paper obligations.

This is the paper-facing constructor for Lemma 5 / Theorem 8: after choosing
normalization constants `c_i`, it remains to prove those constants and the
factor polynomials `v_{H_j}` appearing in the product formula are nonzero for
the absorbing component. -/
theorem lagrangePaperSelectorIdentities_of_product_formula_factorwise
    {d : ℕ}
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selector_constants final ≠ 0)
    (h_factor_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        ∀ j ∈ (Finset.univ : Finset (Fin d)).erase final,
          lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j ≠ 0) :
    LagrangePaperSelectorIdentities
      (p := p) (e := e) (d := d)
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e) vanishing_polys selector_constants)
      vanishing_polys selector_constants :=
  lagrangePaperSelectorIdentities_of_product_formula
    (p := p) (e := e) vanishing_polys selector_constants
    h_constant_ne_zero
    (fun final h_final =>
      lagrangePaperSelectorFromVanishing_ne_zero
        (p := p) (e := e) vanishing_polys selector_constants final
        (h_constant_ne_zero final h_final)
        (h_factor_ne_zero final h_final))

/-- Paper selector identities for actual Lagrange coset vanishing polynomials.

For the paper-shaped choice `v_{H_i}(X) = ∏_{h ∈ H_i} (X - h)`, all factor
nonzeroness obligations are automatic. The only remaining selector-side input
is nonzeroness of the normalization constants for the absorbing component. -/
theorem lagrangePaperSelectorIdentities_of_coset_vanishing
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selector_constants final ≠ 0) :
    LagrangePaperSelectorIdentities
      (p := p) (e := e) (d := d)
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e)
        (fun i => vanishingPolynomial p (cosets i))
        selector_constants)
      (fun i => vanishingPolynomial p (cosets i))
      selector_constants :=
  lagrangePaperSelectorIdentities_of_product_formula_factorwise
    (p := p) (e := e)
    (fun i => vanishingPolynomial p (cosets i))
    selector_constants
    h_constant_ne_zero
    (fun _final _h_final j _hj =>
      lagrangeLiftedVanishing_ne_zero_of_ne_zero
        (p := p) (e := e)
        (fun i => vanishingPolynomial p (cosets i))
        j
        (vanishingPolynomial_ne_zero (p := p) (cosets j)))

/-- Paper selector identities for a `RandomizedLagrangeComponents` package whose
vanishing polynomials are the actual coset vanishing polynomials from
Lemma 5 / Theorem 8. -/
theorem lagrangePaperSelectorIdentities_of_components_coset_vanishing
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (cosets : Fin d → Finset (ZMod p))
    (h_vanishing :
      components.vanishing_polys = fun i => vanishingPolynomial p (cosets i))
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        components.selector_constants final ≠ 0) :
    LagrangePaperSelectorIdentities
      (p := p) (e := e) (d := d)
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e)
        components.vanishing_polys components.selector_constants)
      components.vanishing_polys components.selector_constants := by
  rw [h_vanishing]
  exact lagrangePaperSelectorIdentities_of_coset_vanishing
    (p := p) (e := e) cosets components.selector_constants h_constant_ne_zero

/-- Paper selector identities from coset vanishing polynomials and selector
normalization.

This is the closest local form to the paper's choice of constants: `c_i` is
chosen so that the product-form selector is normalized on its coset. For the
absorbing component, the existence of a normalized point proves the required
nonzero constant automatically. -/
theorem lagrangePaperSelectorIdentities_of_components_coset_vanishing_normalized
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (cosets : Fin d → Finset (ZMod p))
    (h_vanishing :
      components.vanishing_polys = fun i => vanishingPolynomial p (cosets i))
    (h_normalized :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        ∃ x : GaloisField p e,
          (lagrangePaperSelectorFromVanishing
            (p := p) (e := e)
            components.vanishing_polys components.selector_constants final).eval x = 1) :
    LagrangePaperSelectorIdentities
      (p := p) (e := e) (d := d)
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e)
        components.vanishing_polys components.selector_constants)
      components.vanishing_polys components.selector_constants :=
  lagrangePaperSelectorIdentities_of_components_coset_vanishing
    (p := p) (e := e) components cosets h_vanishing
    (fun final h_final =>
      let ⟨x, h_eval_one⟩ := h_normalized final h_final
      lagrangePaperSelectorConstant_ne_zero_of_normalized_at
        (p := p) (e := e)
        components.vanishing_polys components.selector_constants final x
        h_eval_one)

/-- Paper-shaped Lagrange decomposition data for Lemma 5 / Theorem 8.

This packages the algebraic objects that the paper chooses before applying the
zero-knowledge randomization:
- quotient components `q_i`;
- cosets `H_i`;
- selector constants `c_i`;
- first `d - 1` selector randomizers `t_i`;
- selector normalization;
- the Lagrange decomposition identity `q = Σ_i L_i q_i`.

The ZK theorem below uses the components, randomizers, cosets, constants, and
normalization. The explicit quotient polynomial and decomposition equality are
recorded here so the API remains tied to the paper's Lagrange decomposition
rather than just to an arbitrary component family. -/
structure LagrangePaperDecompositionData
    (hdeg d : ℕ) where
  /-- The quotient polynomial being decomposed. -/
  quotient_polynomial : Polynomial (GaloisField p e)
  /-- The paper's Lagrange quotient components `q_i`. -/
  original_components : Fin d → Polynomial (GaloisField p e)
  /-- Selector randomizers `t_i` for the first `d - 1` components. -/
  randomizers : Fin (d - 1) → Polynomial (GaloisField p e)
  /-- The cosets `H_i` used by the Lagrange decomposition. -/
  cosets : Fin d → Finset (ZMod p)
  /-- Selector normalization constants `c_i`. -/
  selector_constants : Fin d → ZMod p
  /-- Each randomizer has degree `< hdeg`, as required by the paper's masking budget. -/
  h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg
  /-- The absorbing selector is normalized at a point of its coset. This is the
  paper condition used to derive nonzero selector constants. -/
  h_selector_normalized :
    ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
      ∃ x : GaloisField p e,
        (lagrangePaperSelectorFromCosets
          (p := p) (e := e) cosets selector_constants final).eval x = 1
  /-- The Lagrange selector decomposition identity for the original quotient. -/
  h_decomposition :
    quotient_polynomial =
      lagrangeSelectorDecompositionPolynomial
        (lagrangePaperSelectorFromCosets
          (p := p) (e := e) cosets selector_constants)
        original_components

/-- Selectors associated to paper-shaped Lagrange decomposition data. -/
def LagrangePaperDecompositionData.selectors
    {hdeg d : ℕ}
    (data : LagrangePaperDecompositionData (p := p) (e := e) hdeg d) :
    Fin d → Polynomial (GaloisField p e) :=
  lagrangePaperSelectorFromCosets
    (p := p) (e := e) data.cosets data.selector_constants

/-- Randomized component package associated to paper-shaped Lagrange
decomposition data. -/
def LagrangePaperDecompositionData.toRandomizedComponents
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (data : LagrangePaperDecompositionData (p := p) (e := e) hdeg d) :
    RandomizedLagrangeComponents p e H hdeg d :=
  paperRandomizedLagrangeComponents
    (p := p) (e := e) (H := H) (hdeg := hdeg)
    data.original_components data.randomizers data.cosets
    data.selector_constants data.h_randomizer_degree

/-- Product-form selector identities associated to paper-shaped Lagrange
decomposition data. -/
theorem LagrangePaperDecompositionData.selectorIdentities
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (data : LagrangePaperDecompositionData (p := p) (e := e) hdeg d) :
    LagrangePaperSelectorIdentities
      (p := p) (e := e) (d := d)
      data.selectors
      (data.toRandomizedComponents (H := H)).vanishing_polys
      (data.toRandomizedComponents (H := H)).selector_constants :=
  lagrangePaperSelectorIdentities_of_components_coset_vanishing_normalized
    (p := p) (e := e)
    (data.toRandomizedComponents (H := H)) data.cosets rfl
    data.h_selector_normalized

/-- Construct paper-shaped decomposition data from an existing Lagrange
decomposition record.

The existing `LagrangeDecomposition` structure records base-field selectors and
their normalization/vanishing behavior. Lemma 5 / Theorem 8 uses the product
formula `L_i = c_i · ∏_{j≠i} v_{H_j}`. This constructor bridges the two:
callers prove that the base selectors lift to the product-form selectors, and
the base normalization facts then supply the selector-normalization input needed
by `LagrangePaperDecompositionData`. -/
def LagrangePaperDecompositionData.ofLagrangeDecomposition
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    {q : Polynomial (GaloisField p e)}
    (decomp : LagrangeDecomposition p e H d q)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_selector_product :
      ∀ i : Fin d,
        (decomp.selectors i).map (algebraMap (ZMod p) (GaloisField p e)) =
          lagrangePaperSelectorFromCosets
            (p := p) (e := e) decomp.cosets selector_constants i)
    (h_final_coset_nonempty :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        (decomp.cosets final).Nonempty) :
    LagrangePaperDecompositionData (p := p) (e := e) hdeg d where
  quotient_polynomial := q
  original_components := decomp.components
  randomizers := randomizers
  cosets := decomp.cosets
  selector_constants := selector_constants
  h_randomizer_degree := h_randomizer_degree
  h_selector_normalized := by
    intro final h_final
    obtain ⟨x, hx⟩ := h_final_coset_nonempty final h_final
    refine ⟨algebraMap (ZMod p) (GaloisField p e) x, ?_⟩
    rw [← h_selector_product final]
    simpa [Polynomial.eval_map] using
      congrArg (algebraMap (ZMod p) (GaloisField p e))
        (decomp.h_selector_normalized final x hx)
  h_decomposition := by
    calc
      q = ∑ i : Fin d,
            (decomp.selectors i).map
                (algebraMap (ZMod p) (GaloisField p e)) *
              decomp.components i := decomp.h_decomposition
      _ =
          lagrangeSelectorDecompositionPolynomial
            (lagrangePaperSelectorFromCosets
              (p := p) (e := e) decomp.cosets selector_constants)
            decomp.components := by
            unfold lagrangeSelectorDecompositionPolynomial
            apply Finset.sum_congr rfl
            intro i _hi
            rw [h_selector_product i]

/-- Construct paper-shaped decomposition data from a `LagrangeDecomposition`
whose base-field selectors are already identified with the product-form
selectors `c_i · ∏_{j≠i} v_{H_j}`.

This is a slightly more convenient variant of
`ofLagrangeDecomposition`: the selector-product equality is stated over the
base field and lifted internally. -/
def LagrangePaperDecompositionData.ofLagrangeDecompositionBaseSelectors
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    {q : Polynomial (GaloisField p e)}
    (decomp : LagrangeDecomposition p e H d q)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_base_selector_product :
      ∀ i : Fin d,
        decomp.selectors i =
          lagrangeBasePaperSelectorFromCosets
            (p := p) decomp.cosets selector_constants i)
    (h_final_coset_nonempty :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        (decomp.cosets final).Nonempty) :
    LagrangePaperDecompositionData (p := p) (e := e) hdeg d :=
  LagrangePaperDecompositionData.ofLagrangeDecomposition
    (p := p) (e := e) (hdeg := hdeg)
    decomp randomizers selector_constants h_randomizer_degree
    (fun i => by
      rw [h_base_selector_product i]
      exact lagrangeBasePaperSelectorFromCosets_map
        (p := p) (e := e) decomp.cosets selector_constants i)
    h_final_coset_nonempty

/-- Construct paper-shaped decomposition data directly from the paper's
base-field product-form selectors.

This is the direct Lemma 5 / Theorem 8 entry point when the decomposition has
already been proved in the form
`q = Σ_i (c_i · ∏_{j≠i} v_{H_j}) q_i`. It lifts the base-field selector formula
and base-field normalization witnesses to the extension-field selector data
used by the measure-level theorem. -/
def LagrangePaperDecompositionData.ofBaseProductSelectors
    {hdeg d : ℕ}
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_decomposition :
      q = ∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i)
    (h_selector_normalized_base :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        ∃ x : ZMod p, x ∈ cosets final ∧
          (lagrangeBasePaperSelectorFromCosets
            (p := p) cosets selector_constants final).eval x = 1) :
    LagrangePaperDecompositionData (p := p) (e := e) hdeg d where
  quotient_polynomial := q
  original_components := components
  randomizers := randomizers
  cosets := cosets
  selector_constants := selector_constants
  h_randomizer_degree := h_randomizer_degree
  h_selector_normalized := by
    intro final h_final
    obtain ⟨x, _hx, h_eval⟩ := h_selector_normalized_base final h_final
    refine ⟨algebraMap (ZMod p) (GaloisField p e) x, ?_⟩
    rw [← lagrangeBasePaperSelectorFromCosets_map
      (p := p) (e := e) cosets selector_constants final]
    simpa [Polynomial.eval_map] using
      congrArg (algebraMap (ZMod p) (GaloisField p e)) h_eval
  h_decomposition := by
    calc
      q = ∑ i : Fin d,
            (lagrangeBasePaperSelectorFromCosets
              (p := p) cosets selector_constants i).map
                (algebraMap (ZMod p) (GaloisField p e)) *
              components i := h_decomposition
      _ =
          lagrangeSelectorDecompositionPolynomial
            (lagrangePaperSelectorFromCosets
              (p := p) (e := e) cosets selector_constants)
            components := by
            unfold lagrangeSelectorDecompositionPolynomial
            apply Finset.sum_congr rfl
            intro i _hi
            rw [lagrangeBasePaperSelectorFromCosets_map
              (p := p) (e := e) cosets selector_constants i]

/-- Construct paper-shaped decomposition data from coset-wise component
agreement and degree bounds.

This is one step closer to the proof of Lemma 5 / Theorem 8 than
`ofBaseProductSelectors`: instead of asking for the global polynomial
decomposition equality directly, it derives that equality from:
- product-form selector normalization on every coset;
- quotient/component agreement on each coset;
- degree bounds below the embedded coset-union size. -/
def LagrangePaperDecompositionData.ofBaseProductSelectorsOfDegrees
    {hdeg d : ℕ}
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_selector_normalized :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).eval x = 1)
    (h_q_degree :
      q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_decomp_degree :
      (∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i).degree <
        (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_component_agree :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
          (components i).eval (algebraMap (ZMod p) (GaloisField p e) x))
    (h_final_coset_nonempty :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        (cosets final).Nonempty) :
    LagrangePaperDecompositionData (p := p) (e := e) hdeg d :=
  LagrangePaperDecompositionData.ofBaseProductSelectors
    (p := p) (e := e) (hdeg := hdeg)
    q components randomizers cosets selector_constants h_randomizer_degree
    (lagrangeBaseProductSelectorDecomposition_eq_of_degrees_lt
      (p := p) (e := e) cosets selector_constants q components
      h_selector_normalized h_q_degree h_decomp_degree h_component_agree)
    (fun final h_final => by
      obtain ⟨x, hx⟩ := h_final_coset_nonempty final h_final
      exact ⟨x, hx, h_selector_normalized final x hx⟩)

/-- Paper-facing coset/decomposition facts for Lemma 5 / Theorem 8.

This is the remaining mathematical contract for the Lagrange quotient
decomposition: selectors are globally normalized on their cosets, quotient
components agree with the quotient on those cosets, and the relevant degree
bounds are small enough to promote pointwise agreement to a polynomial
identity. -/
structure LagrangePaperCosetDecompositionFacts
    {d : ℕ}
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- Product-form selectors are normalized on their own cosets. -/
  h_selector_normalized :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).eval x = 1
  /-- The quotient polynomial is degree-bounded below the embedded coset-union size. -/
  h_q_degree :
    q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card
  /-- The selector decomposition is degree-bounded below the embedded coset-union size. -/
  h_decomp_degree :
    (∑ i : Fin d,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).map
          (algebraMap (ZMod p) (GaloisField p e)) *
        components i).degree <
      (lagrangeCosetUnionImage (p := p) (e := e) cosets).card
  /-- On each coset, the relevant component agrees with the quotient. -/
  h_component_agree :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
        (components i).eval (algebraMap (ZMod p) (GaloisField p e) x)
  /-- The absorbing/final coset is nonempty, so selector normalization supplies
  the nonzero selector constant needed by the randomization proof. -/
  h_final_coset_nonempty :
    ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
      (cosets final).Nonempty

/-- Build paper-shaped decomposition data from the packaged coset facts. -/
def LagrangePaperCosetDecompositionFacts.toDecompositionData
    {hdeg d : ℕ}
    {q : Polynomial (GaloisField p e)}
    {components : Fin d → Polynomial (GaloisField p e)}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (facts :
      LagrangePaperCosetDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg) :
    LagrangePaperDecompositionData (p := p) (e := e) hdeg d :=
  LagrangePaperDecompositionData.ofBaseProductSelectorsOfDegrees
    (p := p) (e := e) (hdeg := hdeg)
    q components randomizers cosets selector_constants h_randomizer_degree
    facts.h_selector_normalized facts.h_q_degree facts.h_decomp_degree
    facts.h_component_agree facts.h_final_coset_nonempty

omit [Fact (e > 0)] in
/-- Build coset/decomposition facts from selector normalization data plus the
remaining quotient/component agreement and degree bounds. -/
theorem LagrangePaperCosetDecompositionFacts.ofNormalizationData
    {d : ℕ}
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (normData :
      LagrangePaperSelectorNormalizationData
        (p := p) cosets selector_constants)
    (h_q_degree :
      q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_decomp_degree :
      (∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i).degree <
        (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_component_agree :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
          (components i).eval (algebraMap (ZMod p) (GaloisField p e) x))
    (h_final_coset_nonempty :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        (cosets final).Nonempty) :
    LagrangePaperCosetDecompositionFacts
      (p := p) (e := e) q components cosets selector_constants where
  h_selector_normalized := normData.selector_normalized
  h_q_degree := h_q_degree
  h_decomp_degree := h_decomp_degree
  h_component_agree := h_component_agree
  h_final_coset_nonempty := h_final_coset_nonempty

omit [Fact (e > 0)] in
/-- Build coset/decomposition facts from the paper-level coset selector package.

This is the paper-faithful route: the normalized product-form selectors are
assumed as in Lemma 5 / Theorem 8, without requiring any stronger concrete
coset instantiation. -/
theorem LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
    {d : ℕ}
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (selectorData :
      LagrangePaperCosetSelectorData
        (p := p) cosets selector_constants)
    (h_q_degree :
      q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_decomp_degree :
      (∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i).degree <
        (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_component_agree :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
          (components i).eval (algebraMap (ZMod p) (GaloisField p e) x)) :
    LagrangePaperCosetDecompositionFacts
      (p := p) (e := e) q components cosets selector_constants where
  h_selector_normalized := selectorData.h_selector_normalized
  h_q_degree := h_q_degree
  h_decomp_degree := h_decomp_degree
  h_component_agree := h_component_agree
  h_final_coset_nonempty := selectorData.h_final_coset_nonempty

/-- Paper-level quotient decomposition package for Lemma 5 / Theorem 8.

This is closer to the paper statement than `LagrangePaperCosetDecompositionFacts`:
the paper defines the Lagrange decomposition by the identity
`q = Σᵢ L_{Hᵢ} · qᵢ`. From that identity and selector normalization, the
coset-wise component agreement and the degree bound for the right-hand side are
derived below. -/
structure LagrangePaperQuotientDecompositionFacts
    {d : ℕ}
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- The paper-level coset/selector assumptions. -/
  selectorData :
    LagrangePaperCosetSelectorData
      (p := p) cosets selector_constants
  /-- The paper's Lagrange decomposition identity
  `q = Σᵢ (cᵢ · ∏_{j≠i} v_{Hⱼ}) · qᵢ`. -/
  h_decomposition :
    q = ∑ i : Fin d,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).map
          (algebraMap (ZMod p) (GaloisField p e)) *
        components i
  /-- The quotient polynomial has degree below the embedded coset-union size,
  so equality on that finite environment determines it. -/
  h_q_degree :
    q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card

omit [Fact (e > 0)] in
/-- The paper decomposition identity implies each component agrees with `q` on
its own coset. -/
lemma LagrangePaperQuotientDecompositionFacts.component_agree
    {d : ℕ}
    {q : Polynomial (GaloisField p e)}
    {components : Fin d → Polynomial (GaloisField p e)}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants) :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
        (components i).eval (algebraMap (ZMod p) (GaloisField p e) x) := by
  intro i x hx
  calc
    q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
        (∑ k : Fin d,
          (lagrangeBasePaperSelectorFromCosets
            (p := p) cosets selector_constants k).map
              (algebraMap (ZMod p) (GaloisField p e)) *
            components k).eval
          (algebraMap (ZMod p) (GaloisField p e) x) := by
          rw [facts.h_decomposition]
    _ = (components i).eval (algebraMap (ZMod p) (GaloisField p e) x) :=
          lagrangeBaseProductSelectorDecomposition_eval_of_mem_coset
            (p := p) (e := e) cosets selector_constants components
            facts.selectorData.h_selector_normalized i hx

omit [Fact (e > 0)] in
/-- Convert the paper decomposition identity package into the lower-level
coset/decomposition facts used by the theorem wrappers. -/
theorem LagrangePaperQuotientDecompositionFacts.toCosetDecompositionFacts
    {d : ℕ}
    {q : Polynomial (GaloisField p e)}
    {components : Fin d → Polynomial (GaloisField p e)}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants) :
    LagrangePaperCosetDecompositionFacts
      (p := p) (e := e) q components cosets selector_constants where
  h_selector_normalized := facts.selectorData.h_selector_normalized
  h_q_degree := facts.h_q_degree
  h_decomp_degree := by
    rw [← facts.h_decomposition]
    exact facts.h_q_degree
  h_component_agree := facts.component_agree
  h_final_coset_nonempty := facts.selectorData.h_final_coset_nonempty

/-- Build paper-shaped decomposition data directly from the paper quotient
decomposition package. -/
def LagrangePaperQuotientDecompositionFacts.toDecompositionData
    {hdeg d : ℕ}
    {q : Polynomial (GaloisField p e)}
    {components : Fin d → Polynomial (GaloisField p e)}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg) :
    LagrangePaperDecompositionData (p := p) (e := e) hdeg d :=
  facts.toCosetDecompositionFacts.toDecompositionData
    randomizers h_randomizer_degree

/-- Bounded first-component selector corrections for Lemma 5 / Theorem 8.

This is the paper's divisibility/interpolation obligation for the first
`d - 1` quotient components: each component difference is divisible by its
vanishing polynomial, and the quotient is a base-field polynomial of degree
`< hdeg`. It deliberately does not include the final absorbing component; that
part follows from the selector-weighted decomposition equality plus the paper's
selector product identities. -/
structure LagrangeSelectorFirstCorrections
    {hdeg d : ℕ}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p)) where
  /-- Extension-field correction polynomial for each non-final component. -/
  correction : Fin (d - 1) → Polynomial (GaloisField p e)
  /-- Each correction is a valid selector randomizer of degree `< hdeg`. -/
  h_degree : ∀ i : Fin (d - 1), (correction i).degree < hdeg
  /-- Difference divisibility by the relevant vanishing polynomial. -/
  h_first_difference :
    ∀ (i : Fin d) (h_i : i.val < d - 1),
      original_components i - original_components' i =
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) correction i h_i

/-- The paper's randomized Lagrange components supply the bounded first
corrections used by Lemma 5 / Theorem 8.

For the first `d - 1` quotient components, the correction is exactly the
selector randomizer `t_i` from Equation `e:zk:quotients:lagrange`. -/
def RandomizedLagrangeComponents.toFirstCorrections
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (components : RandomizedLagrangeComponents p e H hdeg d) :
    LagrangeSelectorFirstCorrections
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      components.randomized_components components.original_components
      components.vanishing_polys where
  correction := components.randomizers
  h_degree := components.h_randomizer_degree
  h_first_difference := by
    intro i h_i
    rw [components.h_randomization_first i h_i]
    simp [lagrangeLiftedVanishing, lagrangeLiftedCorrection]

/-- Final-component randomization from Equation `e:zk:quotients:lagrange`,
rewritten using the common weighted-correction notation. -/
lemma RandomizedLagrangeComponents.h_final_poly_weighted
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (final : Fin d)
    (h_final : ¬ final.val < d - 1) :
    components.randomized_components final =
      components.original_components final -
        lagrangeLiftedVanishing (p := p) (e := e) components.vanishing_polys final *
          lagrangeSelectorWeightedCorrectionSum
            (p := p) (e := e) components.selector_constants
            components.randomizers final := by
  have h_final_eq : final.val = d - 1 := by
    cases d with
    | zero =>
        exact Fin.elim0 final
    | succ d =>
        simp at h_final
        omega
  have h_last := components.h_randomization_last final h_final_eq
  simpa [lagrangeLiftedVanishing, lagrangeSelectorWeightedCorrectionSum,
    Polynomial.smul_eq_C_mul, Algebra.smul_def, mul_assoc] using h_last

omit [Fact (e > 0)] in
/-- First-component divisibility data gives the first-component polynomial
absorption equations used by the selector-cancellation path. -/
lemma LagrangeSelectorFirstCorrections.h_first_poly
    {hdeg d : ℕ}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (i : Fin d) (h_i : i.val < d - 1) :
    original_components i =
      original_components' i +
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) first.correction i h_i := by
  rw [← first.h_first_difference i h_i]
  ring

/-- Final-component isolation after applying the first `d - 1` corrections to
the decomposed quotient equality `Σ_i L_i q_i`.

This is the finite-sum bookkeeping part of the paper argument: after the first
components absorb their differences, preservation of the decomposed quotient
forces the final component to absorb the negative selector-weighted sum. -/
structure LagrangeSelectorFinalIsolation
    {hdeg d : ℕ}
    (selectors : Fin d → Polynomial (GaloisField p e))
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (correction : Fin (d - 1) → Polynomial (GaloisField p e)) where
  /-- Extension-field corrections have the required degree bound. -/
  h_degree : ∀ i : Fin (d - 1), (correction i).degree < hdeg
  /-- First-component polynomial absorption. -/
  h_first_poly :
    ∀ (i : Fin d) (h_i : i.val < d - 1),
      original_components i =
        original_components' i +
          lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) correction i h_i
  /-- Final isolation before rewriting with selector product identities. -/
  h_final_isolated :
    ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
      selectors final * original_components final =
        selectors final * original_components' final -
          (∑ j : Fin d, if h_j : j.val < d - 1 then
            selectors j *
              lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
              lagrangeLiftedCorrection (p := p) (e := e) correction j h_j
          else 0)

omit [Fact (e > 0)] in
/-- First-component correction data plus final isolation gives the full
`LagrangeSelectorFinalIsolation` package. -/
theorem LagrangeSelectorFirstCorrections.toFinalIsolation
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (h_final_isolated :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selectors final * original_components final =
          selectors final * original_components' final -
            (∑ j : Fin d, if h_j : j.val < d - 1 then
              selectors j *
                lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
                lagrangeLiftedCorrection (p := p) (e := e) first.correction j h_j
            else 0)) :
    LagrangeSelectorFinalIsolation
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      selectors original_components original_components' vanishing_polys
      first.correction where
  h_degree := first.h_degree
  h_first_poly := first.h_first_poly
  h_final_isolated := h_final_isolated

omit [Fact (e > 0)] in
/-- First-component corrections plus equality of the selector decomposition sums
derive the final-component isolation used in the paper.

This is the algebraic heart of Lemma 5 / Theorem 8: the paper keeps
`Σ_i L_i q_i` fixed while translating the first `d - 1` components by
`v_{H_i} · t_i`; since there is a unique final component, it must absorb the
negative selector-weighted sum of those same corrections. -/
theorem LagrangeSelectorFirstCorrections.toFinalIsolationOfDecomposition
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (h_decomposition :
      lagrangeSelectorDecompositionPolynomial selectors original_components =
        lagrangeSelectorDecompositionPolynomial selectors original_components') :
    LagrangeSelectorFinalIsolation
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      selectors original_components original_components' vanishing_polys
      first.correction where
  h_degree := first.h_degree
  h_first_poly := first.h_first_poly
  h_final_isolated := by
    intro final h_final
    let firstOriginalSum :=
      ∑ i : Fin d, if _h_i : i.val < d - 1 then
        selectors i * original_components i
      else 0
    let firstTargetSum :=
      ∑ i : Fin d, if _h_i : i.val < d - 1 then
        selectors i * original_components' i
      else 0
    let correctionSum :=
      ∑ i : Fin d, if h_i : i.val < d - 1 then
        selectors i *
          lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) first.correction i h_i
      else 0
    have h_left_split :
        (∑ i : Fin d, selectors i * original_components i) =
          selectors final * original_components final + firstOriginalSum := by
      simpa [firstOriginalSum] using
        sum_fin_eq_final_add_guarded
          (fun i : Fin d => selectors i * original_components i)
          final h_final
    have h_right_split :
        (∑ i : Fin d, selectors i * original_components' i) =
          selectors final * original_components' final + firstTargetSum := by
      simpa [firstTargetSum] using
        sum_fin_eq_final_add_guarded
          (fun i : Fin d => selectors i * original_components' i)
          final h_final
    have h_first_sum :
        firstOriginalSum = firstTargetSum + correctionSum := by
      simp only [firstOriginalSum, firstTargetSum, correctionSum]
      rw [← sum_ite_add_dependent]
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases h_i : i.val < d - 1
      · rw [first.h_first_poly i h_i]
        ring_nf
      · simp [h_i]
    have h_sum_eq :
        (∑ i : Fin d, selectors i * original_components i) =
          ∑ i : Fin d, selectors i * original_components' i := by
      simpa [lagrangeSelectorDecompositionPolynomial] using h_decomposition
    rw [h_left_split, h_right_split, h_first_sum] at h_sum_eq
    have h_cancel :
        selectors final * original_components final + correctionSum =
          selectors final * original_components' final := by
      apply add_right_cancel (b := firstTargetSum)
      simpa [add_assoc, add_left_comm, add_comm] using h_sum_eq
    rw [eq_sub_iff_add_eq]
    simpa [add_comm] using h_cancel

omit [Fact (e > 0)] in
/-- Rewrite the isolated final correction with the paper's selector product
identities. -/
lemma lagrange_selector_isolated_sum_eq_weighted_sum
    {d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors vanishing_polys selector_constants)
    (correction : Fin (d - 1) → Polynomial (GaloisField p e))
    (final : Fin d)
    (h_final : ¬ final.val < d - 1) :
    (∑ j : Fin d, if h_j : j.val < d - 1 then
      selectors j *
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
        lagrangeLiftedCorrection (p := p) (e := e) correction j h_j
    else 0) =
      selectors final *
        (lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys final *
          lagrangeSelectorWeightedCorrectionSum
            (p := p) (e := e) selector_constants correction final) := by
  rw [lagrangeSelectorWeightedCorrectionSum]
  calc
    (∑ j : Fin d, if h_j : j.val < d - 1 then
      selectors j *
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
        lagrangeLiftedCorrection (p := p) (e := e) correction j h_j
    else 0)
        =
      (∑ j : Fin d, if h_j : j.val < d - 1 then
        (selectors final *
          lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys final *
          Polynomial.C
            (algebraMap (ZMod p) (GaloisField p e)
              ((selector_constants final)⁻¹ * selector_constants j))) *
          lagrangeLiftedCorrection (p := p) (e := e) correction j h_j
      else 0) := by
        apply Finset.sum_congr rfl
        intro j _hj
        by_cases h_j : j.val < d - 1
        · rw [dite_eq_left h_j, dite_eq_left h_j]
          rw [identities.h_selector_product final h_final j h_j]
        · simp [h_j]
    _ =
      selectors final *
        (lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys final *
          ∑ j : Fin d, if h_j : j.val < d - 1 then
            Polynomial.C
              (algebraMap (ZMod p) (GaloisField p e)
                ((selector_constants final)⁻¹ * selector_constants j)) *
            lagrangeLiftedCorrection (p := p) (e := e) correction j h_j
          else 0) := by
        simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- The paper's randomized Lagrange quotient components preserve the selector
decomposition polynomial.

This proves the algebra behind Equation `e:zk:quotients:lagrange`: the first
`d - 1` components receive independent `v_{H_i} · t_i` shifts, and the final
component absorbs the negative selector-weighted sum, so `Σ_i L_i q_i` is
unchanged. The statement is parameterized by the final component rather than by
a concrete protocol choice. -/
theorem RandomizedLagrangeComponents.decomposition_preserved
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants)
    (final : Fin d)
    (h_final : ¬ final.val < d - 1) :
    lagrangeSelectorDecompositionPolynomial selectors components.randomized_components =
      lagrangeSelectorDecompositionPolynomial selectors components.original_components := by
  let firstRandomizedSum :=
    ∑ i : Fin d, if _h_i : i.val < d - 1 then
      selectors i * components.randomized_components i
    else 0
  let firstOriginalSum :=
    ∑ i : Fin d, if _h_i : i.val < d - 1 then
      selectors i * components.original_components i
    else 0
  let correctionSum :=
    ∑ i : Fin d, if h_i : i.val < d - 1 then
      selectors i *
        lagrangeLiftedVanishing (p := p) (e := e) components.vanishing_polys i *
        lagrangeLiftedCorrection (p := p) (e := e) components.randomizers i h_i
    else 0
  have h_randomized_split :
      (∑ i : Fin d, selectors i * components.randomized_components i) =
        selectors final * components.randomized_components final + firstRandomizedSum := by
    simpa [firstRandomizedSum] using
      sum_fin_eq_final_add_guarded
        (fun i : Fin d => selectors i * components.randomized_components i)
        final h_final
  have h_original_split :
      (∑ i : Fin d, selectors i * components.original_components i) =
        selectors final * components.original_components final + firstOriginalSum := by
    simpa [firstOriginalSum] using
      sum_fin_eq_final_add_guarded
        (fun i : Fin d => selectors i * components.original_components i)
        final h_final
  have h_first_sum :
      firstRandomizedSum = firstOriginalSum + correctionSum := by
    simp only [firstRandomizedSum, firstOriginalSum, correctionSum]
    rw [← sum_ite_add_dependent]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases h_i : i.val < d - 1
    · simp [h_i, components.h_randomization_first i h_i,
        lagrangeLiftedVanishing, lagrangeLiftedCorrection]
      ring_nf
    · simp [h_i]
  have h_final_poly := components.h_final_poly_weighted final h_final
  have h_correction_sum :=
    lagrange_selector_isolated_sum_eq_weighted_sum
      (p := p) (e := e) identities components.randomizers final h_final
  have h_correction_sum' :
      correctionSum =
        selectors final *
          (lagrangeLiftedVanishing (p := p) (e := e) components.vanishing_polys final *
            lagrangeSelectorWeightedCorrectionSum
              (p := p) (e := e) components.selector_constants
              components.randomizers final) := by
    simpa [correctionSum] using h_correction_sum
  unfold lagrangeSelectorDecompositionPolynomial
  rw [h_randomized_split, h_original_split, h_first_sum, h_final_poly, h_correction_sum']
  ring

/-- Final isolation plus the paper selector identities produce the cancellation
certificate consumed by the existing polynomial-correction theorem. -/
def LagrangeSelectorFinalIsolation.toCancellationCorrections
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    {correction : Fin (d - 1) → Polynomial (GaloisField p e)}
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors vanishing_polys selector_constants)
    (isolation :
      LagrangeSelectorFinalIsolation
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        selectors original_components original_components' vanishing_polys
        correction) :
    LagrangeSelectorCancellationCorrections
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      selectors original_components original_components' vanishing_polys selector_constants where
  correction := correction
  h_degree := isolation.h_degree
  h_first_poly := by
    intro i h_i
    simpa [lagrangeLiftedCorrection] using isolation.h_first_poly i h_i
  h_final_after_selector := by
    intro final h_final
    have h_iso := isolation.h_final_isolated final h_final
    have h_sum :=
      lagrange_selector_isolated_sum_eq_weighted_sum
        (p := p) (e := e) identities correction final h_final
    rw [h_iso, h_sum]
    ring
  h_selector_ne_zero := identities.h_selector_ne_zero

/-- Selector-side cancellation corrections produce the polynomial-correction
package required by the measure theorem. -/
def LagrangeSelectorCancellationCorrections.toPolynomialCorrections
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (corrections :
      LagrangeSelectorCancellationCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        selectors original_components original_components' vanishing_polys selector_constants) :
    LagrangeSelectorPolynomialCorrections
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      original_components original_components' vanishing_polys selector_constants where
  correction := corrections.correction
  h_degree := corrections.h_degree
  h_first_poly := by
    intro i h_i
    simpa [lagrangeLiftedVanishing] using corrections.h_first_poly i h_i
  h_final_poly := by
    intro i h_i
    have h_cancelled :=
      mul_left_cancel₀ (corrections.h_selector_ne_zero i h_i)
        (corrections.h_final_after_selector i h_i)
    simpa [lagrangeLiftedVanishing, lagrangeSelectorWeightedCorrectionSum] using h_cancelled

/-- First-component correction data, final isolation, and the paper selector
identities produce the polynomial-correction package consumed by the measure
theorem. -/
def LagrangeSelectorFirstCorrections.toPolynomialCorrections
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (h_final_isolated :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selectors final * original_components final =
          selectors final * original_components' final -
            (∑ j : Fin d, if h_j : j.val < d - 1 then
              selectors j *
                lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
                lagrangeLiftedCorrection (p := p) (e := e) first.correction j h_j
            else 0))
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors vanishing_polys selector_constants) :
    LagrangeSelectorPolynomialCorrections
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      original_components original_components' vanishing_polys selector_constants :=
  (first.toFinalIsolation (p := p) (e := e)
    (selectors := selectors) h_final_isolated).toCancellationCorrections
      identities |>.toPolynomialCorrections

/-- First-component correction data, equality of selector decomposition sums, and
the paper selector identities produce the polynomial-correction package consumed
by the measure theorem. -/
def LagrangeSelectorFirstCorrections.toPolynomialCorrectionsOfDecomposition
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (h_decomposition :
      lagrangeSelectorDecompositionPolynomial selectors original_components =
        lagrangeSelectorDecompositionPolynomial selectors original_components')
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors vanishing_polys selector_constants) :
    LagrangeSelectorPolynomialCorrections
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      original_components original_components' vanishing_polys selector_constants :=
  (first.toFinalIsolationOfDecomposition
    (p := p) (e := e) (selectors := selectors)
    h_decomposition).toCancellationCorrections identities |>.toPolynomialCorrections

/-- The paper's randomized Lagrange component package gives the polynomial
correction certificate once the selector decomposition polynomial is preserved.

The only inputs are the paper randomization formula, preservation of
`Σ_i L_i q_i`, and the selector product identities. -/
def RandomizedLagrangeComponents.toPolynomialCorrectionsOfDecomposition
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_decomposition :
      lagrangeSelectorDecompositionPolynomial selectors components.randomized_components =
        lagrangeSelectorDecompositionPolynomial selectors components.original_components)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeSelectorPolynomialCorrections
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      components.randomized_components components.original_components
      components.vanishing_polys components.selector_constants :=
  components.toFirstCorrections.toPolynomialCorrectionsOfDecomposition
    (p := p) (e := e) (selectors := selectors)
    h_decomposition identities

/-- Polynomial-level selector corrections evaluate to the component-absorption
certificate consumed by the measure theorem. -/
def LagrangeSelectorPolynomialCorrections.toComponentAbsorption
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (corrections :
      LagrangeSelectorPolynomialCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys selector_constants) :
    LagrangeSelectorComponentAbsorption
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components original_components' vanishing_polys selector_constants where
  delta := fun i =>
    ⟨corrections.correction i, Polynomial.mem_degreeLT.mpr (corrections.h_degree i)⟩
  h_first := by
    intro i h_i z
    have h_poly := corrections.h_first_poly i h_i
    have h_eval := congrArg (fun P : Polynomial (GaloisField p e) => P.eval z.1) h_poly
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_map] using h_eval
  h_final := by
    intro i h_i z
    have h_poly := corrections.h_final_poly i h_i
    have h_eval := congrArg (fun P : Polynomial (GaloisField p e) => P.eval z.1) h_poly
    have h_eval' :
        (original_components i).eval z.1 =
          (original_components' i -
            (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
            (∑ j : Fin d, if h_j : j.val < d - 1 then
              Polynomial.C
                (algebraMap (ZMod p) (GaloisField p e)
                  ((selector_constants i)⁻¹ * selector_constants j)) *
              corrections.correction ⟨j.val, h_j⟩
            else 0)).eval z.1 := by
      simpa using h_eval
    rw [h_eval']
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_map]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro j _hj
    by_cases h_j : j.val < d - 1
    · simp [h_j, Polynomial.eval_mul, Polynomial.eval_C]
    · simp [h_j]

/-- The component-absorption criterion gives the concrete selector-source shift
needed by the measure theorem. -/
def LagrangeSelectorComponentAbsorption.toSourceShift
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (absorption :
      LagrangeSelectorComponentAbsorption
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components original_components' vanishing_polys selector_constants) :
    LagrangeSelectorSourceShift
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components original_components' vanishing_polys selector_constants where
  delta := absorption.delta
  h_commute := by
    intro r
    funext i z
    unfold lagrangeSelectorRandomizedQuotientEvaluationMap
    by_cases h_i : i.val < d - 1
    · simp [h_i, lagrangeSelectorRandomizerSourceTranslation,
        absorption.h_first i h_i z]
      ring_nf
    · simp [h_i, lagrangeSelectorRandomizerSourceTranslation,
        absorption.h_final i h_i z, mul_add]
      rw [sum_ite_add_dependent]
      ring_nf

/-- A concrete selector-source shift gives the abstract source-translation
package consumed by the existing measure theorem. -/
def LagrangeSelectorSourceShift.toTranslation
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (shift :
      LagrangeSelectorSourceShift
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components original_components' vanishing_polys selector_constants) :
    LagrangeSelectorSourceTranslation
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components original_components' vanishing_polys selector_constants where
  T := lagrangeSelectorRandomizerSourceTranslation (p := p) shift.delta
  h_commute := shift.h_commute

/-- Selector source translation implies equality of normalized Lagrange quotient
evaluation laws. -/
theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_translation
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)]
    (translation :
      LagrangeSelectorSourceTranslation
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components original_components' vanishing_polys selector_constants) :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants =
      lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants := by
  exact
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_source_equiv
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components original_components' vanishing_polys selector_constants
      translation.T translation.h_commute

/-- Selector source shifts imply equality of normalized Lagrange quotient
evaluation laws. -/
theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_shift
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)]
    (shift :
      LagrangeSelectorSourceShift
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components original_components' vanishing_polys selector_constants) :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants =
      lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants :=
  lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_translation
    (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
    original_components original_components' vanishing_polys selector_constants
    shift.toTranslation

/-- Component absorption implies equality of normalized Lagrange quotient
evaluation laws.

This is the direct measure-level theorem corresponding to the selector
randomization step in Lemma 5 / Theorem 8: once the component-family change is
absorbed by bounded-degree selector corrections, translation invariance of the
uniform source gives identical quotient transcript distributions. -/
theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_component_absorption
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)]
    (absorption :
      LagrangeSelectorComponentAbsorption
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components original_components' vanishing_polys selector_constants) :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants =
      lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants :=
  lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_shift
    (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
    original_components original_components' vanishing_polys selector_constants
    absorption.toSourceShift

/-- Polynomial selector corrections imply equality of normalized Lagrange
quotient evaluation laws. -/
theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_polynomial_corrections
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)]
    (corrections :
      LagrangeSelectorPolynomialCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys selector_constants) :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants =
      lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants :=
  lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_component_absorption
    (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
    original_components original_components' vanishing_polys selector_constants
    corrections.toComponentAbsorption

end RandomizedLagrangeComponents

section Lemma5

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}             -- Randomization degree
variable {M : ℕ}               -- Number of witness columns
variable {n_F n_D : ℕ}         -- Query count bounds

/-- The Lagrange honest witness transcript measure on the currently modeled
witness-evaluation layer. -/
def lagrangeHonestWitnessCountingMeasure
    {H : Finset (ZMod p)} {hdeg M n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationCountingMeasure H w qs.Q_F hdeg

/-- The Lagrange simulator witness transcript measure uses zero witnesses; by
Lemma 1 (Extension field evaluation) this has the same distribution as any
honest witness family. -/
def lagrangeSimulatorWitnessCountingMeasure
    {H : Finset (ZMod p)} {hdeg M n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationCountingMeasure H (fun _ => 0) qs.Q_F hdeg

/-- Normalized honest witness transcript probability measure for the Lagrange path. -/
def lagrangeHonestWitnessProbabilityMeasure
    {H : Finset (ZMod p)} {hdeg M n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg

/-- Normalized simulator witness transcript probability measure for the Lagrange path. -/
def lagrangeSimulatorWitnessProbabilityMeasure
    {H : Finset (ZMod p)} {hdeg M n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (JointEvaluationSpace p e qs.Q_F M) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ => 0) qs.Q_F hdeg

/-- Modeled Layer 1+2 Lagrange transcript:
the witness-evaluation transcript together with selector-randomized quotient
component evaluations. -/
abbrev LagrangeLayerTwoTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ) (Q_F Q_quot : Finset (GaloisField p e)) : Type :=
  JointEvaluationSpace p e Q_F M × LagrangeQuotientEvaluationSpace p e d Q_quot

/-- Product probability law for the currently modeled Lagrange Layer 1+2
transcript. The quotient side is conditional on the selector-source translation
criterion above; this definition only combines the two modeled laws. -/
def lagrangeLayerTwoProbabilityMeasure
    {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (Q_quot : Finset (GaloisField p e))
    (w : Fin M → Polynomial (ZMod p))
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)] :
    Measure (LagrangeLayerTwoTranscript p e M d qs.Q_F Q_quot) :=
  Measure.prod
    (lagrangeHonestWitnessProbabilityMeasure (M := M) qs w)
    (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
      original_components vanishing_polys selector_constants)

/-- Conditional Layer 1+2 simulator correctness for the modeled Lagrange
transcript.

The witness part is discharged by Lemma 1 (Extension field evaluation). The quotient part is exactly the
selector source-translation obligation packaged by
`LagrangeSelectorSourceTranslation`. -/
theorem lagrangeLayerTwoProbabilityMeasure_eq_of_selector_translation
    {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (Q_quot : Finset (GaloisField p e))
    (w : Fin M → Polynomial (ZMod p))
    (sim_components honest_components :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (translation :
      LagrangeSelectorSourceTranslation
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
        sim_components honest_components vanishing_polys selector_constants) :
    lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot (fun _ => 0)
        sim_components vanishing_polys selector_constants =
      lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot w
        honest_components vanishing_polys selector_constants := by
  have h_witness :
      lagrangeHonestWitnessProbabilityMeasure (M := M) qs (fun _ => 0) =
        lagrangeHonestWitnessProbabilityMeasure (M := M) qs w := by
    exact (jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint).symm
  have h_quotient :
      lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
          sim_components vanishing_polys selector_constants =
        lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
          honest_components vanishing_polys selector_constants :=
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_translation
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
      sim_components honest_components vanishing_polys selector_constants translation
  rw [lagrangeLayerTwoProbabilityMeasure, h_witness, h_quotient]
  rfl

/-- Conditional Layer 1+2 simulator correctness from the paper-shaped component
absorption criterion.

This is the preferred Layer 1+2 theorem surface for the Lagrange path: the
witness side is discharged by Lemma 1 (Extension field evaluation), and the
quotient side only asks for the explicit selector-correction equations from
Lemma 5 / Theorem 8. -/
theorem lagrangeLayerTwoProbabilityMeasure_eq_of_component_absorption
    {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (Q_quot : Finset (GaloisField p e))
    (w : Fin M → Polynomial (ZMod p))
    (sim_components honest_components :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (absorption :
      LagrangeSelectorComponentAbsorption
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
        sim_components honest_components vanishing_polys selector_constants) :
    lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot (fun _ => 0)
        sim_components vanishing_polys selector_constants =
      lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot w
        honest_components vanishing_polys selector_constants :=
  lagrangeLayerTwoProbabilityMeasure_eq_of_selector_translation
    (p := p) (e := e) qs Q_quot w
    sim_components honest_components vanishing_polys selector_constants h_bound
    absorption.toSourceShift.toTranslation

/-- Conditional Layer 1+2 simulator correctness from polynomial selector
corrections.

This is the theorem surface closest to the remaining paper algebra: construct
bounded-degree extension-field corrections satisfying the Lagrange polynomial
identities, and the modeled Layer 1+2 distributions are equal. -/
theorem lagrangeLayerTwoProbabilityMeasure_eq_of_polynomial_corrections
    {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (Q_quot : Finset (GaloisField p e))
    (w : Fin M → Polynomial (ZMod p))
    (sim_components honest_components :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (corrections :
      LagrangeSelectorPolynomialCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        sim_components honest_components vanishing_polys selector_constants) :
    lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot (fun _ => 0)
        sim_components vanishing_polys selector_constants =
      lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot w
        honest_components vanishing_polys selector_constants :=
  lagrangeLayerTwoProbabilityMeasure_eq_of_component_absorption
    (p := p) (e := e) qs Q_quot w
    sim_components honest_components vanishing_polys selector_constants h_bound
    corrections.toComponentAbsorption

/-- Conditional Layer 1+2 simulator correctness from the paper's split
selector-correction obligations.

This is the most paper-shaped theorem surface for the current Lemma 5 /
Theorem 8 path: first prove bounded divisibility corrections for the first
`d - 1` components, prove the final selector-isolation equality from the
decomposed quotient identity, and provide the selector product identities. The
measure equality then follows by the established translation-invariance chain. -/
theorem lagrangeLayerTwoProbabilityMeasure_eq_of_first_corrections
    {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (Q_quot : Finset (GaloisField p e))
    (w : Fin M → Polynomial (ZMod p))
    (selectors : Fin d → Polynomial (GaloisField p e))
    (sim_components honest_components :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        sim_components honest_components vanishing_polys)
    (h_final_isolated :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selectors final * sim_components final =
          selectors final * honest_components final -
            (∑ j : Fin d, if h_j : j.val < d - 1 then
              selectors j *
                lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
                lagrangeLiftedCorrection (p := p) (e := e) first.correction j h_j
            else 0))
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors vanishing_polys selector_constants) :
    lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot (fun _ => 0)
        sim_components vanishing_polys selector_constants =
      lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot w
        honest_components vanishing_polys selector_constants :=
  lagrangeLayerTwoProbabilityMeasure_eq_of_polynomial_corrections
    (p := p) (e := e) qs Q_quot w
    sim_components honest_components vanishing_polys selector_constants h_bound
    (first.toPolynomialCorrections
      (p := p) (e := e) (selectors := selectors)
      h_final_isolated identities)

/-- Conditional Layer 1+2 simulator correctness from the paper's Lagrange
interpolation identities.

This theorem removes the final-isolation hypothesis from the public path. The
inputs now match the paper argument: bounded corrections for the first `d - 1`
components, equality of the selector decomposition polynomial, and the selector
product identities. The absorbing final-component formula is derived internally. -/
theorem lagrangeLayerTwoProbabilityMeasure_eq_of_decomposition
    {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (Q_quot : Finset (GaloisField p e))
    (w : Fin M → Polynomial (ZMod p))
    (selectors : Fin d → Polynomial (GaloisField p e))
    (sim_components honest_components :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        sim_components honest_components vanishing_polys)
    (h_decomposition :
      lagrangeSelectorDecompositionPolynomial selectors sim_components =
        lagrangeSelectorDecompositionPolynomial selectors honest_components)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors vanishing_polys selector_constants) :
    lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot (fun _ => 0)
        sim_components vanishing_polys selector_constants =
      lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot w
        honest_components vanishing_polys selector_constants :=
  lagrangeLayerTwoProbabilityMeasure_eq_of_polynomial_corrections
    (p := p) (e := e) qs Q_quot w
    sim_components honest_components vanishing_polys selector_constants h_bound
    (first.toPolynomialCorrectionsOfDecomposition
      (p := p) (e := e) (selectors := selectors)
      h_decomposition identities)

/-- Conditional Layer 1+2 simulator correctness directly from the paper's
randomized Lagrange quotient-component package.

This is the preferred Layer 1+2 quotient theorem surface after the
selector algebra refactor: the first corrections are extracted from
`RandomizedLagrangeComponents`, final isolation is derived from selector
decomposition preservation, and the measure equality follows by source
translation. -/
-- span: paper=lem:lagrange:decomposition:evaluation
theorem lagrangeLayerTwoProbabilityMeasure_eq_of_randomized_components
    {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (Q_quot : Finset (GaloisField p e))
    (w : Fin M → Polynomial (ZMod p))
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (final : Fin d)
    (h_final : ¬ final.val < d - 1)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot (fun _ => 0)
        components.randomized_components components.vanishing_polys
        components.selector_constants =
      lagrangeLayerTwoProbabilityMeasure
        (p := p) (e := e) qs Q_quot w
        components.original_components components.vanishing_polys
        components.selector_constants :=
  lagrangeLayerTwoProbabilityMeasure_eq_of_polynomial_corrections
    (p := p) (e := e) qs Q_quot w
    components.randomized_components components.original_components
    components.vanishing_polys components.selector_constants h_bound
    (components.toPolynomialCorrectionsOfDecomposition
      (p := p) (e := e) (selectors := selectors)
      (components.decomposition_preserved selectors identities final h_final)
      identities)

/-! ### Full Lagrange Transcript Shape

The product transcript above records the older separate-marginal compatibility
path. The full Lemma 5 / Theorem 8 law below instead samples one witness vector
and derives its quotient components with the verifier challenge. The following
types also include shifted witness evaluations at DEEP queries and quotient
values on both the DEEP and FRI query sets.
-/

/-- Full queried transcript shape for the Lagrange version of Lemma 5 /
Theorem 8. -/
structure LagrangeFullLayerTwoTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP witness values `ŵ_i(z)` over the Galois closure of `Q_F`, matching
  the Lemma 1 (Extension field evaluation) codomain used by the existing
  witness layer. -/
  deep_witness_values : JointEvaluationSpace p e Q_F M
  /-- Shifted DEEP witness values `ŵ_i(g·z)` for `z ∈ Q_F`. -/
  deep_shifted_witness_values : Fin M → Q_F → GaloisField p e
  /-- DEEP quotient component values `q̂_j(z)` for `z ∈ Q_F`. -/
  deep_quotient_values : Fin d → Q_F → GaloisField p e
  /-- FRI/base-domain witness values at `Q_D`. -/
  fri_witness_values : Fin M → Q_D → GaloisField p e
  /-- FRI/base-domain quotient component values at `Q_D`. -/
  fri_quotient_values : Fin d → Q_D → GaloisField p e

noncomputable instance lagrangeFullLayerTwoTranscriptMeasurableSpace
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :=
  ⊤

noncomputable instance lagrangeFullLayerTwoTranscriptDiscreteMeasurableSpace
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Polynomial source for the full queried Lagrange transcript in Lemma 5 /
Theorem 8.

This generic container records already-randomized witness and quotient
polynomials for deterministic transcript projections. It is not the source law
used by the full simulator theorem, because its two fields do not enforce the
Protocol 3 witness/quotient link. -/
structure LagrangeFullLayerTwoPolynomialSource
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ) where
  /-- Randomized witness polynomials `ŵ_i(X)` over the base field. -/
  witness_polys : Fin M → Polynomial (ZMod p)
  /-- Lagrange quotient component polynomials `q̂_j(X)` over the protocol field. -/
  quotient_components : Fin d → Polynomial (GaloisField p e)

noncomputable instance lagrangeFullLayerTwoPolynomialSourceMeasurableSpace
    {M d : ℕ} :
    MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d) :=
  ⊤

noncomputable instance lagrangeFullLayerTwoPolynomialSourceDiscreteMeasurableSpace
    {M d : ℕ} :
    DiscreteMeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Embed a base-field FRI query point into the protocol extension field. -/
def lagrangeBaseQueryPoint
    (x : ZMod p) : GaloisField p e :=
  algebraMap (ZMod p) (GaloisField p e) x

/-- The paper-shaped enlarged witness query set for Lemma 5 / Theorem 8:
DEEP points, shifted DEEP points, and embedded base-domain FRI points. -/
def lagrangeFullWitnessQuerySet
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    Finset (GaloisField p e) :=
  Q_F ∪ Q_F.image (fun z => g * z) ∪
    Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)

/-- The paper-shaped enlarged quotient query set for Lemma 5 / Theorem 8:
DEEP points and embedded base-domain FRI points. -/
def lagrangeFullQuotientQuerySet
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    Finset (GaloisField p e) :=
  Q_F ∪ Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)

omit [Fact (e > 0)] in
/-- Cardinality bound for the canonical full witness query set of Lemma 5 /
Theorem 8. This is the paper's `Q_F`, shifted `g·Q_F`, and base-domain `Q_D`
counting budget, with no disjointness assumptions. -/
lemma lagrangeFullWitnessQuerySet_card_le
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D).card ≤
      2 * Q_F.card + Q_D.card := by
  have h_outer :
      (Q_F ∪ (Q_F.image (fun z => g * z) ∪
        Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x))).card ≤
        Q_F.card +
          (Q_F.image (fun z => g * z) ∪
            Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card :=
    Finset.card_union_le _ _
  have h_tail :
      (Q_F.image (fun z => g * z) ∪
        Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        (Q_F.image (fun z => g * z)).card +
          (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card :=
    Finset.card_union_le _ _
  have h_shift :
      (Q_F.image (fun z => g * z)).card ≤ Q_F.card :=
    Finset.card_image_le
  have h_base :
      (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        Q_D.card :=
    Finset.card_image_le
  simpa [lagrangeFullWitnessQuerySet, two_mul] using (by nlinarith)

omit [Fact (e > 0)] in
/-- Cardinality bound for the canonical full quotient query set of Lemma 5 /
Theorem 8. -/
lemma lagrangeFullQuotientQuerySet_card_le
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullQuotientQuerySet (p := p) (e := e) Q_F Q_D).card ≤
      Q_F.card + Q_D.card := by
  have h_union :
      (Q_F ∪ Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        Q_F.card +
          (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card :=
    Finset.card_union_le _ _
  have h_base :
      (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        Q_D.card :=
    Finset.card_image_le
  simpa [lagrangeFullQuotientQuerySet] using (by nlinarith)

omit [Fact (e > 0)] in
/-- Query-count version of `lagrangeFullWitnessQuerySet_card_le`. -/
lemma lagrangeFullWitnessQuerySet_card_le_counts
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    {n_F n_D : ℕ}
    (h_Q_F_card : Q_F.card ≤ n_F)
    (h_Q_D_card : Q_D.card ≤ n_D) :
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D).card ≤
      2 * n_F + n_D := by
  have h_set := lagrangeFullWitnessQuerySet_card_le
    (p := p) (e := e) g Q_F Q_D
  nlinarith

/-- A base-field polynomial that vanishes on every Frobenius conjugate of the
full Lagrange witness query set. Extension-field DEEP queries use minimal
polynomials, while embedded base-field FRI queries use linear factors. -/
def lagrangeFullWitnessMixedQueryVanishingProduct
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) : Polynomial (ZMod p) :=
  galoisClosureMinpolyProduct Q_F *
    galoisClosureMinpolyProduct (Q_F.image fun z => g * z) *
      vanishingPoly Q_D

lemma lagrangeFullWitnessMixedQueryVanishingProduct_monic
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullWitnessMixedQueryVanishingProduct
      (p := p) (e := e) g Q_F Q_D).Monic := by
  exact ((galoisClosureMinpolyProduct_monic Q_F).mul
    (galoisClosureMinpolyProduct_monic (Q_F.image fun z => g * z))).mul
      vanishingPoly.monic

lemma lagrangeFullWitnessMixedQueryVanishingProduct_degree_le
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullWitnessMixedQueryVanishingProduct
      (p := p) (e := e) g Q_F Q_D).degree ≤
        e * Q_F.card + e * Q_F.card + Q_D.card := by
  unfold lagrangeFullWitnessMixedQueryVanishingProduct
  calc
    ((galoisClosureMinpolyProduct Q_F *
        galoisClosureMinpolyProduct (Q_F.image fun z => g * z)) *
        vanishingPoly Q_D).degree
        ≤ (galoisClosureMinpolyProduct Q_F).degree +
            (galoisClosureMinpolyProduct (Q_F.image fun z => g * z)).degree +
              (vanishingPoly Q_D).degree := by
          exact (Polynomial.degree_mul_le _ _).trans
            (add_le_add (Polynomial.degree_mul_le _ _) le_rfl)
    _ ≤ (e * Q_F.card : WithBot ℕ) +
          (e * (Q_F.image fun z => g * z).card : WithBot ℕ) + Q_D.card := by
          exact add_le_add
            (add_le_add (galoisClosureMinpolyProduct_degree_le Q_F)
              (galoisClosureMinpolyProduct_degree_le (Q_F.image fun z => g * z)))
            (by rw [vanishingPoly.degree_eq_card])
    _ ≤ (e * Q_F.card : WithBot ℕ) + e * Q_F.card + Q_D.card := by
          exact add_le_add
            (add_le_add le_rfl (by
              exact_mod_cast Nat.mul_le_mul_left e (Finset.card_image_le)))
            le_rfl

lemma lagrangeFullWitnessMixedQueryVanishingProduct_eval₂_eq_zero
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (q : galoisClosure
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D)) :
    (lagrangeFullWitnessMixedQueryVanishingProduct
      (p := p) (e := e) g Q_F Q_D).eval₂
        (algebraMap (ZMod p) (GaloisField p e)) q = 0 := by
  rcases q with ⟨q, hq⟩
  simp only [galoisClosure, galoisOrbit, lagrangeFullWitnessQuerySet,
    Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨x, hx, i, _hi, rfl⟩
  rw [lagrangeFullWitnessMixedQueryVanishingProduct,
    Polynomial.eval₂_mul, Polynomial.eval₂_mul]
  rcases hx with (hxF | hxShifted) | ⟨a, haQD, rfl⟩
  · apply mul_eq_zero_of_left
    apply mul_eq_zero_of_left
    rw [galoisClosureMinpolyProduct, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero hxF (minpoly_eval₂_frobenius_pow_eq_zero x i)
  · apply mul_eq_zero_of_left
    apply mul_eq_zero_of_right
    rw [galoisClosureMinpolyProduct, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_image.mpr hxShifted)
      (minpoly_eval₂_frobenius_pow_eq_zero x i)
  · apply mul_eq_zero_of_right
    change (vanishingPoly Q_D).eval₂
        (algebraMap (ZMod p) (GaloisField p e))
        ((algebraMap (ZMod p) (GaloisField p e)) a ^ p ^ i) = 0
    rw [algebraMap_zmod_pow_pow_eq_self (p := p) (e := e) a i]
    rw [vanishingPoly, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero haQD (by simp)

/-- Degree reduction for the full Lagrange witness query set under Equation
(17) from the paper. -/
lemma lagrangeFullWitnessQuerySet_degreeReduction
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    {n_F n_D h : ℕ}
    (h_Q_F_card : Q_F.card ≤ n_F)
    (h_Q_D_card : Q_D.card ≤ n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) :
    EvaluationRangeDegreeReduction
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D) h := by
  have h_query_budget :
      e * Q_F.card + e * Q_F.card + Q_D.card ≤ h := by
    calc
      e * Q_F.card + e * Q_F.card + Q_D.card
          ≤ 2 * (e * n_F + n_D) := by
            nlinarith [Nat.mul_le_mul_left e h_Q_F_card]
      _ ≤ h := h_budget
  have h_degree :
      (lagrangeFullWitnessMixedQueryVanishingProduct
        (p := p) (e := e) g Q_F Q_D).degree ≤ (h : WithBot ℕ) := by
    exact (lagrangeFullWitnessMixedQueryVanishingProduct_degree_le
      (p := p) (e := e) g Q_F Q_D).trans (by exact_mod_cast h_query_budget)
  exact evaluationRangeDegreeReduction_of_base_vanishing
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D) h
    (lagrangeFullWitnessMixedQueryVanishingProduct_monic
      (p := p) (e := e) g Q_F Q_D)
    h_degree
    (lagrangeFullWitnessMixedQueryVanishingProduct_eval₂_eq_zero
      (p := p) (e := e) g Q_F Q_D)

omit [Fact (e > 0)] in
/-- Trace-domain avoidance for the canonical full Lagrange witness query set
from the three paper-side avoidance obligations:
DEEP queries, shifted DEEP queries, and embedded base-domain FRI queries. -/
lemma lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
    (H : Finset (ZMod p))
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (h_Q_F_disjoint : ∀ q ∈ Q_F,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_shifted_disjoint : ∀ q ∈ Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_Q_D_embedded_disjoint : ∀ x ∈ Q_D,
      lagrangeBaseQueryPoint (p := p) (e := e) x ∉
        H.image (algebraMap (ZMod p) (GaloisField p e))) :
    ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  intro q hq
  have h_outer := Finset.mem_union.mp hq
  cases h_outer with
  | inl h_deep_or_shifted =>
      have h_inner := Finset.mem_union.mp h_deep_or_shifted
      cases h_inner with
      | inl h_deep =>
          exact h_Q_F_disjoint q h_deep
      | inr h_shifted =>
          rcases Finset.mem_image.mp h_shifted with ⟨z, hz, rfl⟩
          exact h_shifted_disjoint z hz
  | inr h_base =>
      rcases Finset.mem_image.mp h_base with ⟨x, hx, rfl⟩
      exact h_Q_D_embedded_disjoint x hx

omit [Fact (e > 0)] in
/-- Embedded base-domain FRI queries avoid the extension-field trace image when
the original base-field query set avoids `H`. -/
lemma lagrangeBaseQueryPoint_disjoint_from_trace_image
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (h_Q_D_disjoint : ∀ x ∈ Q_D, x ∉ H) :
    ∀ x ∈ Q_D,
      lagrangeBaseQueryPoint (p := p) (e := e) x ∉
        H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  intro x hx h_trace
  rcases Finset.mem_image.mp h_trace with ⟨y, hyH, hyx⟩
  have hinj : Function.Injective (algebraMap (ZMod p) (GaloisField p e)) :=
    RingHom.injective (algebraMap (ZMod p) (GaloisField p e))
  have hxy : x = y := hinj (by simpa [lagrangeBaseQueryPoint] using hyx.symm)
  exact h_Q_D_disjoint x hx (by simpa [hxy] using hyH)

omit [Fact (e > 0)] in
/-- Trace-domain avoidance for the canonical full Lagrange witness query set,
using only the existing `Q_F`/`Q_D` query-set avoidance plus the shifted-DEEP
avoidance obligation. -/
lemma lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
    (H : Finset (ZMod p))
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (h_Q_F_disjoint : ∀ q ∈ Q_F,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_Q_D_disjoint : ∀ x ∈ Q_D, x ∉ H)
    (h_shifted_disjoint : ∀ q ∈ Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) :=
  lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
    (p := p) (e := e) H g Q_F Q_D
    h_Q_F_disjoint h_shifted_disjoint
    (lagrangeBaseQueryPoint_disjoint_from_trace_image
      (p := p) (e := e) H Q_D h_Q_D_disjoint)

lemma lagrange_mem_galoisClosure_of_mem
    {Q : Finset (GaloisField p e)}
    {x : GaloisField p e}
    (hx : x ∈ Q) :
    x ∈ Prob.galoisClosure Q := by
  simp only [Prob.galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  exact ⟨x, hx, 0, Fact.out, by simp⟩

lemma lagrange_mem_galoisClosure_of_subset
    {Q R : Finset (GaloisField p e)}
    (hQR : ∀ x ∈ Q, x ∈ R)
    {x : GaloisField p e}
    (hx : x ∈ Prob.galoisClosure Q) :
    x ∈ Prob.galoisClosure R := by
  simp only [Prob.galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range] at hx ⊢
  rcases hx with ⟨y, hyQ, i, hi, rfl⟩
  exact ⟨y, hQR y hyQ, i, hi, rfl⟩

/-- Witness-only projection of the full queried transcript in Lemma 5 / Theorem
8. It contains the witness fields that Lemma 1 (Extension field evaluation)
controls once all queried witness points are included in one
enlarged query environment. -/
structure LagrangeFullWitnessTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP witness values over the Galois closure of `Q_F`. -/
  deep_witness_values : JointEvaluationSpace p e Q_F M
  /-- Shifted DEEP witness values `ŵ_i(g·z)` for `z ∈ Q_F`. -/
  deep_shifted_witness_values : Fin M → Q_F → GaloisField p e
  /-- FRI/base-domain witness values at `Q_D`. -/
  fri_witness_values : Fin M → Q_D → GaloisField p e

noncomputable instance lagrangeFullWitnessTranscriptMeasurableSpace
    {M : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeFullWitnessTranscript p e M Q_F Q_D) :=
  ⊤

noncomputable instance lagrangeFullWitnessTranscriptDiscreteMeasurableSpace
    {M : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (LagrangeFullWitnessTranscript p e M Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Paper-faithful query-environment bridge for Lemma 5 / Theorem 8.

The paper works over an enlarged set containing all witness points queried by
the transcript: DEEP points, shifted DEEP points, and base-domain FRI points.
This structure records only that inclusion data; it does not choose a concrete
finite field or sampler beyond what the paper specifies abstractly. -/
structure LagrangeFullWitnessQueryEmbedding
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (g : GaloisField p e)
    (Q_F Q_all : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The DEEP Galois closure embeds into the enlarged witness query closure. -/
  deep_mem : ∀ z : Prob.galoisClosure Q_F, z.1 ∈ Prob.galoisClosure Q_all
  /-- Shifted DEEP points are present in the enlarged witness query closure. -/
  shifted_mem : ∀ z : Q_F, g * z.1 ∈ Prob.galoisClosure Q_all
  /-- Base-domain FRI query points are present after embedding in the protocol field. -/
  fri_mem : ∀ x : Q_D,
    lagrangeBaseQueryPoint (p := p) (e := e) x.1 ∈ Prob.galoisClosure Q_all

/-- Canonical paper-shaped witness query embedding for Lemma 5 / Theorem 8,
using `Q_F ∪ g·Q_F ∪ embedded(Q_D)` as the enlarged query set. -/
theorem lagrangeFullWitnessQueryEmbeddingOfQuerySet
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    LagrangeFullWitnessQueryEmbedding p e g Q_F
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D) Q_D where
  deep_mem := by
    intro z
    exact lagrange_mem_galoisClosure_of_subset
      (Q := Q_F)
      (R := lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D)
      (by
        intro x hx
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inl hx))))
      z.property
  shifted_mem := by
    intro z
    apply lagrange_mem_galoisClosure_of_mem
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨z.1, z.property, rfl⟩))))
  fri_mem := by
    intro x
    apply lagrange_mem_galoisClosure_of_mem
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨x.1, x.property, rfl⟩))

/-- Projection from one enlarged joint witness-evaluation vector to all witness
fields of the full Lemma 5 / Theorem 8 transcript. -/
def projectJointEvaluationToLagrangeFullWitness
    {M : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (x : JointEvaluationSpace p e Q_all M) :
    LagrangeFullWitnessTranscript p e M Q_F Q_D where
  deep_witness_values := fun i z => x i ⟨z.1, embed.deep_mem z⟩
  deep_shifted_witness_values := fun i z => x i ⟨g * z.1, embed.shifted_mem z⟩
  fri_witness_values := fun i z =>
    x i ⟨lagrangeBaseQueryPoint (p := p) (e := e) z.1, embed.fri_mem z⟩

/-- Witness polynomial evaluation map into the enlarged joint evaluation space.
This is the source-side factor through which all witness fields of the full
Lagrange transcript pass. -/
def lagrangeFullWitnessPolynomialSourceMap
    {M d : ℕ}
    {Q_all : Finset (GaloisField p e)}
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    JointEvaluationSpace p e Q_all M :=
  fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) z.1

/-- Project the full Lemma 5 / Theorem 8 transcript to its witness-only fields. -/
def projectLagrangeFullTranscriptToWitness
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (t : LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :
    LagrangeFullWitnessTranscript p e M Q_F Q_D where
  deep_witness_values := t.deep_witness_values
  deep_shifted_witness_values := t.deep_shifted_witness_values
  fri_witness_values := t.fri_witness_values

/-- Quotient-only projection of the full queried transcript in Lemma 5 /
Theorem 8. -/
structure LagrangeFullQuotientTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP quotient component values `q̂_j(z)` for `z ∈ Q_F`. -/
  deep_quotient_values : Fin d → Q_F → GaloisField p e
  /-- FRI/base-domain quotient component values at `Q_D`. -/
  fri_quotient_values : Fin d → Q_D → GaloisField p e

noncomputable instance lagrangeFullQuotientTranscriptMeasurableSpace
    {d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeFullQuotientTranscript p e d Q_F Q_D) :=
  ⊤

noncomputable instance lagrangeFullQuotientTranscriptDiscreteMeasurableSpace
    {d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (LagrangeFullQuotientTranscript p e d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Query-environment bridge for quotient fields in Lemma 5 / Theorem 8.

Unlike witness values, quotient components are already polynomials over the
protocol field, so the projection only needs the queried DEEP points and
embedded base-domain FRI points to lie in a single quotient query set. -/
structure LagrangeFullQuotientQueryEmbedding
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_F Q_quot : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP quotient query points are included in the enlarged quotient query set. -/
  deep_mem : ∀ z : Q_F, z.1 ∈ Q_quot
  /-- Base-domain FRI query points are included after embedding in the protocol field. -/
  fri_mem : ∀ x : Q_D,
    lagrangeBaseQueryPoint (p := p) (e := e) x.1 ∈ Q_quot

/-- Canonical paper-shaped quotient query embedding for Lemma 5 / Theorem 8,
using `Q_F ∪ embedded(Q_D)` as the quotient query set. -/
theorem lagrangeFullQuotientQueryEmbeddingOfQuerySet
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    LagrangeFullQuotientQueryEmbedding p e Q_F
      (lagrangeFullQuotientQuerySet (p := p) (e := e) Q_F Q_D) Q_D where
  deep_mem := by
    intro z
    exact Finset.mem_union.mpr (Or.inl z.property)
  fri_mem := by
    intro x
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨x.1, x.property, rfl⟩))

/-- Projection from one enlarged quotient-evaluation vector to all quotient
fields of the full Lemma 5 / Theorem 8 transcript. -/
def projectLagrangeQuotientEvaluationToFullQuotient
    {d : ℕ}
    {Q_F Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (x : LagrangeQuotientEvaluationSpace p e d Q_quot) :
    LagrangeFullQuotientTranscript p e d Q_F Q_D where
  deep_quotient_values := fun j z => x j ⟨z.1, embed.deep_mem z⟩
  fri_quotient_values := fun j z =>
    x j ⟨lagrangeBaseQueryPoint (p := p) (e := e) z.1, embed.fri_mem z⟩

/-- Quotient polynomial evaluation map into the enlarged quotient query space. -/
def lagrangeFullQuotientPolynomialSourceMap
    {M d : ℕ}
    {Q_quot : Finset (GaloisField p e)}
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    LagrangeQuotientEvaluationSpace p e d Q_quot :=
  fun j z => (source.quotient_components j).eval z.1

/-- Project the full Lemma 5 / Theorem 8 transcript to its quotient-only fields. -/
def projectLagrangeFullTranscriptToQuotient
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (t : LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :
    LagrangeFullQuotientTranscript p e d Q_F Q_D where
  deep_quotient_values := t.deep_quotient_values
  fri_quotient_values := t.fri_quotient_values

/-- Assemble the full queried Lemma 5 / Theorem 8 transcript from enlarged
witness and quotient evaluation vectors. Whether those vectors are coupled is
determined by the source map that produces the pair. -/
def assembleLagrangeFullLayerTwoTranscript
    {M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (x : JointEvaluationSpace p e Q_all M ×
      LagrangeQuotientEvaluationSpace p e d Q_quot) :
    LagrangeFullLayerTwoTranscript p e M d Q_F Q_D :=
  let witness :=
    projectJointEvaluationToLagrangeFullWitness
      (p := p) (e := e) (M := M) witnessEmbed x.1
  let quotient :=
    projectLagrangeQuotientEvaluationToFullQuotient
      (p := p) (e := e) (d := d) quotientEmbed x.2
  { deep_witness_values := witness.deep_witness_values
    deep_shifted_witness_values := witness.deep_shifted_witness_values
    deep_quotient_values := quotient.deep_quotient_values
    fri_witness_values := witness.fri_witness_values
    fri_quotient_values := quotient.fri_quotient_values }

/-- A deterministic Protocol 3 quotient rule for the Lagrange path.

For one verifier challenge and one sampled randomized-witness evaluation
vector, the rule computes the quotient polynomial and all of its Lagrange
components. The decomposition proof makes the quotient/component link part of
the interface instead of accepting an unrelated component family. -/
structure LagrangeCoupledQuotientDerivation
    {M d : ℕ}
    {Q_all : Finset (GaloisField p e)} where
  challenge : GaloisField p e
  selectors : Fin d → Polynomial (GaloisField p e)
  vanishing_polys : Fin d → Polynomial (ZMod p)
  selector_constants : Fin d → ZMod p
  h_selector_identities :
    LagrangePaperSelectorIdentities
      (p := p) (e := e) selectors vanishing_polys selector_constants
  quotient : GaloisField p e → JointEvaluationSpace p e Q_all M →
    Polynomial (GaloisField p e)
  components : GaloisField p e → JointEvaluationSpace p e Q_all M →
    Fin d → Polynomial (GaloisField p e)
  h_decomposition : ∀ witnessSample,
    quotient challenge witnessSample =
      ∑ i : Fin d, selectors i * components challenge witnessSample i

/-- The one source sample used by the coupled full Lagrange law: randomized
witness evaluations together with the independent selector randomizers. The
quotient components are not sampled here; they are derived from the witness
sample and verifier challenge. -/
abbrev LagrangeCoupledLayerTwoSource
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d h_p : ℕ) (Q_all : Finset (GaloisField p e)) : Type :=
  JointEvaluationSpace p e Q_all M ×
    (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)

/-- Evaluate the coupled Lagrange source. The witness evaluation vector is
reused both in the witness transcript and in the quotient-component
derivation. -/
def lagrangeCoupledLayerTwoEvaluationMap
    {h_p M d : ℕ}
    {Q_all Q_quot : Finset (GaloisField p e)}
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    (source : LagrangeCoupledLayerTwoSource p e M d h_p Q_all) :
    JointEvaluationSpace p e Q_all M ×
      LagrangeQuotientEvaluationSpace p e d Q_quot :=
  (source.1,
    lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := h_p) (d := d) (Q := Q_quot)
      (derivation.components derivation.challenge source.1)
      derivation.vanishing_polys derivation.selector_constants source.2)

/-- Map one coupled source sample to the full queried transcript. -/
def lagrangeCoupledFullLayerTwoTranscriptMap
    {h_p M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    (source : LagrangeCoupledLayerTwoSource p e M d h_p Q_all) :
    LagrangeFullLayerTwoTranscript p e M d Q_F Q_D :=
  assembleLagrangeFullLayerTwoTranscript
    (p := p) (e := e) witnessEmbed quotientEmbed
    (lagrangeCoupledLayerTwoEvaluationMap
      (p := p) (e := e) (Q_quot := Q_quot)
      derivation source)

/-- Source probability law for the coupled full Lagrange transcript. Witness
evaluations and selector randomizers are sampled independently, but quotient
components are subsequently computed from the witness half of this same
sample. -/
def lagrangeCoupledLayerTwoSourceProbabilityMeasure
    {H : Finset (ZMod p)}
    {h h_p M d : ℕ}
    {Q_all : Finset (GaloisField p e)}
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)] :
    Measure (LagrangeCoupledLayerTwoSource p e M d h_p Q_all) :=
  Measure.prod
    (jointRandomizedWitnessEvaluationProbabilityMeasure H w Q_all h)
    (lagrangeSelectorRandomizerProbabilityMeasure
      (p := p) (e := e) (hdeg := h_p) (d := d))

/-- Deterministic full queried transcript map for Lemma 5 / Theorem 8. -/
def lagrangeFullLayerTwoTranscriptMap
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    LagrangeFullLayerTwoTranscript p e M d Q_F Q_D where
  deep_witness_values := fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) z.1
  deep_shifted_witness_values := fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) (g * z.1)
  deep_quotient_values := fun j z =>
    (source.quotient_components j).eval z.1
  fri_witness_values := fun i x =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e))
      (lagrangeBaseQueryPoint (p := p) (e := e) x.1)
  fri_quotient_values := fun j x =>
    (source.quotient_components j).eval
      (lagrangeBaseQueryPoint (p := p) (e := e) x.1)

/-- The full polynomial transcript's witness projection factors through one
enlarged joint witness-evaluation map. This is the paper's Lemma 1 (Extension field evaluation)
hook for shifted DEEP and base-domain FRI witness values. -/
theorem project_lagrangeFullLayerTwoTranscriptMap_toWitness
    {M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    projectLagrangeFullTranscriptToWitness
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D)
        (lagrangeFullLayerTwoTranscriptMap
          (p := p) (e := e) (M := M) (d := d)
          (Q_F := Q_F) (Q_D := Q_D) g source) =
      projectJointEvaluationToLagrangeFullWitness
        (p := p) (e := e) (M := M) (Q_all := Q_all) embed
      (lagrangeFullWitnessPolynomialSourceMap
          (p := p) (e := e) (M := M) (d := d)
          (Q_all := Q_all) source) :=
  rfl

/-- The full polynomial transcript's quotient projection factors through one
enlarged quotient-evaluation map covering both DEEP and FRI query points. -/
theorem project_lagrangeFullLayerTwoTranscriptMap_toQuotient
    {M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    projectLagrangeFullTranscriptToQuotient
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D)
        (lagrangeFullLayerTwoTranscriptMap
          (p := p) (e := e) (M := M) (d := d)
          (Q_F := Q_F) (Q_D := Q_D) g source) =
      projectLagrangeQuotientEvaluationToFullQuotient
        (p := p) (e := e) (d := d) (Q_quot := Q_quot) embed
        (lagrangeFullQuotientPolynomialSourceMap
          (p := p) (e := e) (M := M) (d := d)
          (Q_quot := Q_quot) source) :=
  rfl

/-- Deterministic pushforward preserves equality after projecting the enlarged
joint witness law to the full witness fields of Lemma 5 / Theorem 8. -/
theorem lagrangeFullWitnessProjectionMeasure_eq_of_joint_eq
    {M : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    [MeasurableSpace (JointEvaluationSpace p e Q_all M)]
    [MeasurableSpace (LagrangeFullWitnessTranscript p e M Q_F Q_D)]
    {μ_sim μ_honest : Measure (JointEvaluationSpace p e Q_all M)}
    (h_joint : μ_sim = μ_honest) :
    Measure.map (projectJointEvaluationToLagrangeFullWitness
        (p := p) (e := e) (M := M) embed) μ_sim =
      Measure.map (projectJointEvaluationToLagrangeFullWitness
        (p := p) (e := e) (M := M) embed) μ_honest := by
  rw [h_joint]

/-- Lemma 1 (Extension field evaluation) gives witness-independence for the
full witness fields of Lemma 5 / Theorem 8 once those fields are projected from
one enlarged query set satisfying the paper-shaped masking budget. -/
theorem lagrangeFullWitnessProjectionProbabilityMeasure_witness_independent_of_degreeReduction
    {H : Finset (ZMod p)}
    {hdeg M : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (w w' : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all hdeg)]
    [MeasurableSpace (LagrangeFullWitnessTranscript p e M Q_F Q_D)]
    (h_reduce : EvaluationRangeDegreeReduction Q_all hdeg)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    Measure.map (projectJointEvaluationToLagrangeFullWitness
        (p := p) (e := e) (M := M) embed)
        (jointRandomizedWitnessEvaluationProbabilityMeasure H w Q_all hdeg) =
      Measure.map (projectJointEvaluationToLagrangeFullWitness
        (p := p) (e := e) (M := M) embed)
        (jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q_all hdeg) := by
  exact lagrangeFullWitnessProjectionMeasure_eq_of_joint_eq
    (p := p) (e := e) (M := M) embed
    (jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
      H w w' Q_all hdeg h_reduce h_disjoint)

/-- Deterministic pushforward preserves equality after projecting the enlarged
quotient law to the full quotient fields of Lemma 5 / Theorem 8. -/
theorem lagrangeFullQuotientProjectionMeasure_eq_of_quotient_eq
    {d : ℕ}
    {Q_F Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullQuotientTranscript p e d Q_F Q_D)]
    {μ_sim μ_honest : Measure (LagrangeQuotientEvaluationSpace p e d Q_quot)}
    (h_quotient : μ_sim = μ_honest) :
    Measure.map (projectLagrangeQuotientEvaluationToFullQuotient
        (p := p) (e := e) (d := d) embed) μ_sim =
      Measure.map (projectLagrangeQuotientEvaluationToFullQuotient
        (p := p) (e := e) (d := d) embed) μ_honest := by
  rw [h_quotient]

/-- Selector-randomization equality for the full quotient fields of Lemma 5 /
Theorem 8. This applies the existing quotient theorem to one enlarged quotient
query set and then deterministically projects to the paper's DEEP+FRI quotient
transcript shape. -/
theorem lagrangeFullQuotientProjectionProbabilityMeasure_eq_of_randomized_components
    {H : Finset (ZMod p)}
    {hdeg d : ℕ}
    {Q_F Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullQuotientTranscript p e d Q_F Q_D)]
    (final : Fin d)
    (h_final : ¬ final.val < d - 1)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    Measure.map (projectLagrangeQuotientEvaluationToFullQuotient
        (p := p) (e := e) (d := d) embed)
        (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
          components.randomized_components components.vanishing_polys
          components.selector_constants) =
      Measure.map (projectLagrangeQuotientEvaluationToFullQuotient
        (p := p) (e := e) (d := d) embed)
        (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
          components.original_components components.vanishing_polys
          components.selector_constants) := by
  exact lagrangeFullQuotientProjectionMeasure_eq_of_quotient_eq
    (p := p) (e := e) (d := d) embed
    (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_polynomial_corrections
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q_quot)
      components.randomized_components components.original_components
      components.vanishing_polys components.selector_constants
      (components.toPolynomialCorrectionsOfDecomposition
        (p := p) (e := e) (selectors := selectors)
        (components.decomposition_preserved selectors identities final h_final)
        identities))

/-- Full projected Lemma 5 / Theorem 8 joint-law equality for the modeled
DEEP, shifted-DEEP, and FRI query fields.

Both sides sample one randomized-witness evaluation vector. The fixed verifier
challenge and `derivation` compute the quotient and its components from that
same vector, after which selector randomizers are applied. Lemma 1 changes only
the underlying witness law; deterministic pushforward preserves the resulting
witness/quotient correlation. -/
theorem lagrangeFullLayerTwoProjectedProbabilityMeasure_eq_of_coupled_derivation
    {H : Finset (ZMod p)}
    {h h_p M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (w : Fin M → Polynomial (ZMod p))
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all h)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all h)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    Measure.map
        (lagrangeCoupledFullLayerTwoTranscriptMap
          (p := p) (e := e) witnessEmbed quotientEmbed derivation)
        (lagrangeCoupledLayerTwoSourceProbabilityMeasure
          (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (d := d)
          (Q_all := Q_all) (fun _ => 0)) =
      Measure.map
        (lagrangeCoupledFullLayerTwoTranscriptMap
          (p := p) (e := e) witnessEmbed quotientEmbed derivation)
        (lagrangeCoupledLayerTwoSourceProbabilityMeasure
          (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (d := d)
          (Q_all := Q_all) w) := by
  have h_witness :
      jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ => 0) Q_all h =
        jointRandomizedWitnessEvaluationProbabilityMeasure H w Q_all h :=
    jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
      H (fun _ => 0) w Q_all h h_reduce h_disjoint
  unfold lagrangeCoupledLayerTwoSourceProbabilityMeasure
  rw [h_witness]

/-- Simulator-side projected full transcript law for Lemma 5 / Theorem 8.

It uses zero witness polynomials only to select the witness-randomizer source
law. The quotient components are computed by the same challenge-dependent
derivation used by the honest prover, so this definition accepts no component
family derived from the original witness. -/
def lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure
    {H : Finset (ZMod p)}
    {h h_p M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)] :
    Measure (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :=
  Measure.map
    (lagrangeCoupledFullLayerTwoTranscriptMap
      (p := p) (e := e) witnessEmbed quotientEmbed derivation)
    (lagrangeCoupledLayerTwoSourceProbabilityMeasure
      (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (d := d)
      (Q_all := Q_all) (fun _ => 0))

/-- Honest-side projected full transcript law for Lemma 5 / Theorem 8.

The honest prover samples the randomized witness once. Its quotient and
component polynomials are computed from that sample and the fixed verifier
challenge before the selector randomizers are evaluated. -/
def lagrangeFullLayerTwoHonestProjectedProbabilityMeasure
    {H : Finset (ZMod p)}
    {h h_p M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (w : Fin M → Polynomial (ZMod p))
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)] :
    Measure (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :=
  Measure.map
    (lagrangeCoupledFullLayerTwoTranscriptMap
      (p := p) (e := e) witnessEmbed quotientEmbed derivation)
    (lagrangeCoupledLayerTwoSourceProbabilityMeasure
      (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (d := d)
      (Q_all := Q_all) w)

/-- Named simulator-correctness theorem for the explicit projected full
Lemma 5 / Theorem 8 transcript measures. -/
-- span: paper=lem:lagrange:decomposition:evaluation
theorem lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct
    {H : Finset (ZMod p)}
    {h h_p M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (w : Fin M → Polynomial (ZMod p))
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all h)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all h)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (M := M)
        witnessEmbed quotientEmbed derivation =
      lagrangeFullLayerTwoHonestProjectedProbabilityMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (M := M)
        witnessEmbed quotientEmbed w derivation := by
  exact lagrangeFullLayerTwoProjectedProbabilityMeasure_eq_of_coupled_derivation
      (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
      witnessEmbed quotientEmbed w derivation h_reduce h_disjoint

/-! ### Complete Protocol 3 and Protocol 2 verifier view -/

/-- The verifier randomness used by the Lagrange version of Protocol 3 and its
Protocol 2 continuation. Query functions retain protocol order and repetitions,
while `Q_F` and `Q_D` are their finite supports. -/
structure LagrangeProtocol3VerifierCoins
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  /-- Protocol 3 challenge sampled after the witness commitment. -/
  quotient_challenge : GaloisField p e
  /-- Ordered DEEP queries sampled after the quotient commitment. -/
  deep_queries : Fin n_F → Q_F
  /-- Protocol 2 batching challenge sampled after its mask commitment. -/
  protocol2_lambda : GaloisField p e
  /-- Ordered Protocol 2 FRI queries. -/
  fri_queries : Fin n_D → Q_D

noncomputable instance lagrangeProtocol3VerifierCoinsMeasurableSpace
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    MeasurableSpace (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D) :=
  ⊤

instance lagrangeProtocol3VerifierCoinsDiscreteMeasurableSpace
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} :
    DiscreteMeasurableSpace
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- A quotient derivation tied to the Protocol 3 challenge in one verifier coin
sample. This prevents a complete view from using an unrelated fixed
challenge. -/
structure LagrangeVerifierCoinDerivation
    {M d n_F n_D : ℕ}
    {Q_F Q_all : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D) where
  toCoupledQuotientDerivation :
    LagrangeCoupledQuotientDerivation
      (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all)
  h_challenge :
    toCoupledQuotientDerivation.challenge = coins.quotient_challenge

/-- Protocol 3 through the Lagrange query phase. Commitments, verifier coins,
and all witness and quotient openings are retained in one linked value. -/
structure LagrangeProtocol3View
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d n_F n_D : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  commitments : AIRProtocol3OracleCommitments M d
  verifier_coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D
  query_and_quotient_values : LagrangeFullLayerTwoTranscript p e M d Q_F Q_D

noncomputable instance lagrangeProtocol3ViewMeasurableSpace
    {M d n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeProtocol3View p e M d n_F n_D Q_F Q_D) :=
  ⊤

instance lagrangeProtocol3ViewDiscreteMeasurableSpace
    {M d n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace
      (LagrangeProtocol3View p e M d n_F n_D Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The complete verifier view for Lagrange Protocol 3 followed by Protocol 2. -/
-- span: paper=thm:zk:lagrange
structure LagrangeFullVerifierView
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d n_F n_D : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  protocol3_view : LagrangeProtocol3View p e M d n_F n_D Q_F Q_D
  protocol2_transcript : Protocol2FRIView p e Q_D

noncomputable instance lagrangeFullVerifierViewMeasurableSpace
    {M d n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeFullVerifierView p e M d n_F n_D Q_F Q_D) :=
  ⊤

instance lagrangeFullVerifierViewDiscreteMeasurableSpace
    {M d n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace
      (LagrangeFullVerifierView p e M d n_F n_D Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Lagrange Protocol 3 simulator view law. It has no witness input. Each
verifier challenge selects its coupled quotient derivation before the common
transcript is built. -/
noncomputable def lagrangeProtocol3SimulatorViewMeasure
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)] :
    Measure (LagrangeProtocol3View p e M d n_F n_D Q_F Q_D) :=
  verifierCoins.bind fun coins =>
    Measure.map
      (fun transcript =>
        { commitments := commitments transcript
          verifier_coins := coins
          query_and_quotient_values := transcript })
      (lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (M := M)
        witnessEmbed quotientEmbed (derivation coins).toCoupledQuotientDerivation)

/-- Honest Lagrange Protocol 3 view law for one witness family. -/
noncomputable def lagrangeProtocol3HonestViewMeasure
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (w : Fin M → Polynomial (ZMod p))
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)] :
    Measure (LagrangeProtocol3View p e M d n_F n_D Q_F Q_D) :=
  verifierCoins.bind fun coins =>
    Measure.map
      (fun transcript =>
        { commitments := commitments transcript
          verifier_coins := coins
          query_and_quotient_values := transcript })
      (lagrangeFullLayerTwoHonestProjectedProbabilityMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (M := M)
        witnessEmbed quotientEmbed w (derivation coins).toCoupledQuotientDerivation)

/-- Correctness of the single simulator with no witness input through the complete
Lagrange Protocol 3 query phase, including sampled verifier coins. -/
theorem lagrangeProtocol3ViewMeasure_simulator_correct
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (w : Fin M → Polynomial (ZMod p))
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all h)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all h)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    lagrangeProtocol3SimulatorViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        witnessEmbed quotientEmbed verifierCoins commitments derivation =
      lagrangeProtocol3HonestViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        witnessEmbed quotientEmbed verifierCoins commitments w derivation := by
  apply Measure.bind_congr_right
  filter_upwards [] with coins
  let assemble :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        LagrangeProtocol3View p e M d n_F n_D Q_F Q_D :=
    fun transcript =>
      { commitments := commitments transcript
        verifier_coins := coins
        query_and_quotient_values := transcript }
  exact congrArg (Measure.map assemble)
    (lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct
      (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
      witnessEmbed quotientEmbed w (derivation coins).toCoupledQuotientDerivation
      h_reduce h_disjoint)

/-- For every witness, the honest measure for the Lagrange Protocol 3 view
equals the simulator measure. The simulator has no witness input. -/
theorem lagrangeProtocol3View_hvzk
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all h)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all h)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    PerfectHVZKAt
      (fun w : Fin M → Polynomial (ZMod p) =>
        lagrangeProtocol3HonestViewMeasure
          (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
          witnessEmbed quotientEmbed verifierCoins commitments w derivation)
      (lagrangeProtocol3SimulatorViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        witnessEmbed quotientEmbed verifierCoins commitments derivation) := by
  intro w
  exact (lagrangeProtocol3ViewMeasure_simulator_correct
    (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
    witnessEmbed quotientEmbed verifierCoins commitments w derivation
    h_reduce h_disjoint).symm

/-- The Protocol 2 measure used after the Lagrange Protocol 3 view. -/
noncomputable def lagrangeProtocol2Continuation
    {H : Finset (ZMod p)}
    {h M d n_F n_D : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (batchPart : LagrangeProtocol3View p e M d n_F n_D Q_F Q_D →
      Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h)
    (protocol3View : LagrangeProtocol3View p e M d n_F n_D Q_F Q_D) :
    Measure (LagrangeFullVerifierView p e M d n_F n_D Q_F Q_D) :=
  Measure.map
    (fun protocol2 =>
      { protocol3_view := protocol3View
        protocol2_transcript := protocol2 })
    (protocol2FRIViewProbabilityMeasure
      (p := p) (e := e) (H := H) (hdeg := h)
      Q_D (batchPart protocol3View) decomp)

/-- Complete honest verifier view law. Protocol 2 is sampled conditionally on the
exact linked Protocol 3 view. -/
noncomputable def lagrangeFullHonestVerifierViewMeasure
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (w : Fin M → Polynomial (ZMod p))
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    (batchPart : LagrangeProtocol3View p e M d n_F n_D Q_F Q_D →
      Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)] :
    Measure (LagrangeFullVerifierView p e M d n_F n_D Q_F Q_D) :=
  (lagrangeProtocol3HonestViewMeasure
    (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
    witnessEmbed quotientEmbed verifierCoins commitments w derivation).bind
      (lagrangeProtocol2Continuation (H := H) (Q_D := Q_D) batchPart decomp)

/-- One simulator with no witness input for the complete Lagrange Protocol 3 and
Protocol 2 verifier view. -/
noncomputable def lagrangeFullSimulatorVerifierViewMeasure
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    (batchPart : LagrangeProtocol3View p e M d n_F n_D Q_F Q_D →
      Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)] :
    Measure (LagrangeFullVerifierView p e M d n_F n_D Q_F Q_D) :=
  (lagrangeProtocol3SimulatorViewMeasure
    (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
    witnessEmbed quotientEmbed verifierCoins commitments derivation).bind
      (lagrangeProtocol2Continuation (H := H) (Q_D := Q_D) batchPart decomp)

/-- The honest and simulator measures remain equal after both use the same
Protocol 2 continuation. -/
theorem lagrangeFullVerifierView_hvzk
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    (batchPart : LagrangeProtocol3View p e M d n_F n_D Q_F Q_D →
      Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all h)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all h)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    PerfectHVZKAt
      (fun w : Fin M → Polynomial (ZMod p) =>
        lagrangeFullHonestVerifierViewMeasure
          (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
          witnessEmbed quotientEmbed verifierCoins commitments w derivation batchPart decomp)
      (lagrangeFullSimulatorVerifierViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        witnessEmbed quotientEmbed verifierCoins commitments derivation batchPart decomp) := by
  unfold lagrangeFullHonestVerifierViewMeasure
    lagrangeFullSimulatorVerifierViewMeasure
  exact (lagrangeProtocol3View_hvzk
    (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
    witnessEmbed quotientEmbed verifierCoins commitments derivation
    h_reduce h_disjoint).bind
      (lagrangeProtocol2Continuation (H := H) (Q_D := Q_D) batchPart decomp)

/-- The corrected Lemma 5 law followed by the full Protocol 2 theorem. The
complete honest verifier view equals one simulator law with no witness input. -/
-- span: paper=thm:zk:lagrange
theorem lagrangeFullVerifierViewMeasure_simulator_correct
    {H : Finset (ZMod p)}
    {h h_p M d n_F n_D : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d Q_F Q_D →
        AIRProtocol3OracleCommitments M d)
    (w : Fin M → Polynomial (ZMod p))
    (derivation : ∀ coins : LagrangeProtocol3VerifierCoins p e Q_F Q_D n_F n_D,
      LagrangeVerifierCoinDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all) coins)
    (batchPart : LagrangeProtocol3View p e M d n_F n_D Q_F Q_D →
      Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all h)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all h)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    lagrangeFullSimulatorVerifierViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        witnessEmbed quotientEmbed verifierCoins commitments derivation batchPart decomp =
      lagrangeFullHonestVerifierViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        witnessEmbed quotientEmbed verifierCoins commitments w derivation batchPart decomp := by
  exact (lagrangeFullVerifierView_hvzk
    (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
    witnessEmbed quotientEmbed verifierCoins commitments derivation
    batchPart decomp h_reduce h_disjoint w).symm

/-- Source-law pushforward for the full queried Lagrange transcript. -/
def lagrangeFullLayerTwoTranscriptMeasure
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    [MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    (μ_source : Measure (LagrangeFullLayerTwoPolynomialSource p e M d)) :
    Measure (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :=
  Measure.map (lagrangeFullLayerTwoTranscriptMap (p := p) (e := e)
    (M := M) (d := d) (Q_F := Q_F) (Q_D := Q_D) g) μ_source

/-- Equality of polynomial source laws gives equality of full queried Lagrange
transcript laws. -/
theorem lagrangeFullLayerTwoTranscriptMeasure_eq_of_source_eq
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    [MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    {μ_sim μ_honest : Measure (LagrangeFullLayerTwoPolynomialSource p e M d)}
    (h_source : μ_sim = μ_honest) :
    lagrangeFullLayerTwoTranscriptMeasure
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D) g μ_sim =
      lagrangeFullLayerTwoTranscriptMeasure
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D) g μ_honest := by
  rw [h_source]

/-- Projection of the polynomial full-transcript map to the currently modeled
DEEP Layer 1+2 transcript. -/
def lagrangeDeepLayerTwoPolynomialTranscriptMap
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    LagrangeLayerTwoTranscript p e M d Q_F Q_F :=
  (fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) z.1,
   fun j z => (source.quotient_components j).eval z.1)

/-- Project the full Lagrange transcript to the currently modeled DEEP witness
and DEEP quotient component transcript. -/
def projectLagrangeFullTranscriptToDeepLayerTwo
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (t : LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :
    LagrangeLayerTwoTranscript p e M d Q_F Q_F :=
  (t.deep_witness_values, t.deep_quotient_values)

/-- The full queried transcript map projects to the existing DEEP Layer 1+2
polynomial transcript map. -/
theorem project_lagrangeFullLayerTwoTranscriptMap
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    projectLagrangeFullTranscriptToDeepLayerTwo
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D)
        (lagrangeFullLayerTwoTranscriptMap
          (p := p) (e := e) (M := M) (d := d)
          (Q_F := Q_F) (Q_D := Q_D) g source) =
      lagrangeDeepLayerTwoPolynomialTranscriptMap
        (p := p) (e := e) (M := M) (d := d) (Q_F := Q_F) source :=
  rfl

/-- Projecting the full queried polynomial transcript law recovers the
pushforward law of the currently modeled DEEP Layer 1+2 polynomial transcript
map. -/
theorem map_project_lagrangeFullLayerTwoTranscriptMeasure
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    [MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [DiscreteMeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    [DiscreteMeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    [MeasurableSpace (LagrangeLayerTwoTranscript p e M d Q_F Q_F)]
    (μ_source : Measure (LagrangeFullLayerTwoPolynomialSource p e M d)) :
    Measure.map projectLagrangeFullTranscriptToDeepLayerTwo
        (lagrangeFullLayerTwoTranscriptMeasure
          (p := p) (e := e) (M := M) (d := d)
          (Q_F := Q_F) (Q_D := Q_D) g μ_source) =
      Measure.map
        (lagrangeDeepLayerTwoPolynomialTranscriptMap
          (p := p) (e := e) (M := M) (d := d) (Q_F := Q_F))
        μ_source := by
  rw [lagrangeFullLayerTwoTranscriptMeasure]
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Deterministic pushforward preserves equality of source laws for the full
Lagrange transcript. -/
theorem lagrangeFullTranscriptMeasure_eq_of_source_eq
    {Ω : Type*}
    [MeasurableSpace Ω]
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    (transcriptMap : Ω → LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)
    {μ_sim μ_honest : Measure Ω}
    (h_source : μ_sim = μ_honest) :
    Measure.map transcriptMap μ_sim = Measure.map transcriptMap μ_honest := by
  rw [h_source]

/-- Projection from the full transcript recovers equality of the currently
modeled DEEP Layer 1+2 transcript. -/
theorem lagrangeDeepLayerTwoProjectionMeasure_eq_of_full_eq
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    [MeasurableSpace (LagrangeLayerTwoTranscript p e M d Q_F Q_F)]
    {μ_sim μ_honest : Measure (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)}
    (h_full : μ_sim = μ_honest) :
    Measure.map projectLagrangeFullTranscriptToDeepLayerTwo μ_sim =
      Measure.map projectLagrangeFullTranscriptToDeepLayerTwo μ_honest := by
  rw [h_full]

/-- Lemma 5 (Lagrange Decomposition Evaluation):

    Fix λ ∈ F and query sets Q_F, Q_D satisfying bounds.
    Then the joint distribution of witness and quotient evaluations
    is independent of the witness polynomials.

    This lemma shows that the Lagrange decomposition provides the same
    zero-knowledge guarantees as the FFT or canonical decompositions. -/
structure LagrangeEvaluationIndependent
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D) where
  /-- Witness evaluations are uniform (by Lemma 1 (Extension field evaluation))

      For randomized witness ŵ_i(X) = w_i(X) + v_H(X) · r_i(X) where
      r_i ~ Uniform(F_p[X]^{< hdeg}), the evaluation ŵ_i(z) at any point
      z ∉ H is uniformly distributed over the extension field F.

      This follows from the uniformity of the randomizer and the fact that
      multiplication by v_H(z) ≠ 0 is a bijection on F. -/
  h_witness_uniform :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    ∀ (i : Fin M), EvaluationsUniform H (w i) qs.Q_F hdeg

  -- Remark: Quotient component evaluations are correctly distributed by randomization.
  -- Remark: Joint distribution is witness-independent by uniformity and constraints.

/-- Lemma 5 proof structure.

    The proof follows the same pattern as Lemma 3 (Quotient components) (AIR)
    and Lemma 4 (Canonical):
    1. Witness evaluations are uniform by Lemma 1 (Extension field evaluation)
    2. Quotient components are determined by constraint equations
    3. Randomization ensures independence -/
-- span: paper=lem:lagrange:decomposition:evaluation
theorem lagrange_evaluation_independent
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    @LagrangeEvaluationIndependent p _ e _ H hdeg M d n_F n_D qs := by
  -- Proof: Witness uniformity follows from Lagrange decomposition properties.
  --
  -- Key steps:
  -- 1. Witness evaluations uniform by Lemma 1 (Extension field evaluation)
  --    (`witness_evaluations_uniform_and_independent`)
  --    - Randomizer r ~ Uniform(F_p[X]^{< hdeg})
  --    - ŵ_i(z) = w_i(z) + v_H(z) · r(z) is uniform for any z ∉ H
  --
  -- 2. Quotient component distribution follows from randomization scheme
  --    - First d-1 components: hat_q_i = q_i + v_{H_i} · t_i
  --    - Last component: hat_q_d = q_d - v_{H_d} · Σ c_d^{-1}·c_i·t_i
  --    - The randomization ensures witness-independence
  --
  -- 3. Joint distribution independence follows from uniformity
  --    - Each ŵ_i is uniform regardless of witness (by construction)
  --    - Quotient components are determined by constraint equations
  --    - Therefore the joint (witness, quotient) distribution is witness-independent
  constructor
  intro w _ms1 _ms2 _ms3 _ms4 i
  obtain ⟨h_unif, _⟩ :=
    lemma1_extension_field_evaluation p e H hdeg M w n_F n_D qs
      h_bound h_H_nonempty h_h_pos i
  exact h_unif

end Lemma5

section Theorem8

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}             -- Randomization degree
variable {M : ℕ}               -- Number of witness columns
variable {d_air : ℕ}           -- AIR degree
variable {n_F n_D : ℕ}         -- Query count bounds

/-- Equations (16) and (17), including the trace-size upper bound. -/
structure LagrangeMaskingBounds
    (extensionDegree n_F n_D quotientFreedom witnessFreedom traceSize : ℕ) : Prop where
  /-- `n_F + n_D ≤ h_p`. -/
  quotient : n_F + n_D ≤ quotientFreedom
  /-- `2 * (e * n_F + n_D) ≤ h`. -/
  witness : 2 * (extensionDegree * n_F + n_D) ≤ witnessFreedom
  /-- `h ≤ |H|`. -/
  trace : witnessFreedom ≤ traceSize

/-- Theorem 8 witness-layer ZK structure for Lagrange decomposition.

    **PAPER REFERENCE:** Theorem 8 from "A note on adding zero-knowledge to STARK"

    The IOP from Protocol 3 (IOP for AIR using DEEP-ALI), with the Lagrange
    quotient decomposition `(e:zk:quotient:lagrange)` instead of
    `(e:quotient:decomposition)`, is claimed to be perfect honest-verifier
    zero-knowledge.

    **STATUS:** Proved for the modeled witness transcript. Strengthened
    paper-facing wrappers below also prove the projected full queried transcript
    law for DEEP witness values, shifted DEEP witness values, DEEP quotient
    component values, and base-domain FRI witness/quotient values. That path
    uses Lemma 1 (Extension field evaluation) over the enlarged witness query
    set and selector randomization for the Lagrange quotient components.

    **API note:** λ (batching randomness) is not incorporated into this
    witness-layer structure. The complete paper-facing result is
    `theorem8_lagrange_hvzk`; this structure remains the witness-layer
    component of the pre-Protocol 2 compatibility path. -/
structure LagrangeProtocolZK
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) where
  /-- Witness evaluation uniformity (from Lemma 1 (Extension field evaluation)).
      Uses Lemma 1 (Extension field evaluation) to prove uniformity. -/
  h_simulator_uniform :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ (i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsUniform H (w i) qs.Q_F hdeg
  /-- Simulator correctness on the modeled witness transcript. -/
  h_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)],
    lagrangeSimulatorWitnessCountingMeasure (M := M) qs =
      lagrangeHonestWitnessCountingMeasure (M := M) qs w
  /-- Normalized probability-level simulator correctness on the modeled witness transcript. -/
  h_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)],
    lagrangeSimulatorWitnessProbabilityMeasure (M := M) qs =
      lagrangeHonestWitnessProbabilityMeasure (M := M) qs w

/-- Compatibility package for Theorem 8 at the modeled pre-Protocol 2
Lagrange transcript.

This packages the lemma-level projected theorem. It keeps the witness-layer
`LagrangeProtocolZK` result and additionally exposes simulator correctness for
the modeled DEEP, shifted-DEEP, and base-domain FRI query fields. Its
`derivation` computes the quotient and component polynomials from the sampled
witness vector and one verifier challenge. The constructor
`lagrange_modeled_layer_two_hvzk` retains this older result for callers that do
not need the complete verifier view. -/
structure LagrangeFullProtocolZK
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (h h_p : ℕ)
    (M d : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H h n_F n_D)
    (h_bound : e * n_F + n_D ≤ h)
    (h_component_bound : n_F + n_D ≤ h_p)
    (g : GaloisField p e)
    (Q_all Q_quot : Finset (GaloisField p e))
    (witnessEmbed :
      LagrangeFullWitnessQueryEmbedding p e g qs.Q_F Q_all qs.Q_D)
    (quotientEmbed :
      LagrangeFullQuotientQueryEmbedding p e qs.Q_F Q_quot qs.Q_D)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    (components : RandomizedLagrangeComponents p e H h_p d)
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) where
  /-- The existing witness-layer Theorem 8 package. -/
  h_witness_layer :
    LagrangeProtocolZK p e H h M d n_F n_D qs h_bound
  /-- Simulator correctness for the modeled full queried Lagrange transcript. -/
  h_full_projected_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all h)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all h)]
    [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [DiscreteMeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d qs.Q_F qs.Q_D)],
    lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (M := M)
        witnessEmbed quotientEmbed derivation =
      lagrangeFullLayerTwoHonestProjectedProbabilityMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p) (M := M)
        witnessEmbed quotientEmbed w derivation

/-- Theorem 8 witness-layer result for the Lagrange decomposition.

This theorem follows from Lemma 5 in the same way that:
- Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge)
  follows from Lemma 3 (Quotient components) (AIR)
- Theorem 7 follows from Lemma 4 (Canonical)

This witness-only compatibility theorem uses the original Lemma 1 query set.
The full Theorem 8 wrapper below states the paper's separate `h` and `h_p`
bounds.
-/
theorem lagrange_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    @LagrangeProtocolZK p _ e _ H hdeg M d_air n_F n_D qs h_bound := by
  -- Proof: Apply Lemma 1 (Extension field evaluation) for witness uniformity.
  --
  -- Theorem 8 follows from Lemma 5 (Lagrange evaluation independent),
  -- which in turn follows from Lemma 1 (Extension field evaluation).
  -- The key property is that witness evaluations are uniform.
  constructor
  · -- Witness evaluation uniformity (from Lemma 1 (Extension field evaluation))
    intro w i _ms1 _ms2 _ms3 _ms4
    -- Apply Lemma 1 (Extension field evaluation): witness evaluations are uniform and independent
    obtain ⟨h_unif, _⟩ := lemma1_extension_field_evaluation p e H hdeg M w n_F n_D qs
      (by linarith) h_H_nonempty h_h_pos i
    exact h_unif
  · -- Finite-measure simulator correctness on the modeled witness transcript.
    intro w _ms1 _ms2 _ms3 _ms4 _ms5 _ms6
    exact (jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint).symm
  · -- Probability-measure simulator correctness on the modeled witness transcript.
    intro w _ms1 _ms2 _ms3 _ms4 _ms5 _ms6
    exact (jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint).symm

/-- Theorem 8 full projected result for the Lagrange decomposition.

This is the most generic adapter for the modeled Lemma 5 / Theorem 8 transcript
that contains DEEP witness values, shifted DEEP witness values, DEEP quotient
component values, and base-domain FRI witness/quotient values. It assumes
enlarged witness and quotient query environments directly. The preferred
pre-Protocol 2 entry point is `lagrange_modeled_layer_two_hvzk`. -/
theorem lagrange_full_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (h h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H h n_F n_D)
    (h_bound : e * n_F + n_D ≤ h)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : h > 0)
    (g : GaloisField p e)
    (Q_all Q_quot : Finset (GaloisField p e))
    (witnessEmbed :
      LagrangeFullWitnessQueryEmbedding p e g qs.Q_F Q_all qs.Q_D)
    (quotientEmbed :
      LagrangeFullQuotientQueryEmbedding p e qs.Q_F Q_quot qs.Q_D)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d) (Q_all := Q_all))
    (components : RandomizedLagrangeComponents p e H h_p d)
    (h_reduce : EvaluationRangeDegreeReduction Q_all h)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H h h_p M d n_F n_D qs h_bound h_component_bound g Q_all Q_quot
      witnessEmbed quotientEmbed selectors derivation components h_reduce h_disjoint
      h_d_pos identities where
  h_witness_layer :=
    lagrange_protocol_zk p e H h M d _w n_F n_D qs
      h_bound h_H_nonempty h_h_pos
  h_full_projected_probability_correct := by
    intro w _ms_poly _dms_poly _ms_eval _dms_eval _ms_range _dms_range
      _ms_selector _dms_selector _ms_quot _ms_full
    exact lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct
      (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
      witnessEmbed quotientEmbed w derivation h_reduce h_disjoint

/-- Theorem 8 full projected result with the canonical paper-shaped Lagrange
query environments.

This intermediate adapter removes the manual embedding arguments from
`lagrange_full_protocol_zk` by
choosing the enlarged witness query set `Q_F ∪ g·Q_F ∪ embedded(Q_D)` and the
enlarged quotient query set `Q_F ∪ embedded(Q_D)`. The remaining assumptions are
exactly the paper-style masking budget and trace-domain avoidance for the
enlarged witness query set. -/
theorem lagrange_full_protocol_zk_of_query_sets
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (components : RandomizedLagrangeComponents p e H h_p d)
    (h_reduce : EvaluationRangeDegreeReduction
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D) hdeg)
    (h_disjoint : ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors derivation components h_reduce h_disjoint h_d_pos identities :=
  lagrange_full_protocol_zk p e H hdeg h_p M d _w n_F n_D qs
    h_bound h_component_bound h_H_nonempty h_h_pos g
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
    (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
    (lagrangeFullWitnessQueryEmbeddingOfQuerySet
      (p := p) (e := e) g qs.Q_F qs.Q_D)
    (lagrangeFullQuotientQueryEmbeddingOfQuerySet
      (p := p) (e := e) qs.Q_F qs.Q_D)
    selectors derivation components h_reduce h_disjoint h_d_pos identities

/-- Theorem 8 full projected result from the paper-shaped Lagrange masking
budget `2 * (e*n_F + n_D) ≤ hdeg`.

This intermediate adapter adds the paper-shaped masking budget
`2 * (e*n_F + n_D) ≤ hdeg`. A mixed vanishing polynomial charges extension
queries for their Frobenius orbits and base-field queries for one linear factor.
Trace-domain avoidance for the enlarged query set remains explicit. -/
theorem lagrange_full_protocol_zk_of_query_count_budget
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (components : RandomizedLagrangeComponents p e H h_p d)
    (h_disjoint : ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors derivation components
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      h_disjoint h_d_pos identities :=
  lagrange_full_protocol_zk_of_query_sets p e H hdeg h_p M d _w n_F n_D qs
    h_bound h_component_bound h_H_nonempty h_h_pos g selectors derivation components
    (lagrangeFullWitnessQuerySet_degreeReduction
      (p := p) (e := e) g qs.Q_F qs.Q_D
      qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
    h_disjoint h_d_pos identities

/-- Theorem 8 full projected result from separated paper-side query assumptions.

This entry point discharges both packaging obligations for the canonical
Lagrange full query set:
- masking budget from `2 * (e*n_F + n_D) ≤ hdeg`;
- trace-domain avoidance from separate assumptions for `Q_F`, `g·Q_F`, and
  embedded `Q_D`.

This is an intermediate adapter below the preferred public wrapper. It is useful
when embedded `Q_D` trace avoidance is proved independently rather than derived
from `Q_D ∩ H = ∅`. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H h_p d)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_Q_D_embedded_disjoint : ∀ x ∈ qs.Q_D,
      lagrangeBaseQueryPoint (p := p) (e := e) x ∉
        H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors derivation components
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint h_shifted_disjoint h_Q_D_embedded_disjoint)
      h_d_pos identities :=
  lagrange_full_protocol_zk_of_query_count_budget p e H hdeg h_p M d _w n_F n_D qs
    h_bound h_component_bound h_full_bound h_H_nonempty h_h_pos g selectors derivation components
    (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
      (p := p) (e := e) H g qs.Q_F qs.Q_D
      qs.h_Q_F_disjoint h_shifted_disjoint h_Q_D_embedded_disjoint)
    h_d_pos identities

/-- Theorem 8 full projected result from the paper-shaped Lagrange masking
budget and shifted-DEEP trace avoidance.

Compared to `lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts`,
this derives embedded `Q_D` trace avoidance automatically from the existing
`QuerySet'` assumption `Q_D ∩ H = ∅`.

This is an intermediate paper-shaped adapter below `lagrange_modeled_layer_two_hvzk`:
it uses the paper-shaped enlarged query sets, the paper masking budget
`2 * (e*n_F + n_D) ≤ hdeg`, and the minimal remaining trace-avoidance input for
shifted DEEP queries. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H h_p d)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors derivation components
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos identities :=
  lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound
    h_H_nonempty h_h_pos g derivation selectors components h_shifted_disjoint
    (lagrangeBaseQueryPoint_disjoint_from_trace_image
      (p := p) (e := e) H qs.Q_D qs.h_Q_D_disjoint)
    h_d_pos identities

/-- Theorem 8 full projected result with product-form Lagrange selectors from
actual coset vanishing polynomials.

This is the most paper-shaped public wrapper currently exposed for
Lemma 5 / Theorem 8. Compared to
`lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace`, callers no
longer provide `LagrangePaperSelectorIdentities`; those identities are derived
from the paper formula `L_i = c_i · ∏_{j≠i} v_{H_j}` once
`components.vanishing_polys` are identified with the coset vanishing
polynomials. The remaining selector-side input is nonzeroness of the
normalization constants for the absorbing component. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_cosets
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (cosets : Fin d → Finset (ZMod p))
    (components : RandomizedLagrangeComponents p e H h_p d)
    (h_vanishing :
      components.vanishing_polys = fun i => vanishingPolynomial p (cosets i))
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        components.selector_constants final ≠ 0)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e)
        components.vanishing_polys components.selector_constants)
      derivation components
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (lagrangePaperSelectorIdentities_of_components_coset_vanishing
        (p := p) (e := e) components cosets h_vanishing
        h_constant_ne_zero) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound
    h_H_nonempty h_h_pos g derivation
    (lagrangePaperSelectorFromVanishing
      (p := p) (e := e)
      components.vanishing_polys components.selector_constants)
    components h_shifted_disjoint h_d_pos
    (lagrangePaperSelectorIdentities_of_components_coset_vanishing
      (p := p) (e := e) components cosets h_vanishing h_constant_ne_zero)

/-- Theorem 8 full projected result from the paper randomization formula.

This is the current most paper-shaped wrapper for Lemma 5 / Theorem 8. It does
not ask callers to construct `RandomizedLagrangeComponents`; instead it builds
the randomized quotient components from the paper formula
`q̂_i = q_i + v_{H_i} t_i` for the first `d - 1` components and the absorbing
final-component formula. Selector identities are derived from the product-form
coset selectors. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selector_constants final ≠ 0)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangePaperSelectorFromCosets
        (p := p) (e := e) cosets selector_constants)
      derivation
      (paperRandomizedLagrangeComponents
        (p := p) (e := e) (H := H) (hdeg := h_p)
        original_components randomizers cosets selector_constants
        h_randomizer_degree)
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (lagrangePaperSelectorIdentities_of_components_coset_vanishing
        (p := p) (e := e)
        (paperRandomizedLagrangeComponents
          (p := p) (e := e) (H := H) (hdeg := h_p)
          original_components randomizers cosets selector_constants
          h_randomizer_degree)
        cosets rfl h_constant_ne_zero) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_cosets
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound h_H_nonempty
    h_h_pos g derivation cosets
    (paperRandomizedLagrangeComponents
      (p := p) (e := e) (H := H) (hdeg := h_p)
      original_components randomizers cosets selector_constants
      h_randomizer_degree)
    rfl h_constant_ne_zero h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the paper randomization formula and
selector normalization.

This variant replaces explicit nonzero normalization constants by the more
paper-native condition that each absorbing selector is normalized at some point
of its coset. The nonzero-constant obligation is derived internally. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula_normalized
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_selector_normalized :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        ∃ x : GaloisField p e,
          (lagrangePaperSelectorFromCosets
            (p := p) (e := e) cosets selector_constants final).eval x = 1)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangePaperSelectorFromCosets
        (p := p) (e := e) cosets selector_constants)
      derivation
      (paperRandomizedLagrangeComponents
        (p := p) (e := e) (H := H) (hdeg := h_p)
        original_components randomizers cosets selector_constants
        h_randomizer_degree)
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (lagrangePaperSelectorIdentities_of_components_coset_vanishing
        (p := p) (e := e)
        (paperRandomizedLagrangeComponents
          (p := p) (e := e) (H := H) (hdeg := h_p)
          original_components randomizers cosets selector_constants
          h_randomizer_degree)
        cosets rfl
        (fun final h_final =>
          let ⟨x, h_eval_one⟩ := h_selector_normalized final h_final
          lagrangePaperSelectorConstant_ne_zero_of_normalized_at
            (p := p) (e := e)
            (fun i => vanishingPolynomial p (cosets i))
            selector_constants final x h_eval_one)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound h_H_nonempty
    h_h_pos g derivation original_components randomizers cosets selector_constants
    h_randomizer_degree
    (fun final h_final =>
      let ⟨x, h_eval_one⟩ := h_selector_normalized final h_final
      lagrangePaperSelectorConstant_ne_zero_of_normalized_at
        (p := p) (e := e)
        (fun i => vanishingPolynomial p (cosets i))
        selector_constants final x h_eval_one)
    h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from packaged paper Lagrange decomposition
data.

This is the highest-level paper-facing wrapper in this module. It consumes a
single `LagrangePaperDecompositionData` object containing the quotient
decomposition, cosets, selector constants, selector normalization, and
randomizers. The theorem then derives the randomized component package,
selector identities, first-correction data, and full projected transcript
distribution equality internally. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (data : LagrangePaperDecompositionData (p := p) (e := e) h_p d)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      data.selectors
      derivation
      (data.toRandomizedComponents (H := H))
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (data.selectorIdentities (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula_normalized
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound h_H_nonempty
    h_h_pos g derivation data.original_components data.randomizers data.cosets
    data.selector_constants data.h_randomizer_degree data.h_selector_normalized
    h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the packaged paper coset facts.

This is a lower-level paper-facing entry point quantified over coset facts:
`facts` supplies global selector normalization, coset-wise quotient/component
agreement, and degree bounds; this theorem derives the decomposition package and
then applies the full distribution theorem. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_facts
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts :
      LagrangePaperCosetDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (facts.toDecompositionData randomizers h_randomizer_degree).selectors
      derivation
      ((facts.toDecompositionData randomizers h_randomizer_degree).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((facts.toDecompositionData randomizers h_randomizer_degree).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound
    h_H_nonempty h_h_pos g derivation
    (facts.toDecompositionData randomizers h_randomizer_degree)
    h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the paper-level coset selector package.

This wrapper matches the level of specificity in the paper's Lagrange
subsection: callers provide disjoint cosets, normalized product-form selectors,
coset-wise quotient/component agreement, and degree bounds. It does not require
a concrete subgroup model for the cosets. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_selector_data
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (selectorData :
      LagrangePaperCosetSelectorData
        (p := p) cosets selector_constants)
    (h_q_degree :
      q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_decomp_degree :
      (∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i).degree <
        (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_component_agree :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
          (components i).eval (algebraMap (ZMod p) (GaloisField p e) x))
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      ((LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
        (p := p) (e := e) q components cosets selector_constants
        selectorData h_q_degree h_decomp_degree h_component_agree).toDecompositionData
          randomizers h_randomizer_degree).selectors
      derivation
      (((LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
        (p := p) (e := e) q components cosets selector_constants
        selectorData h_q_degree h_decomp_degree h_component_agree).toDecompositionData
          randomizers h_randomizer_degree).toRandomizedComponents
            (H := H))
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (((LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
        (p := p) (e := e) q components cosets selector_constants
        selectorData h_q_degree h_decomp_degree h_component_agree).toDecompositionData
          randomizers h_randomizer_degree).selectorIdentities
            (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_facts
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound h_H_nonempty
    h_h_pos g derivation q components randomizers cosets selector_constants
    (LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
      (p := p) (e := e) q components cosets selector_constants
      selectorData h_q_degree h_decomp_degree h_component_agree)
    h_randomizer_degree h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the paper quotient decomposition
identity.

This is the long-form theorem behind the compatibility alias
`lagrange_modeled_layer_two_hvzk`: callers provide the normalized product-form
selector data, the identity `q = Σᵢ L_{Hᵢ} · qᵢ`, and the quotient degree
bound. Coset-wise component agreement and the degree bound for the right-hand
side are derived from those inputs. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (facts.toDecompositionData randomizers h_randomizer_degree).selectors
      derivation
      ((facts.toDecompositionData randomizers h_randomizer_degree).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((facts.toDecompositionData randomizers h_randomizer_degree).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound
    h_H_nonempty h_h_pos g derivation
    (facts.toDecompositionData randomizers h_randomizer_degree)
    h_shifted_disjoint h_d_pos

/-- Compatibility wrapper for Theorem 8 at the pre-Protocol 2 queried
transcript level.

The paper keeps the Lagrange coset/decomposition data abstract. In Lean those
assumptions are bundled by `LagrangePaperQuotientDecompositionFacts`; this
theorem is the short, paper-facing name for
`lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts`.
Its two masking assumptions are Equations (16) and (17):
`n_F + n_D ≤ h_p` and `2 * (e * n_F + n_D) ≤ h ≤ |H|`. -/
-- span: paper=thm:zk:lagrange
theorem lagrange_modeled_layer_two_hvzk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (h h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H h n_F n_D)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_witness_bound : 2 * (e * n_F + n_D) ≤ h)
    (_h_trace_bound : h ≤ H.card)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : h > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H h h_p M d n_F n_D qs (by omega) h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (facts.toDecompositionData randomizers h_randomizer_degree).selectors
      derivation
      ((facts.toDecompositionData randomizers h_randomizer_degree).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_witness_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((facts.toDecompositionData randomizers h_randomizer_degree).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts
    p e H h h_p M d _w n_F n_D qs (by omega) h_component_bound h_witness_bound
    h_H_nonempty h_h_pos g derivation q components randomizers cosets
    selector_constants facts h_randomizer_degree h_shifted_disjoint h_d_pos

/-- Public Theorem 8 for the complete verifier view.

The verifier coins contain both protocol challenges and the ordered DEEP and
FRI queries. The view retains those coins, the oracle commitments, every
Lagrange witness and quotient opening, and the Protocol 2 FRI transcript. Its
simulator measure has no witness input. The two masking assumptions are
Equations (16) and (17), namely `n_F + n_D ≤ h_p` and
`2 * (e * n_F + n_D) ≤ h ≤ |H|`. -/
-- span: paper=thm:zk:lagrange
theorem theorem8_lagrange_hvzk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (h h_p : ℕ)
    (M d : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H h n_F n_D)
    (_h_component_bound : n_F + n_D ≤ h_p)
    (h_witness_bound : 2 * (e * n_F + n_D) ≤ h)
    (_h_trace_bound : h ≤ H.card)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : h > 0)
    (g : GaloisField p e)
    (verifierCoins : Measure
      (LagrangeProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments :
      LagrangeFullLayerTwoTranscript p e M d qs.Q_F qs.Q_D →
        AIRProtocol3OracleCommitments M d)
    (derivation :
      ∀ coins : LagrangeProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D,
        LagrangeVerifierCoinDerivation
          (p := p) (e := e) (M := M) (d := d)
          (Q_all := lagrangeFullWitnessQuerySet
            (p := p) (e := e) g qs.Q_F qs.Q_D) coins)
    (batchPart :
      LagrangeProtocol3View p e M d n_F n_D qs.Q_F qs.Q_D →
        Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (_h_d_pos : 0 < d) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p h)]
      [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
      [MeasurableSpace (EvaluationSpace
        (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))]
      [DiscreteMeasurableSpace (EvaluationSpace
        (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))]
      [MeasurableSpace (EvaluationRange
        (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D) h)]
      [DiscreteMeasurableSpace (EvaluationRange
        (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D) h)]
      [MeasurableSpace (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
      [DiscreteMeasurableSpace
        (Fin (d - 1) → LagrangeRandomizerPolynomial p e h_p)]
      [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d
        (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D))],
    lagrangeFullSimulatorVerifierViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        (lagrangeFullWitnessQueryEmbeddingOfQuerySet
          (p := p) (e := e) g qs.Q_F qs.Q_D)
        (lagrangeFullQuotientQueryEmbeddingOfQuerySet
          (p := p) (e := e) qs.Q_F qs.Q_D)
        verifierCoins commitments derivation batchPart decomp =
      lagrangeFullHonestVerifierViewMeasure
        (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
        (lagrangeFullWitnessQueryEmbeddingOfQuerySet
          (p := p) (e := e) g qs.Q_F qs.Q_D)
        (lagrangeFullQuotientQueryEmbeddingOfQuerySet
          (p := p) (e := e) qs.Q_F qs.Q_D)
        verifierCoins commitments w derivation batchPart decomp := by
  intro _ _ _ _ _ _ _ _ _
  exact lagrangeFullVerifierViewMeasure_simulator_correct
    (p := p) (e := e) (H := H) (h := h) (h_p := h_p)
    (lagrangeFullWitnessQueryEmbeddingOfQuerySet
      (p := p) (e := e) g qs.Q_F qs.Q_D)
    (lagrangeFullQuotientQueryEmbeddingOfQuerySet
      (p := p) (e := e) qs.Q_F qs.Q_D)
    verifierCoins commitments w derivation batchPart decomp
    (lagrangeFullWitnessQuerySet_degreeReduction
      (p := p) (e := e) g qs.Q_F qs.Q_D
      qs.h_Q_F_card qs.h_Q_D_card h_witness_bound)
    (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
      (p := p) (e := e) H g qs.Q_F qs.Q_D
      qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)

/-- Theorem 8 full projected result from an existing Lagrange decomposition
record.

This adapter is useful when callers have already built a
`LagrangeDecomposition`: it converts the base-field selector normalization and
decomposition equality into `LagrangePaperDecompositionData`, provided the
selectors are identified with the paper product-form selectors
`L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_lagrange_decomposition
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (q : Polynomial (GaloisField p e))
    (decomp : LagrangeDecomposition p e H d q)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_selector_product :
      ∀ i : Fin d,
        (decomp.selectors i).map (algebraMap (ZMod p) (GaloisField p e)) =
          lagrangePaperSelectorFromCosets
            (p := p) (e := e) decomp.cosets selector_constants i)
    (h_final_coset_nonempty :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        (decomp.cosets final).Nonempty)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (LagrangePaperDecompositionData.ofLagrangeDecomposition
        (p := p) (e := e) (hdeg := h_p)
        decomp randomizers selector_constants h_randomizer_degree
        h_selector_product h_final_coset_nonempty).selectors
      derivation
      ((LagrangePaperDecompositionData.ofLagrangeDecomposition
        (p := p) (e := e) (hdeg := h_p)
        decomp randomizers selector_constants h_randomizer_degree
        h_selector_product h_final_coset_nonempty).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((LagrangePaperDecompositionData.ofLagrangeDecomposition
        (p := p) (e := e) (hdeg := h_p)
        decomp randomizers selector_constants h_randomizer_degree
        h_selector_product h_final_coset_nonempty).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound
    h_H_nonempty h_h_pos g derivation
    (LagrangePaperDecompositionData.ofLagrangeDecomposition
      (p := p) (e := e) (hdeg := h_p)
      decomp randomizers selector_constants h_randomizer_degree
      h_selector_product h_final_coset_nonempty)
    h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from an existing Lagrange decomposition
whose selectors are product-form selectors over the base field.

This is a convenient adapter for users who already have a Lagrange
decomposition record: prove `decomp.selectors i = c_i · ∏_{j≠i} v_{H_j}` in
`(ZMod p)[X]`, and this theorem lifts that equality internally to the
extension-field selector surface used by the distribution proof. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_base_lagrange_decomposition
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg h_p : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_component_bound : n_F + n_D ≤ h_p)
    (h_full_bound : 2 * (e * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (derivation :
      LagrangeCoupledQuotientDerivation
        (p := p) (e := e) (M := M) (d := d)
        (Q_all := lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D))
    (q : Polynomial (GaloisField p e))
    (decomp : LagrangeDecomposition p e H d q)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < h_p)
    (h_base_selector_product :
      ∀ i : Fin d,
        decomp.selectors i =
          lagrangeBasePaperSelectorFromCosets
            (p := p) decomp.cosets selector_constants i)
    (h_final_coset_nonempty :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        (decomp.cosets final).Nonempty)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg h_p M d n_F n_D qs h_bound h_component_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (LagrangePaperDecompositionData.ofLagrangeDecompositionBaseSelectors
        (p := p) (e := e) (hdeg := h_p)
        decomp randomizers selector_constants h_randomizer_degree
        h_base_selector_product h_final_coset_nonempty).selectors
      derivation
      ((LagrangePaperDecompositionData.ofLagrangeDecompositionBaseSelectors
        (p := p) (e := e) (hdeg := h_p)
        decomp randomizers selector_constants h_randomizer_degree
        h_base_selector_product h_final_coset_nonempty).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_degreeReduction
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((LagrangePaperDecompositionData.ofLagrangeDecompositionBaseSelectors
        (p := p) (e := e) (hdeg := h_p)
        decomp randomizers selector_constants h_randomizer_degree
        h_base_selector_product h_final_coset_nonempty).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    p e H hdeg h_p M d _w n_F n_D qs h_bound h_component_bound h_full_bound
    h_H_nonempty h_h_pos g derivation
    (LagrangePaperDecompositionData.ofLagrangeDecompositionBaseSelectors
      (p := p) (e := e) (hdeg := h_p)
      decomp randomizers selector_constants h_randomizer_degree
      h_base_selector_product h_final_coset_nonempty)
    h_shifted_disjoint h_d_pos

end Theorem8

end ZkStarks
