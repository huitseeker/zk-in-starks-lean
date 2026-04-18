import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Lagrange
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.LagrangeCode
import ZkStarks.Prob.Implication

/-! # Uniform Distributions and Evaluation Measures

This module defines the probabilistic infrastructure for zero-knowledge proofs,
including:

1. **Uniform measure on polynomials**: The uniform distribution on F_p[X]^{< h}
   (polynomials of degree < h over the base field)

2. **Evaluation measure**: The pushforward measure induced by evaluating polynomials
   at points in the Galois closure of a query set

3. **Uniformity interface**: the paper proves uniformity over the range of the
   base-field evaluation map. The full function type used by the current model
   is larger than that range, so range/full-space compatibility is exposed as an
   explicit hypothesis rather than proved from cardinality alone. The corrected
   range codomain `EvaluationRange Q h` is also defined here, with probability
   measures and the constant-fiber theorem needed to replace that bridge.

4. **Independence theorem**: The evaluation distribution is independent of the
   witness polynomial (all witnesses produce the same uniform distribution)

## Mathematical Background

The key insight is that evaluation at points in the extension field gives an
`F_p`-linear map:

    E_Q̄ : F_p[X]^{< h} → F^{|Q̄|}

Its image is not generally all of `F^{|Q̄|}`. Because the source polynomials have
base-field coefficients, values on Galois conjugates satisfy Frobenius
compatibility. The paper's Lemma 1 (Extension field evaluation) states uniformity over the evaluation-map
range `E(F_p[X])`, and then uses a range equality for `v_H · F_p[X]^{<h}`.

For the randomized witness ŵ = w + v_H · r:
- At points q ∉ H (where v_H(q) ≠ 0), the randomizer term provides uniform "noise"
- At points q ∈ H (where v_H(q) = 0), the evaluation equals w(q) (deterministic)

The paper assumes Q_F ∩ H = ∅ and Q_D ∩ H = ∅, so all query points are outside
the trace domain, ensuring uniform evaluations.

## Key Definitions

- `uniformPolynomialMeasure`: Counting measure on polynomials of degree < h over F_p

- `uniformPolynomialProbabilityMeasure`: Normalized counting measure on those
  polynomials

- `evaluationMeasure`: The pushforward measure for evaluations at points in Q̄

- `EvaluationRange`: The actual image of the bounded-degree base-field
  evaluation map

- `evaluationRangeProbabilityMeasure_eq_uniform_of_constant_fibers`: The
  range-valued probability uniformity theorem, conditional only on constant
  fibers of the finite evaluation map

- Legacy ambient-space helper theorems remain for compatibility, but the main
  theorem path uses `EvaluationRange` and range-valued probability measures.

## References

- Paper: "A note on adding zero-knowledge to STARK" (Haböck & Kindi, 2024)
- Lemma 1 (Extension field evaluation) is uniform and witness-independent

-/

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory

namespace ZkStarks.Prob

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

section UniformMeasure

/-! ## Uniform Measure on Polynomials

The space F_p[X]^{< h} consists of polynomials of degree < h over F_p.
As a vector space, it has dimension h with basis {1, X, X², ..., X^{h-1}}.

The uniform measure assigns equal probability 1/p^h to each polynomial.
-/

/-- The finite type of polynomials of degree < h over ZMod p.
    This is the sample space for randomizers. -/
def PolynomialsDegreeLt (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
  { poly : Polynomial (ZMod p) // poly.degree < h }

-- Polynomials of degree < h are equivalent to functions Fin h → ZMod p
-- via their coefficients. This gives us the Fintype instance.

/-- The monomial basis construction: given coefficients for degrees 0..h-1,
    build the polynomial Σᵢ cᵢ·Xⁱ -/
def PolynomialsDegreeLt.fromCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (coeffs : Fin h → ZMod p) : PolynomialsDegreeLt p h :=
  ⟨∑ i : Fin h, Polynomial.monomial i.val (coeffs i), by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial]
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

/-- Reconstructing a bounded-degree polynomial from its coefficients is exact.
    This is the local analogue of the coefficient-recovery lemmas used in `splat`. -/
lemma PolynomialsDegreeLt.fromCoeffs_toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (poly : PolynomialsDegreeLt p h) :
    PolynomialsDegreeLt.fromCoeffs (PolynomialsDegreeLt.toCoeffs poly) = poly := by
  apply Subtype.ext
  ext m
  change (∑ i : Fin h, Polynomial.monomial i.val (poly.val.coeff i.val)).coeff m = poly.val.coeff m
  by_cases hm : m < h
  · let i : Fin h := ⟨m, hm⟩
    rw [Polynomial.finset_sum_coeff]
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
    rw [Polynomial.finset_sum_coeff, hzero]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial]
    by_cases h_eq : i.val = m
    · exfalso
      exact hm (h_eq.symm ▸ i.is_lt)
    · simp [h_eq]

def PolynomialsDegreeLt.equivFun {p : ℕ} [Fact p.Prime] {h : ℕ} :
    PolynomialsDegreeLt p h ≃ (Fin h → ZMod p) where
  toFun := PolynomialsDegreeLt.toCoeffs
  invFun := PolynomialsDegreeLt.fromCoeffs
  left_inv poly := by
    simpa using PolynomialsDegreeLt.fromCoeffs_toCoeffs poly
  right_inv coeffs := by
    -- Proof that toCoeffs ∘ fromCoeffs = id
    funext i
    simp [toCoeffs, fromCoeffs, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    -- After simplification, we have a sum over Fin h where each term is:
    -- if x.val = i.val then coeffs x else 0
    -- Only x = i contributes, giving coeffs i
    rw [Finset.sum_eq_single i]
    · -- Case x = i: the if condition is true, giving coeffs i
      simp
    · -- Case x ≠ i: the if condition is false, giving 0
      intro x hx_ne _
      have h_ne : x.val ≠ i.val := by
        intro h_eq
        have h_x_eq_i : x = i := by
          apply Fin.eq_of_val_eq
          exact h_eq
        contradiction
      simp [h_ne]
    · -- Show i ∈ Finset.univ (trivial)
      simp

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : Fintype (PolynomialsDegreeLt p h) := by
  have h_eq : PolynomialsDegreeLt p h ≃ (Fin h → ZMod p) := PolynomialsDegreeLt.equivFun
  apply Fintype.ofEquiv (Fin h → ZMod p) h_eq.symm

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : Nonempty (PolynomialsDegreeLt p h) := by
  refine ⟨⟨0, ?_⟩⟩
  -- The zero polynomial has degree ⊥ (negative infinity) which is < h for any h
  rw [Polynomial.degree_zero]
  exact WithBot.bot_lt_coe h

/-- The zero bounded-degree polynomial. -/
def PolynomialsDegreeLt.zero {p : ℕ} [Fact p.Prime] {h : ℕ} : PolynomialsDegreeLt p h :=
  ⟨0, by
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe h⟩

/-- Addition of bounded-degree polynomials stays bounded. -/
def PolynomialsDegreeLt.add {p : ℕ} [Fact p.Prime] {h : ℕ}
    (r s : PolynomialsDegreeLt p h) : PolynomialsDegreeLt p h :=
  ⟨r.val + s.val, by
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt r.property s.property)⟩

/-- Negation of a bounded-degree polynomial stays bounded. -/
def PolynomialsDegreeLt.neg {p : ℕ} [Fact p.Prime] {h : ℕ}
    (r : PolynomialsDegreeLt p h) : PolynomialsDegreeLt p h :=
  ⟨-r.val, by
    rw [Polynomial.degree_neg]
    exact r.property⟩

/-- Subtraction of bounded-degree polynomials stays bounded. -/
def PolynomialsDegreeLt.sub {p : ℕ} [Fact p.Prime] {h : ℕ}
    (r s : PolynomialsDegreeLt p h) : PolynomialsDegreeLt p h :=
  ⟨r.val - s.val, by
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt r.property s.property)⟩

@[simp] lemma PolynomialsDegreeLt.zero_val {p : ℕ} [Fact p.Prime] {h : ℕ} :
    (PolynomialsDegreeLt.zero (p := p) (h := h)).val = 0 := rfl

@[simp] lemma PolynomialsDegreeLt.add_val {p : ℕ} [Fact p.Prime] {h : ℕ}
    (r s : PolynomialsDegreeLt p h) :
    (PolynomialsDegreeLt.add r s).val = r.val + s.val := rfl

@[simp] lemma PolynomialsDegreeLt.neg_val {p : ℕ} [Fact p.Prime] {h : ℕ}
    (r : PolynomialsDegreeLt p h) :
    (PolynomialsDegreeLt.neg r).val = -r.val := rfl

@[simp] lemma PolynomialsDegreeLt.sub_val {p : ℕ} [Fact p.Prime] {h : ℕ}
    (r s : PolynomialsDegreeLt p h) :
    (PolynomialsDegreeLt.sub r s).val = r.val - s.val := rfl

-- The cardinality of polynomials of degree < h is p^h.
-- This follows from the vector space dimension.
lemma card_polynomials_degree_lt (p : ℕ) [Fact p.Prime] (h : ℕ) :
    Fintype.card (PolynomialsDegreeLt p h) = p ^ h := by
  -- We can't use ofEquiv_card directly due to dependent type issues
  -- Use the fact that PolynomialsDegreeLt ≃ (Fin h → ZMod p)
  have h_eq : PolynomialsDegreeLt p h ≃ (Fin h → ZMod p) := PolynomialsDegreeLt.equivFun
  rw [Fintype.card_congr h_eq]
  -- The cardinality of (Fin h → ZMod p) is p^h
  -- Fintype.card_fun gives us |F^h| = |F|^h, and ZMod.card gives |F| = p
  simp [Fintype.card_fin, ZMod.card]

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : MeasurableSpace (PolynomialsDegreeLt p h) :=
  ⊤

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : DiscreteMeasurableSpace (PolynomialsDegreeLt p h) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The uniform measure on polynomials of degree < h.
    Assigns probability 1/p^h to each polynomial. -/
def uniformPolynomialMeasure
    (p : ℕ) [Fact p.Prime] (h : ℕ) [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)] :
    Measure (PolynomialsDegreeLt p h) :=
  -- Uniform measure: each polynomial has equal weight
  Measure.count

/-- The uniform probability measure on polynomials of degree < h.
    Normalized so that the total probability is 1.
    Uses ENNReal scalar multiplication for proper normalization. -/
def uniformPolynomialProbabilityMeasure
    (p : ℕ) [Fact p.Prime] (h : ℕ) [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    (hh : h > 0) : Measure (PolynomialsDegreeLt p h) :=
  -- Proper normalization: scale counting measure by 1/cardinality
  -- This gives probability 1/(p^h) to each polynomial
  let card := Fintype.card (PolynomialsDegreeLt p h)
  let inv_card : ENNReal := (card : ENNReal)⁻¹
  inv_card • Measure.count

/-- The uniform probability measure is indeed a probability measure
    (total mass = 1). -/
lemma uniformPolynomialProbabilityMeasure_isProbabilityMeasure
    (p : ℕ) [Fact p.Prime] (h : ℕ) [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    (_hh : h > 0) :
    IsProbabilityMeasure (uniformPolynomialProbabilityMeasure p h _hh) := by
  constructor
  simp only [uniformPolynomialProbabilityMeasure]
  -- Show that (1/card) * card = 1 for the counting measure
  have h_card : (Fintype.card (PolynomialsDegreeLt p h) : ENNReal)⁻¹ * (Fintype.card (PolynomialsDegreeLt p h) : ENNReal) = 1 := by
    rw [card_polynomials_degree_lt]
    have hp : p > 0 := Nat.Prime.pos (Fact.elim (inferInstance : Fact p.Prime))
    have hpow : p ^ h > 0 := Nat.pow_pos hp
    have hfin : ((p ^ h : ℕ) : ENNReal) ≠ ⊤ := by
      simp [ENNReal.natCast_ne_top]
    have hpos : ((p ^ h : ℕ) : ENNReal) > 0 := by exact_mod_cast hpow
    rw [ENNReal.inv_mul_cancel]
    · exact hpos.ne'
    · exact hfin
  simpa using h_card

end UniformMeasure

section EvaluationMeasure

/-! ## Evaluation Measure

The evaluation measure is the pushforward of the uniform measure under the
evaluation map. For a query set Q̄, evaluating a polynomial r at all points in
Q̄ gives a vector in F^{|Q̄|}.

The evaluation measure describes the distribution of these evaluation vectors
when r is sampled uniformly.
-/

/-- The Galois closure of a set Q, denoted Q̄ in the paper.
    This is the union of all Galois orbits of elements in Q. -/
def galoisClosure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  galoisOrbit Q

/-- The size of the Galois closure satisfies |Q̄| ≤ e · |Q|.
    This is because each element of Q has at most e conjugates. -/
lemma galoisClosure_card_bound
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) :
    (galoisClosure Q).card ≤ e * Q.card := by
  apply galoisOrbit.card_bound

/-- The evaluation type: functions from the Galois closure to the extension field.
    This represents vectors in F^{|Q̄|}. -/
def EvaluationSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Type :=
  galoisClosure Q → GaloisField p e

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {Q : Finset (GaloisField p e)} :
    Fintype (EvaluationSpace Q) := by
  -- Function space from finite type to finite type is finite
  unfold EvaluationSpace galoisClosure
  -- Use the Fintype instance for functions from a finite type to a finite type
  exact Fintype.ofFinite (galoisOrbit Q → GaloisField p e)

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {Q : Finset (GaloisField p e)} :
    Nonempty (EvaluationSpace Q) := by
  unfold EvaluationSpace
  infer_instance

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {Q : Finset (GaloisField p e)} :
    MeasurableSpace (EvaluationSpace Q) :=
  ⊤

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {Q : Finset (GaloisField p e)} :
    DiscreteMeasurableSpace (EvaluationSpace Q) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The evaluation map as a function from polynomials to evaluation vectors.
    For a polynomial r, returns the vector (r(z))_{z ∈ Q̄}. -/
def evaluationFun
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) :
    Polynomial (ZMod p) → EvaluationSpace Q :=
  fun r q => r.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q

/-- The evaluation measure: pushforward of uniform polynomial measure.
    For query set Q̄, this is the distribution of (r(z))_{z ∈ Q̄} when r ~ Uniform(F_p[X]^{< h}). -/
def evaluationMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q) :=
  -- Pushforward of uniform measure through evaluation function (restricted to subtype)
  Measure.map (fun r : PolynomialsDegreeLt p h => evaluationFun Q r.val)
    (uniformPolynomialMeasure p h)

/-- The probability evaluation measure: pushforward of the normalized counting
    measure on bounded-degree base-field polynomials.

    This is the probability analogue of `evaluationMeasure`. It is intentionally
    separate from the paper-uniform target below: for base-field polynomials, the
    image usually lies in a proper Frobenius-compatible range inside the ambient
    function space. -/
def evaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q) :=
  Measure.map (fun r : PolynomialsDegreeLt p h => evaluationFun Q r.val)
    (((Fintype.card (PolynomialsDegreeLt p h) : ENNReal)⁻¹) • Measure.count)

/-- The uniform measure on the evaluation space F^{|Q̄|}.
    This is the target distribution we want to show equals evaluationMeasure. -/
def uniformEvaluationMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e))
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q) :=
  Measure.count

/-- The uniform probability measure on the evaluation space.
    Uses ENNReal scalar multiplication for proper normalization. -/
def uniformEvaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e))
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q) :=
  -- Proper normalization: scale counting measure by 1/cardinality
  -- Evaluation space has |F|^{|Q̄|} = p^{e·|Q̄|} elements
  let card := Fintype.card (EvaluationSpace Q)
  let inv_card : ENNReal := (card : ENNReal)⁻¹
  inv_card • Measure.count

end EvaluationMeasure

section UniformityTheorem

/-! ## The Uniformity Theorem

The main theorem interface: the paper's uniformity statement is a range statement.
The current legacy `EvaluationSpace Q` is the ambient full function type
`Q̄ → F`, so old ambient helper theorems below keep their required equality
`evaluationMeasure Q h = uniformEvaluationMeasure Q` as an explicit hypothesis.
The primary theorem path avoids this ambient equality and uses `EvaluationRange`
instead.

This follows from the linear algebra argument:
1. The evaluation map E: F_p[X]^{< h} → F^{|Q̄|} is linear
2. Its range consists of Frobenius-compatible evaluation vectors
3. Uniformity over the modeled ambient space requires an explicit compatibility
   theorem identifying this range with the intended codomain

The proof requires:
- The paper's range equality for the randomizer image
- Measure theory: pushforward of uniform measure under finite linear maps is
  uniform on the image/range
-/

/-- The evaluation map restricted to polynomials of degree < h.
    This is a linear map from an h-dimensional space to F^{|Q̄|}. -/
def restrictedEvaluationMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    PolynomialsDegreeLt p h → EvaluationSpace Q :=
  fun r => evaluationFun Q r.val

/-- The honest codomain for bounded-degree base-field evaluations: the actual
    range of the restricted evaluation map.

    The ambient `EvaluationSpace Q` is still useful for existing theorem
    wrappers, but paper-level uniformity should eventually be stated on this
    range or on an equivalent Frobenius-compatible semantic subtype. -/
def EvaluationRange
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) : Type :=
  Set.range (restrictedEvaluationMap Q h)

/-- Degree-reduction target for the corrected range model.

    This is the exact algebraic fact needed to replace ambient bridge hypotheses
    downstream: every base-field polynomial has a degree-`< h` representative
    with the same evaluations on the Galois-closed query set. For Galois-closed
    sets this should follow by reducing modulo the closure vanishing polynomial,
    whose coefficients should lie in the base field. -/
def EvaluationRangeDegreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) : Prop :=
  ∀ f : Polynomial (ZMod p),
    ∃ r : PolynomialsDegreeLt p h, restrictedEvaluationMap Q h r = evaluationFun Q f

/-- Reducing a polynomial modulo a monic polynomial that vanishes at `x`
    preserves its value at `x`. -/
lemma eval₂_modByMonic_eq_of_eval₂_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {P f : Polynomial (ZMod p)} {x : GaloisField p e}
    (hP : P.Monic)
    (hx : P.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x = 0) :
    (f %ₘ P).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x =
      f.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x := by
  have h := congrArg
    (fun poly : Polynomial (ZMod p) =>
      poly.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x)
    (Polynomial.modByMonic_add_div f hP)
  change (f %ₘ P + P * (f /ₘ P)).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) x =
    f.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hx, zero_mul, add_zero] at h
  exact h

/-- Degree reduction from any monic base-field polynomial that vanishes on
    the Galois-closed query set.

    This is the reusable algebraic core: once such a `P` is available, ordinary
    polynomial remainder gives the desired representative of degree `< h`. Below
    we instantiate `P` as the product of the minimal polynomials of the original
    query points, avoiding a separate coefficient-descent proof for the
    extension-field vanishing polynomial of `Q̄`. -/
theorem evaluationRangeDegreeReduction_of_base_vanishing
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    {P : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish :
      ∀ q : galoisClosure Q,
        P.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q = 0) :
    EvaluationRangeDegreeReduction Q h := by
  intro f
  let r : PolynomialsDegreeLt p h :=
    ⟨f %ₘ P, (Polynomial.degree_modByMonic_lt f hP_monic).trans_le hP_degree⟩
  refine ⟨r, ?_⟩
  funext q
  exact eval₂_modByMonic_eq_of_eval₂_eq_zero (P := P) (f := f)
    hP_monic (hP_vanish q)

/-- A base-field polynomial that vanishes on the Galois closure of `Q`.

    Instead of descending the extension-field vanishing polynomial of `Q̄`, we
    multiply the minimal polynomials of the original query points. This is a
    more direct Lean formulation of the same paper idea: each minimal polynomial
    has base-field coefficients and vanishes on the full Frobenius orbit of its
    query point. -/
def galoisClosureMinpolyProduct
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Polynomial (ZMod p) :=
  Q.prod (fun q => minpoly (ZMod p) q)

lemma minpoly_eval₂_frobenius_pow_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (x : GaloisField p e) (i : ℕ) :
    (minpoly (ZMod p) x).eval₂ (algebraMap (ZMod p) (GaloisField p e))
      (x ^ (p ^ i)) = 0 := by
  rw [eval_frobenius_commute]
  rw [← Polynomial.aeval_def, minpoly.aeval]
  exact zero_pow (pow_ne_zero i (Fact.out : Nat.Prime p).ne_zero)

lemma galoisClosureMinpolyProduct_monic
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) :
    (galoisClosureMinpolyProduct Q).Monic := by
  rw [galoisClosureMinpolyProduct]
  exact Polynomial.monic_prod_of_monic Q (fun q => minpoly (ZMod p) q)
    (fun q _ => minpoly.monic (Algebra.IsIntegral.isIntegral q))

lemma galoisClosureMinpolyProduct_degree_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) :
    (galoisClosureMinpolyProduct Q).degree ≤ e * Q.card := by
  refine Polynomial.degree_le_of_natDegree_le ?_
  rw [galoisClosureMinpolyProduct]
  rw [Polynomial.natDegree_prod_of_monic]
  · calc
      ∑ x ∈ Q, (minpoly (ZMod p) x).natDegree
          ≤ ∑ _x ∈ Q, e := by
              refine Finset.sum_le_sum ?_
              intro x _hx
              calc
                (minpoly (ZMod p) x).natDegree
                    ≤ Module.finrank (ZMod p) (GaloisField p e) := minpoly.natDegree_le x
                _ = e := GaloisField.finrank p (ne_of_gt (Fact.out : e > 0))
      _ = e * Q.card := by
          simp [mul_comm]
  · intro x _hx
    exact minpoly.monic (Algebra.IsIntegral.isIntegral x)

lemma galoisClosureMinpolyProduct_eval₂_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (q : galoisClosure Q) :
    (galoisClosureMinpolyProduct Q).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) q = 0 := by
  rcases q with ⟨q, hq⟩
  simp only [galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range] at hq
  rcases hq with ⟨x, hxQ, i, _hi, rfl⟩
  rw [galoisClosureMinpolyProduct]
  rw [Polynomial.eval₂_finset_prod]
  exact Finset.prod_eq_zero hxQ (minpoly_eval₂_frobenius_pow_eq_zero x i)

/-- The paper-shaped degree-reduction theorem for base-field evaluations.

    If the randomizer degree bound dominates the total Frobenius-orbit budget
    `e * |Q|`, every base-field polynomial has a degree-`< h` representative
    with the same evaluations on the Galois closure. -/
theorem evaluationRangeDegreeReduction_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_card : e * Q.card ≤ h) :
    EvaluationRangeDegreeReduction Q h := by
  have h_card' : (e * Q.card : WithBot ℕ) ≤ (h : WithBot ℕ) := by
    exact_mod_cast h_card
  exact evaluationRangeDegreeReduction_of_base_vanishing Q h
    (galoisClosureMinpolyProduct_monic Q)
    ((galoisClosureMinpolyProduct_degree_le Q).trans h_card')
    (galoisClosureMinpolyProduct_eval₂_eq_zero Q)

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {h : ℕ} : Fintype (EvaluationRange Q h) := by
  unfold EvaluationRange
  infer_instance

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {h : ℕ} : Nonempty (EvaluationRange Q h) := by
  let r : PolynomialsDegreeLt p h :=
    Classical.choice (inferInstance : Nonempty (PolynomialsDegreeLt p h))
  exact ⟨⟨restrictedEvaluationMap Q h r, ⟨r, rfl⟩⟩⟩

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {h : ℕ} : MeasurableSpace (EvaluationRange Q h) :=
  ⊤

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {h : ℕ} :
    DiscreteMeasurableSpace (EvaluationRange Q h) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The restricted evaluation map with codomain corrected to its range. -/
def restrictedEvaluationMapToRange
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    PolynomialsDegreeLt p h → EvaluationRange Q h :=
  fun r => ⟨restrictedEvaluationMap Q h r, ⟨r, rfl⟩⟩

/-- The zero point in the corrected evaluation range. -/
def zeroEvaluationRange
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) : EvaluationRange Q h :=
  restrictedEvaluationMapToRange Q h (PolynomialsDegreeLt.zero (p := p) (h := h))

/-- Inclusion of the honest evaluation range into the ambient function space. -/
def EvaluationRange.inclusion
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    EvaluationRange Q h → EvaluationSpace Q :=
  fun y => y.1

/-- Count-measure law of evaluations with codomain corrected to the actual range. -/
def evaluationRangeMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] :
    Measure (EvaluationRange Q h) :=
  Measure.map (restrictedEvaluationMapToRange Q h) (uniformPolynomialMeasure p h)

/-- Probability law of evaluations with codomain corrected to the actual range. -/
def evaluationRangeProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] :
    Measure (EvaluationRange Q h) :=
  Measure.map (restrictedEvaluationMapToRange Q h)
    (((Fintype.card (PolynomialsDegreeLt p h) : ENNReal)⁻¹) • Measure.count)

/-- Uniform probability measure on the corrected evaluation range. -/
def uniformEvaluationRangeProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] :
    Measure (EvaluationRange Q h) :=
  ((Fintype.card (EvaluationRange Q h) : ENNReal)⁻¹) • Measure.count

/-- The ambient count-measure evaluation law is the pushforward of the corrected
    range-valued law along the range inclusion. -/
lemma evaluationMeasure_eq_map_evaluationRangeMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] :
    Measure.map (EvaluationRange.inclusion Q h) (evaluationRangeMeasure Q h) =
      evaluationMeasure Q h := by
  rw [evaluationRangeMeasure, evaluationMeasure, Measure.map_map
    Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- The ambient probability evaluation law is the pushforward of the corrected
    range-valued probability law along the range inclusion. -/
lemma evaluationProbabilityMeasure_eq_map_evaluationRangeProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] :
    Measure.map (EvaluationRange.inclusion Q h) (evaluationRangeProbabilityMeasure Q h) =
      evaluationProbabilityMeasure Q h := by
  rw [evaluationRangeProbabilityMeasure, evaluationProbabilityMeasure, Measure.map_map
    Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- The restricted evaluation map is surjective onto its own range.

    The stronger former statement, surjectivity onto all functions
    `galoisClosure Q → GaloisField p e`, is false for base-field polynomials:
    evaluations on Galois conjugates must satisfy Frobenius compatibility. -/
lemma evaluationMap_surjective_onto_range
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    Function.Surjective
      (restrictedEvaluationMapToRange Q h) := by
  intro target
  rcases target with ⟨_, r, rfl⟩
  exact ⟨r, rfl⟩

/-- Every fiber of the range-valued evaluation map is equivalent to the zero fiber.

    This is the concrete rank-nullity step needed by the range-valued probability
    theorem. The proof uses the additive structure of bounded-degree polynomials:
    choose one preimage `a` of the target range point, send `r` in that fiber to
    `r - a`, and invert by `s ↦ s + a`. -/
def restrictedEvaluationMapToRangeFiberEquivZero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (y : EvaluationRange Q h) :
    { r : PolynomialsDegreeLt p h // restrictedEvaluationMapToRange Q h r = y } ≃
      { r : PolynomialsDegreeLt p h //
        restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } :=
  let a : PolynomialsDegreeLt p h := Classical.choose y.property
  have ha : restrictedEvaluationMap Q h a = y.1 := Classical.choose_spec y.property
  { toFun := fun r =>
      ⟨PolynomialsDegreeLt.sub r.1 a, by
        apply Subtype.ext
        funext q
        have hr : restrictedEvaluationMap Q h r.1 = y.1 := by
          exact congrArg Subtype.val r.2
        calc
          restrictedEvaluationMap Q h (PolynomialsDegreeLt.sub r.1 a) q
              = restrictedEvaluationMap Q h r.1 q - restrictedEvaluationMap Q h a q := by
                  simp [restrictedEvaluationMap, evaluationFun, PolynomialsDegreeLt.sub]
          _ = y.1 q - y.1 q := by rw [congrFun hr q, congrFun ha q]
          _ = restrictedEvaluationMap Q h (PolynomialsDegreeLt.zero (p := p) (h := h)) q := by
                  simp [restrictedEvaluationMap, evaluationFun, PolynomialsDegreeLt.zero]⟩
    invFun := fun r =>
      ⟨PolynomialsDegreeLt.add r.1 a, by
        apply Subtype.ext
        funext q
        have hr :
            restrictedEvaluationMap Q h r.1 =
              restrictedEvaluationMap Q h (PolynomialsDegreeLt.zero (p := p) (h := h)) := by
          exact congrArg Subtype.val r.2
        calc
          restrictedEvaluationMap Q h (PolynomialsDegreeLt.add r.1 a) q
              = restrictedEvaluationMap Q h r.1 q + restrictedEvaluationMap Q h a q := by
                  simp [restrictedEvaluationMap, evaluationFun, PolynomialsDegreeLt.add]
          _ = 0 + y.1 q := by
                  rw [congrFun hr q, congrFun ha q]
                  simp [restrictedEvaluationMap, evaluationFun, PolynomialsDegreeLt.zero]
          _ = y.1 q := by simp⟩
    left_inv := by
      intro r
      apply Subtype.ext
      apply Subtype.ext
      change (r.1.val - a.val) + a.val = r.1.val
      abel
    right_inv := by
      intro r
      apply Subtype.ext
      apply Subtype.ext
      change (r.1.val + a.val) - a.val = r.1.val
      abel }

/-- All fibers of the corrected range-valued evaluation map have the same
    cardinality, namely the cardinality of the zero fiber. -/
theorem restrictedEvaluationMapToRange_constant_fibers
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    ∀ y : EvaluationRange Q h,
      Fintype.card { r : PolynomialsDegreeLt p h //
        restrictedEvaluationMapToRange Q h r = y } =
      Fintype.card { r : PolynomialsDegreeLt p h //
        restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } := by
  intro y
  exact Fintype.card_congr (restrictedEvaluationMapToRangeFiberEquivZero Q h y)

/-- The zero fiber is nonempty. -/
lemma restrictedEvaluationMapToRange_zero_fiber_card_ne_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    Fintype.card { r : PolynomialsDegreeLt p h //
      restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } ≠ 0 := by
  have h_nonempty :
      Nonempty { r : PolynomialsDegreeLt p h //
        restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } :=
    ⟨⟨PolynomialsDegreeLt.zero (p := p) (h := h), rfl⟩⟩
  exact Fintype.card_ne_zero

/-- The evaluation map restricted to orbit representatives.
    This is the honest version with the correct codomain dimension for surjectivity. -/
def restrictedEvalMapOnReps
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) :
    PolynomialsDegreeLt p h → (OrbitRepSpace Q → GaloisField p e) :=
  fun r rep => r.val.eval₂ (algebraMap (ZMod p) (GaloisField p e)) rep.val

/-- Ambient-space uniformity bridge.

    This theorem deliberately takes the equality as an explicit hypothesis. The
    former unconditional statement was false: base-field polynomial evaluations
    are uniform over the evaluation-map range, not over the whole ambient function
    space `galoisClosure Q → GaloisField p e`.

    Future work should replace the ambient `EvaluationSpace` with a
    Frobenius-compatible/range codomain and prove this bridge from the paper's
    range argument. -/
theorem evaluationMeasure_eq_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (_h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q) :
    evaluationMeasure Q h = uniformEvaluationMeasure Q := by
  exact h_eval_uniform

/-- Placeholder probability-level bridge hook.

    The count-measure bridge above is the theorem used by the current
    witness-independence layer. This trivial statement remains only as a stable
    API hook for future normalized-measure refinements. -/
theorem evaluationProbabilityMeasure_eq_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (_h_card : (galoisClosure Q).card ≤ h)
    (_hh : h > 0) :
    True := by
  trivial

end UniformityTheorem

section IndependenceTheorem

/-! ## The Independence Theorem

The evaluations are independent of the witness polynomial w.

For the randomized witness ŵ = w + v_H · r:
- The randomizer r is uniform and independent of w
- At points q where v_H(q) ≠ 0 (i.e., q ∉ H), the term v_H(q)·r(q) is uniform
- The distribution of ŵ(q) = w(q) + v_H(q)·r(q) is uniform regardless of w(q)

Since the paper assumes Q ∩ H = ∅, all query points satisfy v_H(q) ≠ 0,
so the evaluations are uniform and witness-independent.
-/

/-- The randomized witness evaluation function.
    For witness w, randomizer r, and query point q:
    ŵ(q) = w(q) + v_H(q) · r(q) -/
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

/-- The randomized witness evaluation map.
    Returns the vector (ŵ(z))_{z ∈ Q̄} for a fixed witness w and randomizer r. -/
def randomizedWitnessEvaluationFun
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) :
    Polynomial (ZMod p) → EvaluationSpace Q :=
  fun r q => randomizedWitnessEval H w r q

/-- The randomized witness evaluation measure (restricted version).
    This version operates on PolynomialsDegreeLt (the subtype) directly. -/
def randomizedWitnessEvaluationMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (EvaluationSpace Q) :=
  -- Use the restriction of the evaluation function to the subtype
  Measure.map (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H w Q r.val)
    (uniformPolynomialMeasure p h)

/-- The normalized randomized witness evaluation law. -/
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

/-- The base-field vanishing polynomial vanishes in the extension field exactly on
the embedded trace-domain points. -/
lemma vanishingPoly_eval₂_eq_zero_iff_mem_image
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p)) (q : GaloisField p e) :
    (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q = 0 ↔
      q ∈ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
      simp [vanishingPoly]
  | insert a H ha ih =>
      rw [vanishingPoly, Finset.prod_insert ha, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
      rw [mul_eq_zero, Finset.image_insert]
      constructor
      · intro h
        rcases h with hq | hq
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp hq))
        · have hq' : q ∈ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
            simpa [vanishingPoly] using (ih.mp hq)
          exact Finset.mem_insert.mpr (Or.inr hq')
      · intro h
        rcases Finset.mem_insert.mp h with hq | hq
        · exact Or.inl (sub_eq_zero.mpr hq)
        · exact Or.inr (by simpa [vanishingPoly] using (ih.mpr hq))

/-- A reformulation of `vanishingPoly_eval₂_eq_zero_iff_mem_image` for nonvanishing. -/
lemma vanishingPoly_eval₂_ne_zero_of_not_mem_image
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p)) {q : GaloisField p e}
    (hq : q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0 := by
  simpa [vanishingPoly_eval₂_eq_zero_iff_mem_image H q] using hq

/-- If the original query set is disjoint from the embedded trace-domain points, then so
is its full Galois closure. Base-field points are fixed by Frobenius, so any conjugate in
the trace domain forces the original query point itself into the trace domain. -/
lemma galoisClosure_disjoint_from_trace_image
    {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (Q : Finset (GaloisField p e))
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    ∀ q ∈ galoisClosure Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  classical
  intro q hq hqH
  rw [galoisClosure, galoisOrbit] at hq
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨x, hxQ, i, hi, hqi⟩
  rcases Finset.mem_image.mp hqH with ⟨a, haH, hqa⟩
  have hpow_ext : x ^ (p ^ e) = x := by
    haveI : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
    have h_card : Fintype.card (GaloisField p e) = p ^ e := by
      rw [Nat.card_eq_fintype_card.symm]
      exact GaloisField.card p e (ne_of_gt he.1)
    rw [← h_card]
    exact FiniteField.pow_card x
  have hpow_base :
      (algebraMap (ZMod p) (GaloisField p e) a) ^ (p ^ (e - i)) =
        algebraMap (ZMod p) (GaloisField p e) a := by
    rw [← map_pow]
    simpa using (ZMod.pow_card_pow (p := p) (n := e - i) a)
  have hi_le : i ≤ e := le_of_lt hi
  have hx_eq : x = algebraMap (ZMod p) (GaloisField p e) a := by
    calc
      x = x ^ (p ^ e) := by symm; exact hpow_ext
      _ = (x ^ (p ^ i)) ^ (p ^ (e - i)) := by
            rw [← pow_mul, show p ^ i * p ^ (e - i) = p ^ e by
              rw [← pow_add, Nat.add_sub_of_le hi_le]]
      _ = (algebraMap (ZMod p) (GaloisField p e) a) ^ (p ^ (e - i)) := by rw [hqi, hqa]
      _ = algebraMap (ZMod p) (GaloisField p e) a := hpow_base
  exact h_disjoint x hxQ (Finset.mem_image.mpr ⟨a, haH, hx_eq.symm⟩)

/-- The pointwise affine change of variables induced by the randomized witness formula. -/
def evaluationAffineEquiv
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    EvaluationSpace Q ≃ EvaluationSpace Q where
  toFun := fun a q =>
    w.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q +
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q * a q
  invFun := fun b q =>
    ((vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q)⁻¹ *
      (b q - w.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q)
  left_inv := by
    intro a
    funext q
    field_simp [h_nonzero q]
    ring
  right_inv := by
    intro b
    funext q
    field_simp [h_nonzero q]
    ring

/-- Degree reduction implies that the randomized-witness affine map preserves
    the corrected evaluation range.

    This isolates the remaining algebra after constant fibers: reduce the
    base-field polynomial `w + v_H * r` back to degree `< h` without changing its
    values on `Q̄`. -/
theorem evaluationAffine_preserves_EvaluationRange_of_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0)
    (y : EvaluationRange Q h) :
    ∃ y' : EvaluationRange Q h,
      y'.1 =
        evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y) := by
  rcases y with ⟨_, r, rfl⟩
  let f : Polynomial (ZMod p) := w + vanishingPoly H * r.val
  rcases h_reduce f with ⟨s, hs⟩
  refine ⟨restrictedEvaluationMapToRange Q h s, ?_⟩
  funext q
  calc
    (restrictedEvaluationMapToRange Q h s).1 q
        = evaluationFun Q f q := by
            exact congrFun hs q
    _ = evaluationAffineEquiv H w Q h_nonzero
          (EvaluationRange.inclusion Q h
            (restrictedEvaluationMapToRange Q h r)) q := by
            change
              (w + vanishingPoly H * r.val).eval₂
                  (algebraMap (ZMod p) (GaloisField p e)) q =
                w.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q +
                  (vanishingPoly H).eval₂
                    (algebraMap (ZMod p) (GaloisField p e)) q *
                    r.val.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q
            simp [Polynomial.eval₂_add, Polynomial.eval₂_mul]

/-- The range self-map induced by randomized-witness affine transport, assuming
    degree reduction on the Galois-closed query set. -/
noncomputable def evaluationAffineRangeMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    EvaluationRange Q h → EvaluationRange Q h :=
  fun y => Classical.choose
    (evaluationAffine_preserves_EvaluationRange_of_degreeReduction H w Q h h_reduce h_nonzero y)

lemma evaluationAffineRangeMap_val
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0)
    (y : EvaluationRange Q h) :
    (evaluationAffineRangeMap H w Q h h_reduce h_nonzero y).1 =
      evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y) :=
  Classical.choose_spec
    (evaluationAffine_preserves_EvaluationRange_of_degreeReduction H w Q h h_reduce h_nonzero y)

lemma evaluationAffineRangeMap_injective
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    Function.Injective (evaluationAffineRangeMap H w Q h h_reduce h_nonzero) := by
  intro x y hxy
  apply Subtype.ext
  apply (evaluationAffineEquiv H w Q h_nonzero).injective
  change
    evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h x) =
      evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y)
  rw [← evaluationAffineRangeMap_val H w Q h h_reduce h_nonzero x,
    ← evaluationAffineRangeMap_val H w Q h h_reduce h_nonzero y]
  exact congrArg Subtype.val hxy

/-- The affine transport is a bijection of the corrected range once degree
    reduction is available. -/
noncomputable def evaluationAffineRangeEquiv
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    EvaluationRange Q h ≃ EvaluationRange Q h :=
  Equiv.ofBijective (evaluationAffineRangeMap H w Q h h_reduce h_nonzero)
    ⟨evaluationAffineRangeMap_injective H w Q h h_reduce h_nonzero,
      (Finite.injective_iff_surjective.mp
        (evaluationAffineRangeMap_injective H w Q h h_reduce h_nonzero))⟩

/-- Counting measure on a finite discrete space is invariant under any equivalence. -/
lemma map_count_eq_of_equiv
    {α : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (f : α ≃ α) :
    Measure.map f Measure.count = Measure.count := by
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (Measurable.of_discrete.aemeasurable) hs,
    Measure.count_apply (DiscreteMeasurableSpace.forall_measurableSet _),
    Measure.count_apply hs]
  congr 1
  have hpre : f ⁻¹' s = f.symm '' s := by
    ext x
    simp [Set.mem_preimage]
  rw [hpre]
  exact f.symm.injective.encard_image s

/-- Uniform probability on the corrected evaluation range is invariant under the
    affine randomized-witness transport, once degree reduction shows that the
    affine transport is a self-map of the range. -/
lemma map_uniformEvaluationRangeProbabilityMeasure_affine_eq
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    Measure.map (evaluationAffineRangeMap H w Q h h_reduce h_nonzero)
        (uniformEvaluationRangeProbabilityMeasure Q h) =
      uniformEvaluationRangeProbabilityMeasure Q h := by
  rw [uniformEvaluationRangeProbabilityMeasure, Measure.map_smul]
  rw [show
      Measure.map (evaluationAffineRangeMap H w Q h h_reduce h_nonzero) Measure.count =
        Measure.count by
      simpa [evaluationAffineRangeEquiv] using
        map_count_eq_of_equiv (evaluationAffineRangeEquiv H w Q h h_reduce h_nonzero)]

/-- Counting measure on the corrected evaluation range is invariant under the
    affine randomized-witness transport. -/
lemma map_count_EvaluationRange_affine_eq
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    Measure.map (evaluationAffineRangeMap H w Q h h_reduce h_nonzero)
        (Measure.count : Measure (EvaluationRange Q h)) =
      Measure.count := by
  simpa [evaluationAffineRangeEquiv] using
    map_count_eq_of_equiv (evaluationAffineRangeEquiv H w Q h h_reduce h_nonzero)

lemma card_eq_card_mul_of_constant_fibers
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (k : ℕ)
    (hf : ∀ y, Fintype.card { x // f x = y } = k) :
    Fintype.card α = Fintype.card β * k := by
  calc
    Fintype.card α = Fintype.card (Σ y : β, { x // f x = y }) := by
      simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm)
    _ = ∑ y : β, Fintype.card { x // f x = y } := by
      rw [Fintype.card_sigma]
    _ = ∑ _ : β, k := by
      simp [hf]
    _ = Fintype.card β * k := by
      simp

lemma card_preimage_eq_card_mul_of_constant_fibers
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (k : ℕ)
    (hf : ∀ y, Fintype.card { x // f x = y } = k)
    (s : Set β) :
    Fintype.card { x // f x ∈ s } = Fintype.card s * k := by
  let g : { x // f x ∈ s } → s := fun x => ⟨f x, x.property⟩
  calc
    Fintype.card { x // f x ∈ s } =
        Fintype.card (Σ y : s, { x : { x // f x ∈ s } // g x = y }) := by
          simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv g).symm)
    _ = ∑ y : s, Fintype.card { x : { x // f x ∈ s } // g x = y } := by
          rw [Fintype.card_sigma]
    _ = ∑ _ : s, k := by
          apply Finset.sum_congr rfl
          intro y _
          let e : { x : { x // f x ∈ s } // g x = y } ≃ { x : α // f x = y.1 } :=
            { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
              invFun := fun x => ⟨⟨x.1, by
                  rw [x.2]
                  exact y.2⟩, by
                  apply Subtype.ext
                  exact x.2⟩
              left_inv := by
                intro x
                apply Subtype.ext
                rfl
              right_inv := by
                intro x
                apply Subtype.ext
                rfl }
          simpa [hf y.1] using (Fintype.card_congr e)
    _ = Fintype.card s * k := by
          simp

lemma map_count_eq_smul_count_of_constant_fibers
    {α β : Type*}
    [Fintype α] [Fintype β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (f : α → β) (k : ℕ)
    (hf : ∀ y, Fintype.card { x // f x = y } = k) :
    Measure.map f Measure.count = (k : ℝ≥0∞) • Measure.count := by
  ext s hs
  have hpre : MeasurableSet (f ⁻¹' s) := Measurable.of_discrete hs
  have hcard :=
    card_preimage_eq_card_mul_of_constant_fibers (f := f) (k := k) (hf := hf) (s := s)
  have hcardNat : Nat.card (f ⁻¹' s) = Nat.card s * k := by
    simpa [Fintype.card_subtype, Nat.card_eq_fintype_card] using hcard
  rw [Measure.map_apply_of_aemeasurable (Measurable.of_discrete.aemeasurable) hs,
    Measure.smul_apply,
    Measure.count_apply_finite' (s_fin := Set.toFinite (f ⁻¹' s)) hpre,
    Measure.count_apply_finite' (s_fin := Set.toFinite s) hs]
  rw [← Set.ncard_eq_toFinset_card (f ⁻¹' s), ← Set.ncard_eq_toFinset_card s]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  simpa [smul_eq_mul, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using
    congrArg (fun n : ℕ => (n : ℝ≥0∞)) hcardNat

/-- Count-measure uniformity on the corrected evaluation range, with the expected
    kernel-size scalar. -/
theorem evaluationRangeMeasure_eq_smul_count
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] :
    evaluationRangeMeasure Q h =
      ((Fintype.card { r : PolynomialsDegreeLt p h //
        restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } : ℕ) : ℝ≥0∞) •
        Measure.count := by
  exact map_count_eq_smul_count_of_constant_fibers
    (f := restrictedEvaluationMapToRange Q h)
    (k := Fintype.card { r : PolynomialsDegreeLt p h //
      restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h })
    (restrictedEvaluationMapToRange_constant_fibers Q h)

lemma map_normalizedCount_eq_normalizedCount_of_constant_fibers
    {α β : Type*}
    [Fintype α] [Fintype β] [Nonempty β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (f : α → β) (k : ℕ)
    (hk : k ≠ 0)
    (hf : ∀ y, Fintype.card { x // f x = y } = k) :
    Measure.map f (((Fintype.card α : ENNReal)⁻¹) • Measure.count) =
      (((Fintype.card β : ENNReal)⁻¹) • Measure.count) := by
  rw [Measure.map_smul, map_count_eq_smul_count_of_constant_fibers (f := f) (k := k) (hf := hf),
    smul_smul]
  have hcard : Fintype.card α = Fintype.card β * k :=
    card_eq_card_mul_of_constant_fibers (f := f) (k := k) hf
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hk
  have hk_top : (k : ℝ≥0∞) ≠ ⊤ := by simp
  have hβ_nat : 0 < Fintype.card β := Fintype.card_pos_iff.mpr inferInstance
  have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hβ_nat)
  have hβ_top : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := by simp
  have hscale :
      ((Fintype.card α : ENNReal)⁻¹) * k = (Fintype.card β : ENNReal)⁻¹ := by
    rw [hcard, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl hβ0) (Or.inr hk0)]
    rw [mul_assoc]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (ENNReal.inv_mul_cancel_right
        (a := (Fintype.card β : ENNReal)⁻¹) (b := (k : ENNReal)) hk0 hk_top)
  simp [hscale]

/-- Probability-level uniformity on the corrected evaluation range, assuming the
    expected finite-linear-map fiber condition.

    This is the natural replacement target for old ambient full-space
    uniformity: prove constant fibers for `restrictedEvaluationMapToRange Q h`,
    then this theorem turns the normalized pushforward into the uniform
    probability measure on the actual image. -/
theorem evaluationRangeProbabilityMeasure_eq_uniform_of_constant_fibers
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (k : ℕ) (hk : k ≠ 0)
    (h_fibers : ∀ y : EvaluationRange Q h,
      Fintype.card { r : PolynomialsDegreeLt p h //
        restrictedEvaluationMapToRange Q h r = y } = k) :
    evaluationRangeProbabilityMeasure Q h =
      uniformEvaluationRangeProbabilityMeasure Q h := by
  exact map_normalizedCount_eq_normalizedCount_of_constant_fibers
    (f := restrictedEvaluationMapToRange Q h) (k := k) hk h_fibers

/-- Unconditional probability-level uniformity on the corrected evaluation range.

    The constant-fiber proof above is the finite rank-nullity argument specialized
    to the range-valued evaluation map: all fibers are translates of the zero
    fiber. -/
theorem evaluationRangeProbabilityMeasure_eq_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] :
    evaluationRangeProbabilityMeasure Q h =
      uniformEvaluationRangeProbabilityMeasure Q h := by
  let k := Fintype.card { r : PolynomialsDegreeLt p h //
      restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h }
  apply evaluationRangeProbabilityMeasure_eq_uniform_of_constant_fibers Q h k
  · exact restrictedEvaluationMapToRange_zero_fiber_card_ne_zero Q h
  · exact restrictedEvaluationMapToRange_constant_fibers Q h

/-- Uniform counting measure on the evaluation space is invariant under the affine change
of variables from `evaluationAffineEquiv`. -/
lemma map_uniformEvaluationMeasure_affine_eq
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    Measure.map (evaluationAffineEquiv H w Q h_nonzero) (uniformEvaluationMeasure Q) =
      uniformEvaluationMeasure Q := by
  simpa [uniformEvaluationMeasure] using
    (map_count_eq_of_equiv (evaluationAffineEquiv H w Q h_nonzero))

/-- Randomized witness evaluation is plain evaluation followed by the affine bijection. -/
lemma randomizedWitnessEvaluationMeasure_eq_map_evaluationMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationMeasure H w Q h =
      Measure.map (evaluationAffineEquiv H w Q h_nonzero) (evaluationMeasure Q h) := by
  rw [randomizedWitnessEvaluationMeasure, evaluationMeasure, Measure.map_map
    Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Count-measure analogue of `randomizedWitnessEvaluationProbabilityMeasure_eq_map_range`. -/
lemma randomizedWitnessEvaluationMeasure_eq_map_range
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationMeasure H w Q h =
      Measure.map
        (fun y : EvaluationRange Q h =>
          evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
        (evaluationRangeMeasure Q h) := by
  calc
    randomizedWitnessEvaluationMeasure H w Q h
        = Measure.map (evaluationAffineEquiv H w Q h_nonzero)
            (evaluationMeasure Q h) := by
              exact randomizedWitnessEvaluationMeasure_eq_map_evaluationMeasure H w Q h h_nonzero
    _ = Measure.map (evaluationAffineEquiv H w Q h_nonzero)
          (Measure.map (EvaluationRange.inclusion Q h) (evaluationRangeMeasure Q h)) := by
            rw [evaluationMeasure_eq_map_evaluationRangeMeasure Q h]
    _ = Measure.map
        (fun y : EvaluationRange Q h =>
          evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
        (evaluationRangeMeasure Q h) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl

/-- Count-measure randomized witness law using the corrected range model. The
    scalar is the zero-fiber size of the finite evaluation map. -/
theorem randomizedWitnessEvaluationMeasure_eq_smul_uniformRangeAmbient
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationMeasure H w Q h =
      ((Fintype.card { r : PolynomialsDegreeLt p h //
        restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } : ℕ) : ℝ≥0∞) •
        Measure.map (EvaluationRange.inclusion Q h)
          (Measure.count : Measure (EvaluationRange Q h)) := by
  let k : ℝ≥0∞ :=
    ((Fintype.card { r : PolynomialsDegreeLt p h //
      restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } : ℕ) : ℝ≥0∞)
  calc
    randomizedWitnessEvaluationMeasure H w Q h
        = Measure.map
            (fun y : EvaluationRange Q h =>
              evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
            (evaluationRangeMeasure Q h) := by
              exact randomizedWitnessEvaluationMeasure_eq_map_range H w Q h h_nonzero
    _ = Measure.map
            (fun y : EvaluationRange Q h =>
              evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
            (k • Measure.count) := by
              rw [evaluationRangeMeasure_eq_smul_count Q h]
    _ = k • Measure.map
            (fun y : EvaluationRange Q h =>
              evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
            (Measure.count : Measure (EvaluationRange Q h)) := by
              rw [Measure.map_smul]
    _ = k • Measure.map (EvaluationRange.inclusion Q h)
            (Measure.map (evaluationAffineRangeMap H w Q h h_reduce h_nonzero)
              (Measure.count : Measure (EvaluationRange Q h))) := by
              rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
              congr 2
              funext y
              exact (evaluationAffineRangeMap_val H w Q h h_reduce h_nonzero y).symm
    _ = k • Measure.map (EvaluationRange.inclusion Q h)
            (Measure.count : Measure (EvaluationRange Q h)) := by
              rw [map_count_EvaluationRange_affine_eq H w Q h h_reduce h_nonzero]

/-- Count-measure witness independence using the corrected range model and the
    degree-reduction target. -/
theorem witness_independence_of_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationMeasure H w1 Q h =
      randomizedWitnessEvaluationMeasure H w2 Q h := by
  have h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0 := by
    intro q
    exact vanishingPoly_eval₂_ne_zero_of_not_mem_image H
      (galoisClosure_disjoint_from_trace_image H Q h_disjoint q q.property)
  calc
    randomizedWitnessEvaluationMeasure H w1 Q h
        = ((Fintype.card { r : PolynomialsDegreeLt p h //
            restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } : ℕ) : ℝ≥0∞) •
            Measure.map (EvaluationRange.inclusion Q h)
              (Measure.count : Measure (EvaluationRange Q h)) := by
              exact randomizedWitnessEvaluationMeasure_eq_smul_uniformRangeAmbient
                H w1 Q h h_reduce h_nonzero
    _ = randomizedWitnessEvaluationMeasure H w2 Q h := by
              symm
              exact randomizedWitnessEvaluationMeasure_eq_smul_uniformRangeAmbient
                H w2 Q h h_reduce h_nonzero

/-- Count-measure witness independence from the paper-shaped degree budget
    `e * |Q| ≤ h`. This is the concrete replacement for passing an abstract
    `EvaluationRangeDegreeReduction` hypothesis. -/
theorem witness_independence_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationMeasure H w1 Q h =
      randomizedWitnessEvaluationMeasure H w2 Q h := by
  exact witness_independence_of_degreeReduction H w1 w2 Q h
    (evaluationRangeDegreeReduction_of_card_mul_le Q h h_card) h_disjoint

/-- Probability analogue: randomized witness evaluation is plain evaluation
    followed by the affine bijection. -/
lemma randomizedWitnessEvaluationProbabilityMeasure_eq_map_evaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationProbabilityMeasure H w Q h =
      Measure.map (evaluationAffineEquiv H w Q h_nonzero) (evaluationProbabilityMeasure Q h) := by
  rw [randomizedWitnessEvaluationProbabilityMeasure, evaluationProbabilityMeasure, Measure.map_map
    Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- The normalized randomized witness law is the pushforward of the corrected
    range-valued randomizer law through the affine map into the ambient
    evaluation space. -/
lemma randomizedWitnessEvaluationProbabilityMeasure_eq_map_range
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationProbabilityMeasure H w Q h =
      Measure.map
        (fun y : EvaluationRange Q h =>
          evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
        (evaluationRangeProbabilityMeasure Q h) := by
  calc
    randomizedWitnessEvaluationProbabilityMeasure H w Q h
        = Measure.map (evaluationAffineEquiv H w Q h_nonzero)
            (evaluationProbabilityMeasure Q h) := by
              exact randomizedWitnessEvaluationProbabilityMeasure_eq_map_evaluationProbabilityMeasure
                H w Q h h_nonzero
    _ = Measure.map (evaluationAffineEquiv H w Q h_nonzero)
          (Measure.map (EvaluationRange.inclusion Q h) (evaluationRangeProbabilityMeasure Q h)) := by
            rw [evaluationProbabilityMeasure_eq_map_evaluationRangeProbabilityMeasure Q h]
    _ = Measure.map
        (fun y : EvaluationRange Q h =>
          evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
        (evaluationRangeProbabilityMeasure Q h) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl

/-- With degree reduction on `Q̄`, the normalized randomized witness law is the
    ambient pushforward of the uniform probability measure on the corrected
    evaluation range. This is the range-model replacement for the old ambient
    full-space uniformity bridge. -/
theorem randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationProbabilityMeasure H w Q h =
      Measure.map (EvaluationRange.inclusion Q h)
        (uniformEvaluationRangeProbabilityMeasure Q h) := by
  calc
    randomizedWitnessEvaluationProbabilityMeasure H w Q h
        = Measure.map
            (fun y : EvaluationRange Q h =>
              evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
            (evaluationRangeProbabilityMeasure Q h) := by
              exact randomizedWitnessEvaluationProbabilityMeasure_eq_map_range H w Q h h_nonzero
    _ = Measure.map
            (fun y : EvaluationRange Q h =>
              evaluationAffineEquiv H w Q h_nonzero (EvaluationRange.inclusion Q h y))
            (uniformEvaluationRangeProbabilityMeasure Q h) := by
              rw [evaluationRangeProbabilityMeasure_eq_uniform Q h]
    _ = Measure.map (EvaluationRange.inclusion Q h)
            (Measure.map (evaluationAffineRangeMap H w Q h h_reduce h_nonzero)
              (uniformEvaluationRangeProbabilityMeasure Q h)) := by
              rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
              congr 1
              funext y
              exact (evaluationAffineRangeMap_val H w Q h h_reduce h_nonzero y).symm
    _ = Measure.map (EvaluationRange.inclusion Q h)
            (uniformEvaluationRangeProbabilityMeasure Q h) := by
              rw [map_uniformEvaluationRangeProbabilityMeasure_affine_eq H w Q h
                h_reduce h_nonzero]

/-- Probability-level witness independence on the ambient evaluation space, using
    the corrected range model and degree-reduction target instead of the old
    ambient full-space uniformity bridge. -/
theorem witness_independence_probability_of_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationProbabilityMeasure H w1 Q h =
      randomizedWitnessEvaluationProbabilityMeasure H w2 Q h := by
  have h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0 := by
    intro q
    exact vanishingPoly_eval₂_ne_zero_of_not_mem_image H
      (galoisClosure_disjoint_from_trace_image H Q h_disjoint q q.property)
  calc
    randomizedWitnessEvaluationProbabilityMeasure H w1 Q h
        = Measure.map (EvaluationRange.inclusion Q h)
            (uniformEvaluationRangeProbabilityMeasure Q h) := by
              exact randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient
                H w1 Q h h_reduce h_nonzero
    _ = randomizedWitnessEvaluationProbabilityMeasure H w2 Q h := by
              symm
              exact randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient
                H w2 Q h h_reduce h_nonzero

/-- Probability-level witness independence from the paper-shaped degree budget
    `e * |Q| ≤ h`. -/
theorem witness_independence_probability_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationProbabilityMeasure H w1 Q h =
      randomizedWitnessEvaluationProbabilityMeasure H w2 Q h := by
  exact witness_independence_probability_of_degreeReduction H w1 w2 Q h
    (evaluationRangeDegreeReduction_of_card_mul_le Q h h_card) h_disjoint

/-! ## Legacy Ambient-Space Helpers

The lemmas below are preserved for backward compatibility with existing consumers.
They operate on the full ambient `EvaluationSpace Q` rather than the corrected
`EvaluationRange Q h` used by the main theorem path.

New code should use the `EvaluationRange`-based theorems:
- `witness_independence_of_degreeReduction`
- `witness_independence_of_card_mul_le`
- `witness_independence_probability_of_degreeReduction`

These legacy helpers take explicit ambient equality hypotheses rather than using
the corrected range formulation directly.
-/

namespace LegacyAmbient

/-- Legacy ambient-space helper: downstream of a supplied ambient equality
`evaluationMeasure Q h = uniformEvaluationMeasure Q`, the randomized witness
measure is uniform once the affine change of variables is bijective on the
ambient evaluation space.

The main Lemma 1 (Extension field evaluation) path uses range-valued uniformity
instead of this ambient full-space statement.

Deprecated: Use `randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient`
with the corrected `EvaluationRange` formulation. -/
theorem randomizedEval_eq_uniform_of_nonzero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationMeasure H w Q h = uniformEvaluationMeasure Q := by
  calc
    randomizedWitnessEvaluationMeasure H w Q h
      = Measure.map (evaluationAffineEquiv H w Q h_nonzero) (evaluationMeasure Q h) := by
          exact randomizedWitnessEvaluationMeasure_eq_map_evaluationMeasure H w Q h h_nonzero
    _ = Measure.map (evaluationAffineEquiv H w Q h_nonzero) (uniformEvaluationMeasure Q) := by
          rw [evaluationMeasure_eq_uniform Q h h_card h_eval_uniform]
    _ = uniformEvaluationMeasure Q := by
          exact map_uniformEvaluationMeasure_affine_eq H w Q h_nonzero

/-- Legacy ambient-space independence theorem: for q ∉ H, the distribution of ŵ(q) is uniform
    and independent of w(q).

    Proof strategy: first show that randomized witness evaluation is plain evaluation
    followed by a pointwise affine equivalence on `EvaluationSpace Q`. Then use
    the supplied ambient equality `evaluationMeasure Q h = uniformEvaluationMeasure Q`
    together with invariance of counting measure under equivalences to transport
    uniformity through that affine change of variables.
    -/
theorem randomizedEval_eq_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationMeasure H w Q h = uniformEvaluationMeasure Q := by
  apply randomizedEval_eq_uniform_of_nonzero H w Q h h_card h_eval_uniform
  intro q
  exact vanishingPoly_eval₂_ne_zero_of_not_mem_image H
    (galoisClosure_disjoint_from_trace_image H Q h_disjoint q q.property)

/-- Witness independence: Any two witnesses produce the same evaluation distribution.
    This is the formal statement that the distribution does not depend on w. -/
theorem witness_independence
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationMeasure H w1 Q h =
    randomizedWitnessEvaluationMeasure H w2 Q h := by
  -- PROOF: Both equal uniformEvaluationMeasure by randomizedEval_eq_uniform
  have h1 : randomizedWitnessEvaluationMeasure H w1 Q h = uniformEvaluationMeasure Q :=
    randomizedEval_eq_uniform H w1 Q h h_card h_eval_uniform h_disjoint
  have h2 : randomizedWitnessEvaluationMeasure H w2 Q h = uniformEvaluationMeasure Q :=
    randomizedEval_eq_uniform H w2 Q h h_card h_eval_uniform h_disjoint
  rw [h1, h2]

end LegacyAmbient

end IndependenceTheorem

/-! ## Reed-Solomon Code Infrastructure

Adapted from ZkLinalg (github.com/anthonyrepetto/zk-linalg),
which contains a complete formalization of Reed-Solomon codes.
The key insight is that polynomial evaluation at distinct points
can be viewed as matrix multiplication with a Vandermonde matrix.
When evaluation points are distinct, this matrix has full rank,
which gives us surjectivity of the evaluation map.

Reference: "Succinct Proofs and Linear Algebra" (Evans–Angeris, eprint.iacr.org/2023/1478)
-/

section ReedSolomonCodes

variable {F : Type*} [Field F] [DecidableEq F]

/-- Reed–Solomon matrix: entry (i,j) is (αs i)^j.
    This is the transpose of the Vandermonde matrix used for polynomial evaluation.
    When we multiply this matrix by a coefficient vector, we get evaluations. -/
def reedSolomonMatrix {m n : ℕ} (αs : Fin m → F) : Matrix (Fin m) (Fin n) F :=
  fun i j => (αs i) ^ (j : ℕ)

/-- The linear code generated by G has minimum distance at least d. Equivalently,
    every nonzero codeword Gx has Hamming weight ≥ d (at least d non-zero positions).

    For Reed-Solomon codes, the Singleton bound gives d ≥ m - n + 1.
    When evaluation points are distinct, we achieve this bound. -/
def codeHasDistanceAtLeast {m n : ℕ} (G : Matrix (Fin m) (Fin n) F) (d : ℕ) : Prop :=
  ∀ x : (Fin n → F), x ≠ 0 →
    (Finset.univ.filter (fun i : Fin m => Matrix.mulVec G x i ≠ 0)).card ≥ d

/-- Zero-position bound from code distance: if G has distance at least d, then for any
    nonzero message y, at most m - d rows of G are orthogonal to y.

    Equivalently, the zero-set of G · y has cardinality ≤ m - d.

    This is the key lemma for proving that Vandermonde matrices have full rank
    when evaluation points are distinct - if too many evaluations were zero,
    the polynomial would have too many roots. -/
lemma zero_positions_card_le_of_distance
    {m n : ℕ} (G : Matrix (Fin m) (Fin n) F) {d : ℕ}
    (hG : codeHasDistanceAtLeast G d)
    (y : Fin n → F) (hy : y ≠ 0) :
    (Finset.univ.filter (fun j : Fin m => Matrix.mulVec G y j = 0)).card ≤ m - d := by
  -- Use the filter_card_add_filter_neg_card_eq_card lemma directly
  have h_card : (Finset.univ.filter (fun j => Matrix.mulVec G y j = 0)).card +
      (Finset.univ.filter (fun j => ¬(Matrix.mulVec G y j = 0))).card = m := by
    simp [Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_univ]
  have h_pos : (Finset.univ.filter (fun j => Matrix.mulVec G y j ≠ 0)).card ≥ d := hG y hy
  have h_neg_eq : (Finset.univ.filter (fun j => ¬(Matrix.mulVec G y j = 0))).card =
      (Finset.univ.filter (fun j => Matrix.mulVec G y j ≠ 0)).card := by
    have h_sets_eq : Finset.filter (fun j => ¬(Matrix.mulVec G y j = 0)) Finset.univ =
        Finset.filter (fun j => Matrix.mulVec G y j ≠ 0) Finset.univ := by
      ext j
      simp
    rw [h_sets_eq]
  rw [h_neg_eq] at h_card
  omega

/-- Helper lemma: For distinct evaluation points, a nonzero polynomial of degree < n
    has at most n-1 roots. This is the fundamental reason why Reed-Solomon codes work.

    This combines:
    1. The evaluation points are distinct (via h_inj)
    2. A nonzero polynomial has at most deg(f) roots (Polynomial.card_le_degree_of_subset_roots)
    3. Therefore at most deg(f) evaluation points can be roots -/
lemma card_eval_zero_le_natDegree_of_injective
    {m : ℕ} (αs : Fin m → F) (h_inj : Function.Injective αs)
    (f : Polynomial F) (hf : f ≠ 0) :
    (Finset.univ.filter (fun i : Fin m => Polynomial.eval (αs i) f = 0)).card ≤ f.natDegree := by
  exact (Finset.card_image_of_injOn fun _ _ _ _ h => h_inj h).symm.trans_le
    (Polynomial.card_le_degree_of_subset_roots fun _ ha => by
      obtain ⟨_, hi, rfl⟩ := Finset.mem_image.1 ha
      simp [Polynomial.mem_roots hf, (Finset.mem_filter.1 hi).2])

/-- Reed–Solomon distance bound: every nonzero codeword has Hamming weight ≥ m - n + 1.

    This is the famous Singleton bound for Reed-Solomon codes, achieved with equality.

    Proof sketch:
    - A codeword is G · x where x is a coefficient vector
    - This equals (f(αs 0), ..., f(αs (m-1))) for polynomial f with coefficients x
    - Since deg(f) ≤ n-1, f has at most n-1 roots (when f ≠ 0)
    - Therefore at most n-1 positions can be zero
    - So at least m - (n-1) = m - n + 1 positions are nonzero

    This gives us the key property: when n ≤ m and evaluation points are distinct,
    the Reed-Solomon matrix has full column rank (distance ≥ 1 means no nonzero
    codeword is all zeros, so nullspace = {0}). -/
lemma reed_solomon_distance
    {m n : ℕ} (h_mn : n ≤ m)
    (αs : Fin m → F) (h_inj : Function.Injective αs) :
    codeHasDistanceAtLeast (reedSolomonMatrix (m:=m) (n:=n) αs) (m - n + 1) := by
  cases n with
  | zero =>
    intro x hx
    exact (hx (by ext j; exact Fin.elim0 j)).elim
  | succ k =>
    intro x hx
    -- Construct the polynomial from coefficients x
    let f : Polynomial F :=
      ∑ j : Fin (k + 1), Polynomial.C (x j) * (Polynomial.X : Polynomial F) ^ (j : ℕ)
    -- Key: evaluating the matrix at point i equals evaluating the polynomial
    have h_eval : ∀ i : Fin m,
        Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=k+1) αs) x i
          = Polynomial.eval (αs i) f := by
      intro i
      have hx1 :
          Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=k+1) αs) x i
            = ∑ j : Fin (k+1), (αs i) ^ (j : ℕ) * x j := by
        simp [Matrix.mulVec, reedSolomonMatrix, dotProduct]
      have hx2 : ∑ j : Fin (k+1), (αs i) ^ (j : ℕ) * x j
            = ∑ j : Fin (k+1), x j * (αs i) ^ (j : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro j _; simp [mul_comm]
      have hx3 :
          Polynomial.eval (αs i) f
            = ∑ j : Fin (k+1), x j * (αs i) ^ (j : ℕ) := by
        simp [f, Polynomial.eval_finset_sum, Polynomial.eval_C, Polynomial.eval_X,
              Polynomial.eval_pow, Polynomial.eval_mul]
      calc
        Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=k+1) αs) x i
            = ∑ j : Fin (k+1), (αs i) ^ (j : ℕ) * x j := hx1
        _ = ∑ j : Fin (k+1), x j * (αs i) ^ (j : ℕ) := hx2
        _ = Polynomial.eval (αs i) f := by simpa using hx3.symm
    -- Prove f ≠ 0 when x ≠ 0 (since some coefficient is nonzero)
    have hf_ne : f ≠ 0 := by
      obtain ⟨j0, hj0⟩ : ∃ j : Fin (k + 1), x j ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hx (funext (by intro j; simp [hall j]))
      have hcoeff : f.coeff (j0 : ℕ) = x j0 := by
        have hsum : f.coeff (j0 : ℕ) = ∑ i : Fin (k + 1), if (j0 : ℕ) = (i : ℕ) then x i else 0 := by
          simp [f, Polynomial.finset_sum_coeff]
        rw [hsum]
        rw [Finset.sum_eq_single j0]
        · simp
        · intro i _ hi; simp [show (j0 : ℕ) ≠ (i : ℕ) from fun h => hi (Fin.val_injective h.symm)]
        · simp
      intro hf0
      have : f.coeff (j0 : ℕ) = 0 := by
        simpa using congrArg (fun p : Polynomial F => p.coeff (j0 : ℕ)) hf0
      exact hj0 (by simpa [hcoeff] using this)
    -- Prove degree of f ≤ k
    have hdeg : f.natDegree ≤ k := by
      -- Use the natDegree_le_iff_coeff_eq_zero lemma which states:
      -- natDegree f ≤ k ↔ ∀ N, k < N → f.coeff N = 0
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hNk
      -- For N > k, the coefficient is 0 since we only sum up to k
      have hcoeff_sum : f.coeff N = ∑ j : Fin (k+1), if N = (j : ℕ) then x j else 0 := by
        simp [f, Polynomial.finset_sum_coeff]
      have hall_zero : ∀ j : Fin (k+1), (if N = (j : ℕ) then x j else 0 : F) = 0 := by
        intro j
        have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.is_lt
        have hNe : (N : ℕ) ≠ (j : ℕ) := ne_of_gt (lt_of_le_of_lt hj hNk)
        simp [hNe]
      rw [hcoeff_sum]
      simp [hall_zero]
    -- Now count zeros and apply the root bound
    set Z : Finset (Fin m) :=
      Finset.univ.filter (fun i : Fin m =>
        Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=k+1) αs) x i = 0) with hZ
    set U : Finset (Fin m) :=
      Finset.univ.filter (fun i : Fin m =>
        Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=k+1) αs) x i ≠ 0) with hU
    have h_card_zeros_le :
      (Finset.univ.filter (fun i : Fin m =>
        Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=k+1) αs) x i = 0)).card
        ≤ f.natDegree := by
      simpa [h_eval] using
        (card_eval_zero_le_natDegree_of_injective (αs := αs) (h_inj := h_inj)
          (f := f) (hf := hf_ne))
    have hZ_le_k : Z.card ≤ k := by
      have : Z.card ≤ f.natDegree := by simpa [Z] using h_card_zeros_le
      exact this.trans hdeg
    have h_partition :=
      (Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m =>
          Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=k+1) αs) x i = 0))
    have hZ_U : Z.card + U.card = m := by
      simpa [Z, U, Fintype.card_fin] using h_partition
    have hU_eq : U.card = m - Z.card := by
      have : U.card + Z.card = m := by simpa [Nat.add_comm] using hZ_U
      exact Nat.eq_sub_of_add_eq this
    have h_nonzero_ge : U.card ≥ m - k := by
      have : m - k ≤ m - Z.card := Nat.sub_le_sub_left hZ_le_k m
      simpa [hU_eq] using this
    have h_arith : m - k = m - (k + 1) + 1 := by
      have h1 : m - k = Nat.succ m - Nat.succ k := by simp
      have h2 : Nat.succ m - (k + 1) = Nat.succ (m - (k + 1)) := by
        have hk1m : k + 1 ≤ m := h_mn
        simpa [Nat.succ_eq_add_one] using (Nat.succ_sub (m := m) (n := k + 1) hk1m)
      calc
        m - k = Nat.succ m - (k + 1) := by simp [Nat.succ_eq_add_one]
        _ = Nat.succ (m - (k + 1)) := h2
        _ = m - (k + 1) + 1 := rfl
    simpa [U, h_arith] using h_nonzero_ge

/-- The evaluation map using reedSolomonMatrix is surjective when the dimension
    (number of coefficients) is at least the number of evaluation points, and points
    are distinct.

    The Reed-Solomon matrix is m × n (m evaluation points, n coefficients).
    When n ≥ m and points are distinct, the matrix has full row rank (rank = m),
    making the linear map surjective onto F^m.

    **Proof strategy**: Use the rank-nullity theorem. For a linear map f: F^n → F^m:
    - dim(ker f) + dim(im f) = n
    - We show dim(ker f) = n - m (kernel has dimension n - m)
    - Therefore dim(im f) = m (full rank, surjective)

    The kernel consists of polynomials of degree < n that vanish at all m points.
    Since a nonzero polynomial of degree < n can have at most n - 1 roots,
    and we're requiring vanishing at m points, when m ≤ n the kernel has
    dimension exactly n - m (the space of polynomials divisible by Π(X - αs i)). -/
lemma reedSolomonMatrix_surjective
    {m n : ℕ} (h_mn : m ≤ n)
    (αs : Fin m → F) (h_inj : Function.Injective αs) :
    Function.Surjective (fun (x : Fin n → F) => Matrix.mulVec (reedSolomonMatrix (m:=m) (n:=n) αs) x) := by
  -- Use Lagrange interpolation from LagrangeCode.lean
  -- The evaluation code using Vandermonde matrix is surjective when n ≥ m

  -- Convert distinctness to the format needed by evalCode_surjective_of_le
  have hDistinct : ∀ i j : Fin m, i ≠ j → αs i ≠ αs j := by
    intro i j hne h_eq
    exact hne (h_inj h_eq)

  -- Apply the Lagrange interpolation surjectivity theorem
  intro y
  have h_surj := evalCode_surjective_of_le (F := F) αs hDistinct h_mn
  rcases h_surj y with ⟨x, hx⟩
  use x
  -- The goal is: (fun x => Matrix.mulVec (reedSolomonMatrix αs) x) x = y
  -- Unfold the function application in the goal
  change Matrix.mulVec (reedSolomonMatrix αs) x = y
  -- We need to show that (evalCode αs) ⇀ₑ x = Matrix.mulVec (reedSolomonMatrix αs) x
  have h_eq : (evalCode αs) ⇀ₑ x = Matrix.mulVec (reedSolomonMatrix αs) x := by
    rw [evalCode_encode_eq_eval, eval_vec_eq_vandermonde_mul]
    . funext i
      simp [reedSolomonMatrix, vandermonde, Mat.mulVec_apply]
  -- From hx we have (fun x => (evalCode αs) ⇀ₑ x) x = y, which simplifies to (evalCode αs) ⇀ₑ x = y
  have hx_simplified : (evalCode αs) ⇀ₑ x = y := by
    simpa using hx
  -- Now connect everything
  rw [← h_eq]
  exact hx_simplified

end ReedSolomonCodes

section StatementPredicates

/-! ## Predicates for Theorem Statements

These structures provide convenient predicates for use in the main theorems.
They encapsulate the key properties: uniformity and independence.
-/

/-- The corrected statement that randomized witness evaluations are uniformly
    distributed over the base-field evaluation range.

    This is the paper-level uniformity target. It deliberately does not state
    equality with `uniformEvaluationMeasure Q` on the full ambient function
    space, since base-field polynomial evaluations generally occupy only the
    Frobenius-compatible range `EvaluationRange Q h`. -/
structure EvaluationsUniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] : Prop where
  /-- The paper-shaped degree budget ensuring degree reduction on the Galois closure. -/
  h_degree_budget : e * Q.card ≤ h
  /-- The randomized witness probability law is the ambient pushforward of the
      uniform probability measure on the corrected evaluation range. -/
  h_uniform :
    randomizedWitnessEvaluationProbabilityMeasure H w Q h =
      Measure.map (EvaluationRange.inclusion Q h)
        (uniformEvaluationRangeProbabilityMeasure Q h)

/-- Range-uniformity of randomized witness evaluations from the concrete
    paper-shaped degree budget `e * |Q| ≤ h`. -/
theorem evaluationsUniform_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    EvaluationsUniform H w Q h := by
  have h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0 := by
    intro q
    exact vanishingPoly_eval₂_ne_zero_of_not_mem_image H
      (galoisClosure_disjoint_from_trace_image H Q h_disjoint q q.property)
  exact
    { h_degree_budget := h_card
      h_uniform := randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient
        H w Q h (evaluationRangeDegreeReduction_of_card_mul_le Q h h_card) h_nonzero }

/-- The statement that evaluations are independent of the witness.
    This means any two witnesses produce the same distribution. -/
structure EvaluationsIndependent
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] : Prop where
  /-- The cardinality condition -/
  h_card_le : (galoisClosure Q).card ≤ h
  /-- The disjointness condition ensuring v_H(q) ≠ 0 -/
  h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))
  /-- Witness independence: equal distributions for any two witnesses -/
  h_independent :
    ∀ (w1 w2 : Polynomial (ZMod p)),
      randomizedWitnessEvaluationMeasure H w1 Q h =
      randomizedWitnessEvaluationMeasure H w2 Q h

end StatementPredicates

end ZkStarks.Prob
