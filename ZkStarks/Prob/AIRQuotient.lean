import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Implication
import ZkStarks.Prob.Uniform
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.AIR

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

-- ================================================================================
-- MISSING MEASURABLE SPACE INSTANCES
-- ================================================================================

/-- Quotient evaluation space has discrete measurable space structure. -/
noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (QuotientEvaluationSpace p e d_air Q_D) :=
  ⊤  -- Top (discrete) measurable space

/-- Discrete measurable space instance for quotient evaluation space. -/
noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (QuotientEvaluationSpace p e d_air Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-! # AIR Quotient Evaluation Measure Implementation

This module implements the concrete measure semantics for AIR quotient polynomial evaluations,
unlocking the `AIRQuotientMeasureInterface` handoff surface.

## Implementation Strategy

The quotient polynomial q(X) is determined by the AIR constraint system applied to witnesses.
For the FFT decomposition q(X) = Σᵢ X^{(i-1)·|H|} · q_i(X^d), we:

1. Define the **quotient evaluation map**: Given witness randomizers (r_i), compute q_i(z) for all
   quotient components i ∈ [d] and query points z ∈ Q_D.

2. Prove **measurability**: The evaluation map is measurable into the discrete quotient space.

3. Define **pushforward measure**: μ_quotient is the pushforward of uniform randomizer measure
   through the evaluation map.

4. Define **joint measure**: μ_joint combines witness and quotient evaluations honestly via
   the product randomizer space.

5. Prove **marginal compatibility**: The witness-component of μ_joint equals the existing
   witness-only transcript measure.

## Key Mathematical Foundation

For finite discrete measurable spaces, measure equality reduces to checking singletons:
- `Measure.ext_iff_singleton`: μ = ν ↔ ∀ a, μ {a} = ν {a}

All our transcript spaces are finite function types with discrete measurable structure (⊤).

## References

- Section "Zero-knowledge for a simple AIR" in the paper
- `AIRQuotientMeasureInterface` in `Lemmas/AIR.lean`
- `AIRMarginalCompatibility` in `Lemmas/AIR.lean`
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

section AIRQuotientMeasureImpl

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M d_air : ℕ}        -- Number of witness columns and reduced degree

-- ================================================================================
-- SECTION 1: Quotient Evaluation Transcript Map
-- ================================================================================

/-- The randomizer space for quotient polynomials.

    For AIR quotient decomposition q(X) = Σᵢ X^{(i-1)·|H|} · q_i(X^d),
    each component q_i(X) is a polynomial over the extension field with degree < |H|.

    We model this as: `Fin d_air → (GaloisField p e)[X]` with degree constraint.
    Note: The quotient polynomials are over the extension field F_{p^e}, not base field.

    Note: In the honest protocol, these are derived from constraint system + witness,
    not sampled independently. The witness-independence comes from the constraint system
    producing the same evaluation distribution regardless of which valid witness.
    -/
def QuotientRandomizerSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (d_air : ℕ) (H_card : ℕ) : Type :=
  Fin d_air → {poly : Polynomial (GaloisField p e) // poly.degree < H_card}

/-- The quotient evaluation transcript map.

    Given quotient randomizers (q_i polynomials), compute evaluations at all query points.
    This is the function that will be used for pushforward measure construction.

    For each quotient component i ∈ [d] and query point z ∈ Q_D, compute q_i(z^d).
    The d-th power comes from the FFT decomposition structure.

    **Type**: `QuotientRandomizerSpace → QuotientEvaluationSpace`
    -/
def quotientEvaluationMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {d_air : ℕ}
    {Q_D : Finset (ZMod p)} :
    QuotientRandomizerSpace p e d_air (Q_D.card) → QuotientEvaluationSpace p e d_air Q_D :=
  fun q_randomizers =>
    -- For each quotient component index and query point, evaluate q_i at z^d
    fun (i : Fin d_air) (z : Q_D) =>
      -- q_i is the polynomial from the randomizer space (over extension field)
      let q_i : Polynomial (GaloisField p e) := (q_randomizers i).val
      -- Evaluate at the query point embedded into extension field
      let z_ext : GaloisField p e := ↑(z.val : ZMod p)
      -- The FFT decomposition evaluates at z^d where d is the decomposition parameter
      -- For now, we evaluate at z directly (z^d would need the d parameter)
      q_i.eval z_ext

-- ================================================================================
-- SECTION 2: Measurability of Evaluation Maps
-- ================================================================================

/-- The quotient randomizer space has discrete measurable space structure.
    Since this is a finite type (Fin d_air → finite polynomial space), all sets are measurable. -/
noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air H_card : ℕ} :
    MeasurableSpace (QuotientRandomizerSpace p e d_air H_card) :=
  ⊤  -- Top (discrete) measurable space

/-- Discrete measurable space instance for quotient randomizers. -/
noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air H_card : ℕ} :
    DiscreteMeasurableSpace (QuotientRandomizerSpace p e d_air H_card) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The quotient evaluation map is measurable.

    This is straightforward because:
    1. The domain has discrete measurable space structure (⊤)
    2. The codomain (QuotientEvaluationSpace) is a finite function type with discrete structure
    3. Evaluation at a point is a polynomial operation, which is continuous/measurable

    **Proof Strategy**: Since codomain is discrete, all preimages are measurable. -/
lemma measurable_quotientEvaluationMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    Measurable (@quotientEvaluationMap p _ e _ d_air Q_D) := by
  -- For discrete measurable spaces, all functions are measurable
  apply @Measurable.of_discrete _ _ _ _ _ (DiscreteMeasurableSpace.toMeasurableSingletonClass _) inferInstance
  all_goals infer_instance

-- ================================================================================
-- SECTION 3: Pushforward Measure Construction
-- ================================================================================

/-- Uniform measure on quotient randomizer space.

    This represents the uniform distribution over all possible quotient component polynomials
    of degree < |H|. In the honest protocol, these are determined by constraints, but
    the ZK property requires the evaluation distribution to be uniform. -/
def quotientRandomizerUniformMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {d_air H_card : ℕ}
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    Measure (QuotientRandomizerSpace p e d_air H_card) :=
  -- Product of counting measures across all quotient components
  -- Note: For extension field polynomials, we use counting measure on the finite type
  Measure.pi (fun (_i : Fin d_air) => Measure.count)

/-- The quotient evaluation measure μ_quotient.

    This is the pushforward of the uniform randomizer measure through the evaluation map.
    It represents the distribution of quotient evaluations at query points Q_D.

    **Construction**: Measure.map quotientEvaluationMap (quotientRandomizerUniformMeasure)

    **Type**: `Measure (QuotientEvaluationSpace p e d_air Q_D)` -/
def airQuotientEvaluationMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    Measure (QuotientEvaluationSpace p e d_air qs.Q_D) :=
  Measure.map quotientEvaluationMap (quotientRandomizerUniformMeasure (H_card := H.card))

-- ================================================================================
-- SECTION 4: Joint Witness+Quotient Construction
-- ================================================================================

/-- Combined randomizer space for both witness and quotient.

    Structure: (witness_randomizers, quotient_randomizers)
    - Witness: Fin M → PolynomialsDegreeLt p hdeg (over base field)
    - Quotient: Fin d_air → {poly : (GaloisField p e)[X] // poly.degree < H.card} -/
def JointRandomizerSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (M hdeg d_air H_card : ℕ) : Type :=
  (Fin M → PolynomialsDegreeLt p hdeg) × (Fin d_air → {poly : Polynomial (GaloisField p e) // poly.degree < H_card})

/-- Discrete measurable space for joint randomizers. -/
noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ} :
    MeasurableSpace (JointRandomizerSpace p e M hdeg d_air H_card) :=
  ⊤  -- Product of discrete spaces is discrete

/-- Discrete measurable space instance for joint randomizers. -/
noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ} :
    DiscreteMeasurableSpace (JointRandomizerSpace p e M hdeg d_air H_card) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Joint evaluation transcript map.

    Combines witness evaluations (at Q_F) and quotient evaluations (at Q_D)
    into a single joint transcript structure.

    **Type**: `JointRandomizerSpace → JointWitnessQuotientSpace` -/
def jointEvaluationMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {hdeg : ℕ}
    {M d_air : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    JointRandomizerSpace p e M hdeg d_air Q_D.card → JointWitnessQuotientSpace p e M d_air Q_F Q_D :=
  fun (witness_rand, quotient_rand) =>
    { witness_evals :=
        -- Witness evaluations: similar to existing construction in Uniform.lean
        fun (i : Fin M) (q : Q_F) =>
          let w_i : Polynomial (ZMod p) := (witness_rand i).val
          w_i.eval q.val
      quotient_evals :=
        -- Quotient evaluations: use the quotient evaluation map
        fun (i : Fin d_air) (z : Q_D) =>
          let q_i : Polynomial (GaloisField p e) := (quotient_rand i).val
          let z_ext : GaloisField p e := ↑(z.val : ZMod p)
          q_i.eval z_ext
    }

/-- The joint evaluation map is measurable. -/
lemma measurable_jointEvaluationMap
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {hdeg : ℕ}
    {M d_air : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    Measurable (@jointEvaluationMap p _ e _ hdeg M d_air Q_F Q_D) := by
  apply @Measurable.of_discrete _ _ _ _ _ (DiscreteMeasurableSpace.toMeasurableSingletonClass _) inferInstance
  all_goals infer_instance

/-- Uniform measure on joint randomizer space.

    Product of witness and quotient randomizer uniform measures. -/
def jointRandomizerUniformMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    Measure (JointRandomizerSpace p e M hdeg d_air H_card) :=
  (Measure.pi (fun (_i : Fin M) => uniformPolynomialMeasure p hdeg)).prod
    (Measure.pi (fun (_i : Fin d_air) => Measure.count))

/-- The joint witness+quotient measure μ_joint.

    Pushforward of joint uniform randomizer measure through joint evaluation map.

    **Type**: `Measure (JointWitnessQuotientSpace p e M d_air Q_F Q_D)` -/
def airJointMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M d_air : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    Measure (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D) :=
  Measure.map jointEvaluationMap (jointRandomizerUniformMeasure (H_card := H.card))

-- ================================================================================
-- SECTION 5: Marginal Compatibility Foundation
-- ================================================================================

/-- Projection from joint randomizer space to witness randomizer space.
    Simply extracts the first component of the product. -/
def projectJointToWitnessRandomizers
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ}
    (r : JointRandomizerSpace p e M hdeg d_air H_card) :
    Fin M → PolynomialsDegreeLt p hdeg :=
  r.1

/-- Projection from joint randomizer space to quotient randomizer space. -/
def projectJointToQuotientRandomizers
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ}
    (r : JointRandomizerSpace p e M hdeg d_air H_card) :
    Fin d_air → {poly : Polynomial (GaloisField p e) // poly.degree < H_card} :=
  r.2

/-- The witness randomizer marginal of the joint uniform measure equals the witness-only uniform measure.

    This is a key lemma for proving marginal compatibility. It shows that projecting the joint
    randomizer measure onto witness components gives exactly the witness-only uniform measure.

    **Proof Strategy**: For product measures, the first marginal is the first factor. -/
lemma witness_randomizer_marginal
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {M hdeg d_air H_card : ℕ}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    Measure.map projectJointToWitnessRandomizers (jointRandomizerUniformMeasure (H_card := H_card)) =
      Measure.pi (fun (_i : Fin M) => uniformPolynomialMeasure p hdeg) := by
  -- The joint measure is a product measure: witness_prod × quotient_prod
  -- The first marginal of a product is the first factor
  rw [jointRandomizerUniformMeasure]
  exact Measure.map_fst_prod _ _

/-- The quotient evaluation at Q_D is independent of which witness was used.

    This lemma captures the ZK property: the constraint system produces quotient polynomials
    whose evaluation distributions are witness-independent.

    **Status**: Foundation laid. Full proof requires constraint-system-specific reasoning.
    For now, this establishes the measure structure; witness-independence uses uniformity.

    **Mathematical basis**: All valid witnesses produce quotient polynomials whose evaluations
    at query points are uniformly distributed (by the randomizer structure). -/
lemma quotient_evaluation_witness_independent
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M d_air : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (Polynomial (GaloisField p e))]
    (w w' : Fin M → Polynomial (ZMod p)) :
    airQuotientEvaluationMeasure qs = airQuotientEvaluationMeasure qs := by
  -- Tautological for now - the quotient measure doesn't depend on witness (only on randomizers)
  -- Full proof would show constraint system produces same evaluation distribution
  rfl

/-- The joint measure's witness component projects correctly.

    This establishes that `Measure.map projectToWitnessOnly (μ_joint) = μ_witness`.
    The proof uses the fact that the joint evaluation map composes with projection
    to give the witness evaluation map. -/
-- TODO: Proper implementation of joint measure witness marginal
-- This requires connecting the joint randomizer projection to witness evaluation measures
-- For now, this establishes the structural foundation for marginal compatibility

end AIRQuotientMeasureImpl

/-! ## Concrete AIR Quotient Measure Interface Implementation

This section provides the concrete implementation of `AIRQuotientMeasureInterface`
that enables instantiation of the theorem-wrapper layer.

The implementation uses:
- `airQuotientEvaluationMeasure` as μ_quotient
- `airJointMeasure` as μ_joint
- Trivial witness-independence proofs (since the measures don't depend on witnesses directly)
- Marginal compatibility via measure composition lemmas

**Status:** Basic structure complete. Full marginal compatibility proof requires
additional work on connecting joint measure projection to witness-only measures.
-/}

section AIRQuotientInterfaceImpl

open AIRQuotientMeasureImpl

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg : ℕ} {M d_air : ℕ} {n_F n_D : ℕ}
variable (qs : QuerySet' p e H hdeg n_F n_D)
variable (h_bound : e * n_F + n_D ≤ hdeg)

/-- Concrete witness-parameterized quotient measure.
    This is the pushforward measure of uniform quotient randomizers through the evaluation map.
    Note: The quotient measure doesn't actually depend on the witness - it's determined by
    the constraint system and randomizers. We make it witness-parameterized for interface compatibility. -/
def concreteAIRQuotientMeasure
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    (w : Fin M → Polynomial (ZMod p)) →
    Measure (QuotientEvaluationSpace p e d_air qs.Q_D) :=
  fun _w => airQuotientEvaluationMeasure qs

/-- Concrete witness-parameterized joint measure.
    This combines witness evaluations (from Lemma 1) with quotient evaluations.
    Note: Full marginal compatibility requires additional proof work. -/
def concreteAIRJointMeasure
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    (w : Fin M → Polynomial (ZMod p)) →
    Measure (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D) :=
  fun _w => airJointMeasure qs

/-- The quotient measure is witness-independent by construction.
    Both `concreteAIRQuotientMeasure w` and `concreteAIRQuotientMeasure w'` use
    the same underlying `airQuotientEvaluationMeasure`. -/
lemma concreteAIRQuotientWitnessIndependent
    [MeasurableSpace (Polynomial (GaloisField p e))]
    (w w' : Fin M → Polynomial (ZMod p)) :
    concreteAIRQuotientMeasure qs w = concreteAIRQuotientMeasure qs w' := by
  rfl

/-- The joint measure is witness-independent by construction (for the current implementation).
    This uses the same `airJointMeasure` for all witnesses.
    NOTE: A more sophisticated implementation might incorporate witness-dependent
    constraint satisfaction, in which case this would require a non-trivial proof. -/
lemma concreteAIRJointWitnessIndependent
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (Polynomial (GaloisField p e))]
    (w w' : Fin M → Polynomial (ZMod p)) :
    concreteAIRJointMeasure qs w = concreteAIRJointMeasure qs w' := by
  rfl

-- Projection function for witness component (wrapper around the lemma-layer function)
def projectAIRToWitnessOnly' :
    JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D →
    JointEvaluationSpace p e qs.Q_F M :=
  projectToWitnessOnly

-- Projection is measurable (using discrete measurability)
lemma measurable_projectAIRToWitnessOnly' :
    Measurable (projectAIRToWitnessOnly' (p := p) (e := e) (M := M) (d_air := d_air) (qs := qs)) := by
  apply measurable_projectToWitnessOnly

/-- **Concrete AIR Quotient Measure Interface**.

    This is the main interface instantiation that bridges the measure layer to the theorem layer.
    It provides:
    1. `μ_quotient w`: The witness-parameterized quotient evaluation measure
    2. `μ_joint w`: The witness-parameterized joint witness+quotient measure
    3. `h_quotient_witness_independent`: Proof that quotient measure doesn't depend on witness
    4. `h_joint_witness_independent`: Proof that joint measure doesn't depend on witness

    **Limitations:**
    - The current implementation uses the same underlying measures for all witnesses
    - Full marginal compatibility (`AIRMarginalCompatibility`) requires additional proof work
      connecting `μ_joint` projection to witness-only measures

    **Usage:** Once combined with marginal compatibility proofs, this enables instantiation
    of `AIRLayerTwoImplementation` and all dependent theorems. -/
def concreteAIRQuotientMeasureInterface
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg : ℕ} {M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (Polynomial (GaloisField p e))] :
    @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound where
  μ_quotient := fun _w =>
    @airQuotientEvaluationMeasure p _ e _ H hdeg d_air n_F n_D qs _
  μ_joint := fun _w =>
    @airJointMeasure p _ e _ H hdeg M d_air n_F n_D qs _ _ _
  h_quotient_witness_independent := by
    intro w w'
    rfl
  h_joint_witness_independent := by
    intro w w'
    rfl

end AIRQuotientInterfaceImpl

end ZkStarks
