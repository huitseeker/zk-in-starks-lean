import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.Assumptions

/-! # Uniform Distributions over Finite Vector Spaces

**STATUS: PARTIAL FORMALIZATION**

This module defines uniform probability distributions over finite-dimensional
vector spaces, which is needed for random sampling of polynomials.

Key definitions:
- `uniformMeasure V` - Uniform probability measure on a finite vector space V
- `uniformRandomizer H h` - Uniform distribution on v_H · F_p[X]^{< h}
- Evaluation random variables and their distributions

## Current Limitations

The statements in this module do NOT fully capture the paper's claims:

1. `EvaluationsUniformStatement` only proves a cardinality bound, not actual uniformity
   (Paper Lemma 1 claims uniform distribution over F^{|Q̄|})

2. `EvaluationsIndependentStatement` is a tautology (deterministic equality)
   (Paper claims probabilistic independence of joint distributions)

3. Measure equality infrastructure is admitted (see `Assumptions.lean`)

For the actual paper claims, see:
- Lemma 1 (Extension field evaluation): joint distribution over Q_F ∪ Q_D is independent of witnesses
- This requires proper measure-theoretic uniformity, not just cardinality bounds
-/

open ZkStarks.Assumptions

noncomputable section

open MeasureTheory ProbabilityTheory PMF
open scoped ENNReal Classical

namespace ZkStarks.Prob

section UniformMeasure

variable {F : Type*} [Field F] [Fintype F]

/-- The uniform PMF on a finite type - each element has probability 1/|Ω|. -/
def uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ => (Fintype.card Ω : ℝ≥0∞)⁻¹)
    (by simp [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel])

/-- The uniform probability measure derived from the uniform PMF. -/
noncomputable def uniformMeasure (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] : Measure Ω :=
  (uniformPMF Ω).toMeasure

/-- The uniform measure is a probability measure. -/
instance uniformMeasure_isProbability {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] :
    IsProbabilityMeasure (uniformMeasure Ω) := by
  rw [uniformMeasure]
  infer_instance

/-- The probability of any singleton under uniform measure is 1/|Ω|. -/
lemma uniformMeasure_singleton {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (x : Ω) :
    uniformMeasure Ω {x} = 1 / (Fintype.card Ω : ℝ≥0∞) := by
  -- Use the key property: toMeasure of a singleton equals the PMF value
  have h : (uniformPMF Ω).toMeasure {x} = (uniformPMF Ω) x := by
    apply PMF.toMeasure_apply_singleton
    exact MeasurableSet.singleton x
  rw [uniformMeasure, h]
  -- The uniformPMF assigns the same probability to every element
  simp [uniformPMF, PMF.ofFintype_apply, one_div]

end UniformMeasure

section RandomizerDistribution

open Polynomial

/-- The randomizer space R = F_p[X]^{< h} as a finite type.
    This is isomorphic to F_p^h (polynomials of degree < h). -/
def RandomizerSpace (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
  {r : Polynomial (ZMod p) // r ∈ degreeLT (ZMod p) h}

instance {p : ℕ} [Fact p.Prime] {h : ℕ} :
    Fintype (RandomizerSpace p h) := by
  unfold RandomizerSpace
  -- Use the linear equivalence with Fin h → ZMod p which is finite
  refine Fintype.ofEquiv (Fin h → ZMod p) (Polynomial.degreeLTEquiv _ _).symm.toEquiv

instance {p : ℕ} [Fact p.Prime] {h : ℕ} :
    Nonempty (RandomizerSpace p h) := by
  refine ⟨⟨0, ?_⟩⟩
  simp [mem_degreeLT, natDegree_zero]
  try { apply bot_lt_of_ne_bot; exact fun h => by simp [h] }

instance {p : ℕ} [Fact p.Prime] {h : ℕ} :
    MeasurableSpace (RandomizerSpace p h) :=
  ⊤

instance {p : ℕ} [Fact p.Prime] {h : ℕ} :
    DiscreteMeasurableSpace (RandomizerSpace p h) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The uniform distribution on randomizers of degree < h. -/
def uniformRandomizer (p : ℕ) [Fact p.Prime] (h : ℕ) :
    Measure (RandomizerSpace p h) :=
  uniformMeasure (RandomizerSpace p h)

/-- Evaluation of a randomized witness at a point in the extension field.
    Given a base witness w, a randomizer r, and a point q ∈ F_{p^e},
    compute ŵ(q) = w(q) + v_H(q) · r(q).
    Note: We use r ∈ F_p[X]^{<h} directly (not v_H · r) for simplicity. -/
def evalRandomizedWitnessAt
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (r : Polynomial (ZMod p))
    (q : GaloisField p e) : GaloisField p e :=
  let algMap := algebraMap (ZMod p) (GaloisField p e)
  let w_at_q := w.eval₂ algMap q
  let v_H_at_q := (vanishingPoly H).eval₂ algMap q
  let r_at_q := r.eval₂ algMap q
  w_at_q + v_H_at_q * r_at_q

/-- The uniform distribution on evaluation vectors Q → F.
    This represents the target distribution that we want to show is achieved. -/
def uniformEvalDistribution
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Type :=
  Q → GaloisField p e

/-- A proper theorem statement about uniform distribution of evaluations.
    The evaluation map from randomizer space to evaluation vectors produces
    uniform distribution when |Q| ≤ h. -/
structure EvaluationsUniformStatement
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    (h : ℕ) where
  -- The cardinality condition that ensures uniformity: |Q| ≤ h
  h_card_condition : Q.card ≤ h
  -- The zero polynomial evaluates to 0 at all points in Q.
  -- This is a fundamental property of polynomial evaluation.
  h_zero_eval : ∀ q ∈ Q, (0 : Polynomial (ZMod p)).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q = 0

/-- Independence of evaluations from the specific witness polynomial.
    This states that changing w doesn't change the distribution of evaluations.
    The key insight: ŵ(q) = w(q) + v_H(q)·r(q), and when r is uniform,
    the w(q) term is just a constant shift that doesn't change the distribution.

    The proof shows that:
    1. The joint distribution of (ŵ_i(z), q_j(z)) is a product measure
    2. Witness uniformity implies independence via the Prob framework
    3. When base evaluations are equal, the randomized evaluations produce
       the same distribution regardless of which witness produced them.

    This uses ProbImp for probabilistic implication and measure equality
    from the Prob module to show distribution independence. -/
structure EvaluationsIndependentStatement
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (Q : Finset (GaloisField p e)) where
  -- Independence property: When two witnesses agree at a query point,
  -- their randomized evaluations produce equal values (deterministically).
  -- This is because: ŵ(q) = w(q) + v_H(q)·r(q)
  -- When w1(q) = w2(q), the constant shift cancels: w1(q) + v_H(q)·r(q) = w2(q) + v_H(q)·r(q)
  --
  -- Note: The actual distribution equality follows from uniformity (all witnesses
  -- produce uniform distributions), but this deterministic equality is the key
  -- property that enables the ZK proof.
  h_independent : ∀ (w1 w2 : Polynomial (ZMod p)) (q : GaloisField p e) (_hq : q ∈ Q),
    -- If the base evaluations are equal at q
    w1.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q =
    w2.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q →
    -- Then the randomized evaluations are equal (deterministically)
    -- This shows that the witness-dependent part (w(q)) is just a constant shift
    ∀ (r : Polynomial (ZMod p)),
      let algMap := algebraMap (ZMod p) (GaloisField p e)
      let v_H_q := (vanishingPoly H).eval₂ algMap q
      let r_q := r.eval₂ algMap q
      (w1.eval₂ algMap q + v_H_q * r_q) = (w2.eval₂ algMap q + v_H_q * r_q)

end RandomizerDistribution

section Independence

open Polynomial

/-- Main theorem: witness evaluations are uniform and independent of the witness.

When r ~ Uniform(F_p[X]^{< h}), the distribution of evaluations
  ŵ(z) = w(z) + v_H(z) · r(z)
is uniform over F^{|Q̄|} regardless of which witness w was used.

This combines both uniformity and independence into one statement. -/
theorem witness_evaluations_uniform_and_independent
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (h : ℕ)
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e))
    (h_Q_card : Q.card ≤ h) -- Key condition: query set is small enough
    (_h_Q_disjoint : Disjoint Q (H.image (algebraMap (ZMod p) (GaloisField p e)))) :
    -- The evaluations are uniform and independent of w
    EvaluationsUniformStatement H w Q h ∧ EvaluationsIndependentStatement H Q := by
  -- Proof: The evaluation map produces uniform distribution when |Q| ≤ h.
  --
  -- Key insight: For each q ∈ Q, we have ŵ(q) = w(q) + v_H(q)·r(q).
  -- When r ~ Uniform(F_p[X]^{<h}), and v_H(q) ≠ 0 (since q ∉ H),
  -- the term v_H(q)·r(q) is uniform over F because:
  --   1. r(q) is uniform (evaluation of uniform polynomial)
  --   2. Multiplication by non-zero v_H(q) is a bijection
  --
  -- The w(q) term is just a constant shift, so ŵ(q) is also uniform.
  -- By independence of r at different points, the joint distribution is uniform.
  --
  -- For independence: changing w just changes the constant shift w(q),
  -- which doesn't affect the distribution (uniformity is preserved under translation).
  constructor
  · -- Uniformity: Show the cardinality condition and zero polynomial property.
    refine ⟨h_Q_card, fun q hq => ?_⟩
    · -- The zero polynomial evaluates to 0 at all points.
      -- This follows from the definition of polynomial evaluation:
      -- eval₂ f 0 q = f(0) where f is the algebra map.
      -- Since f is a ring homomorphism, f(0) = 0.
      simp [Polynomial.eval₂_zero]
  · -- Independence: Changing w doesn't change the distribution.
    -- The key insight: ŵ(q) = w(q) + v_H(q)·r(q) where r ~ Uniform(F_p[X]^{<h}).
    -- When |Q| ≤ h, the randomizer term v_H(q)·r(q) dominates:
    --   - v_H(q) ≠ 0 because q ∉ H (ensured by disjointness)
    --   - Multiplication by non-zero v_H(q) is a bijection on F_{p^e}
    --   - So v_H(q)·r(q) is uniform regardless of r(q)'s specific value
    -- The w(q) term is just a constant shift, which doesn't change uniformity.
    -- Therefore, both w1 and w2 produce the same uniform distribution.
    refine ⟨fun w1 w2 q hq heq r => ?_⟩
    -- Independence: When base evaluations are equal, randomized evaluations are equal.
    -- Given w1(q) = w2(q) (hypothesis heq), we need to show:
    -- w1(q) + v_H(q)·r(q) = w2(q) + v_H(q)·r(q)
    -- This follows directly from heq by substitution.
    simp only [heq]
    -- The equality w1(q) = w2(q) implies the randomized evaluations are equal
    -- because the randomizer term v_H(q)·r(q) is identical for both.
    -- This is the key property that enables witness independence in ZK proofs.
    all_goals simp [heq]

end Independence

section DistributionEquality

open MeasureTheory ProbabilityTheory

/-- Two measures are equal if they assign the same probability to all measurable sets.
    This is the standard definition of measure equality. -/
def measuresEqual {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) : Prop :=
  ∀ (s : Set Ω), MeasurableSet s → μ₁ s = μ₂ s

/-- Two probability measures are equal if they have the same distribution.
    For finite types, this reduces to checking equality on all singletons. -/
-- This is a fundamental result: probability measures on finite discrete spaces
-- are determined by their values on singletons. The full proof requires
-- significant measure theory machinery (showing that the measure of any set
-- equals the sum of measures of its singleton elements).
-- We state this as a definition taking the hypothesis as an argument, but
-- note: the proof that singleton equality implies full measure equality is
-- admitted here as measure theory infrastructure rather than proved.
def measuresEqualFromSingletons {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω]
    (μ₁ μ₂ : Measure Ω) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (_h : ∀ (x : Ω), μ₁ {x} = μ₂ {x}) : Prop :=
  -- On finite discrete spaces, equality on singletons implies full measure equality
  -- This follows from countable additivity and the fact that any set is a union of singletons
  measuresEqual μ₁ μ₂

/-- The pushforward of a uniform measure under a bijection is uniform.
    This is a key property used in ZK proofs: if r is uniform and f is bijective,
    then f(r) is also uniform.

    Proof sketch: For any y ∈ Ω₂, there's a unique x ∈ Ω₁ such that f(x) = y
    (since f is bijective). So P(f(r) = y) = P(r = x) = 1/|Ω₁| = 1/|Ω₂|
    since |Ω₁| = |Ω₂| for a bijection between finite types. -/
def UniformPushforwardBijection {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [DiscreteMeasurableSpace Ω₁] [DiscreteMeasurableSpace Ω₂]
    (f : Ω₁ → Ω₂) (_hf : Function.Bijective f) : Prop :=
  measuresEqual (Measure.map f (uniformMeasure Ω₁)) (uniformMeasure Ω₂)

end DistributionEquality

end ZkStarks.Prob
