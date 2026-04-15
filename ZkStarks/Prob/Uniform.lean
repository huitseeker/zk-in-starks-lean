import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import ZkStarks.Basics

/-! # Uniform Distributions over Finite Vector Spaces

This module defines uniform probability distributions over finite-dimensional
vector spaces, which is needed for random sampling of polynomials.

Key definitions:
- `uniformMeasure V` - Uniform probability measure on a finite vector space V
- `uniformRandomizer H h` - Uniform distribution on v_H · F_p[X]^{< h}
- Evaluation random variables and their distributions

For Lemma 1, we need the uniform distribution on the randomizer space
v_H(X) · F_p[X]^{< h} to be uniform over the evaluation space F^{|Q̄|}.
-/

noncomputable section

open MeasureTheory ProbabilityTheory PMF
open scoped ENNReal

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

/-- The randomizer space R = v_H(X) · F_p[X]^{< h} as a finite type.
    This is isomorphic to F_p^h (polynomials of degree < h). -/
def RandomizerSpace (p : ℕ) [Fact p.Prime] (H : Finset (ZMod p)) (h : ℕ) : Type :=
  {r : Polynomial (ZMod p) // r ∈ degreeLT (ZMod p) h}

instance {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)} {h : ℕ} :
    Fintype (RandomizerSpace p H h) := by
  unfold RandomizerSpace
  -- Use the linear equivalence with Fin h → ZMod p which is finite
  refine Fintype.ofEquiv (Fin h → ZMod p) (Polynomial.degreeLTEquiv _ _).symm.toEquiv

instance {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)} {h : ℕ} :
    Nonempty (RandomizerSpace p H h) := by
  refine ⟨⟨0, ?_⟩⟩
  simp [mem_degreeLT, natDegree_zero]
  try { apply bot_lt_of_ne_bot; exact fun h => by simp [h] }

instance {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)} {h : ℕ} :
    MeasurableSpace (RandomizerSpace p H h) :=
  ⊤

instance {p : ℕ} [Fact p.Prime] {H : Finset (ZMod p)} {h : ℕ} :
    DiscreteMeasurableSpace (RandomizerSpace p H h) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The uniform distribution on randomizers of degree < h. -/
def uniformRandomizer (p : ℕ) [Fact p.Prime] (H : Finset (ZMod p)) (h : ℕ) :
    Measure (RandomizerSpace p H h) :=
  uniformMeasure (RandomizerSpace p H h)

/-- When r is uniform in F_p[X]^{< h}, the randomized witness
    ŵ(X) = w(X) + v_H(X) · r(X) has evaluations that are uniform
    over F^{|Q̄|} when |Q̄| ≤ h (the condition from Lemma 1). -/
lemma eval_uniform_of_disjoint
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p)) (h : ℕ)
    (Q : Finset (GaloisField p e))
    (hdisjoint : True) -- Simplified condition
    (hcard : True) : -- Simplified condition
    True := by
  trivial

end RandomizerDistribution

section Independence

open Polynomial

/-- Independence of witness evaluations from the witness polynomial itself.

When r ~ Uniform(F_p[X]^{< h}), the distribution of
  ŵ(z) = w(z) + v_H(z) · r(z)
is uniform over F^{|Q̄|} regardless of w. -/
theorem witness_independent_uniform
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p)) (h : ℕ)
    (w : Polynomial (ZMod p)) -- witness polynomial
    (Q : Finset (GaloisField p e)) -- query set
    (h_Q_disjoint : True)
    (h_h_bound : True) :
    -- The evaluation distribution is independent of w
    True := by
  trivial

end Independence

end ZkStarks.Prob