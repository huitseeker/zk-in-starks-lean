module
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Count
public section
@[expose] section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace ZkStarks.FiniteLaw

variable {A B : Type*}

/-- Uniform sampling on a nonempty finite type, with normalization in its type. -/
def uniform [Fintype A] [Nonempty A] : PMF A :=
  PMF.ofFintype (fun _ => (Fintype.card A : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Connect finite PMF sampling to the existing algebraic counting proofs. -/
lemma uniform_toMeasure [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    (uniform (A := A)).toMeasure = (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count := by
  apply Measure.ext_of_singleton
  intro a
  simp [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), uniform]

/-- On a discrete countable source, PMF sequencing agrees with measure bind.
No measurability or normalization assumptions are needed by the PMF law. -/
lemma toMeasure_bind [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (p : PMF A) (f : A → PMF B) :
    (p.bind f).toMeasure = p.toMeasure.bind (fun a => (f a).toMeasure) := by
  ext s hs : 1
  rw [PMF.toMeasure_bind_apply _ _ s hs,
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable']
  apply tsum_congr
  intro a
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), mul_comm]

end ZkStarks.FiniteLaw
