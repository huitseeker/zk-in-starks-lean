module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.UniformOn
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public section
@[expose] section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZkStarks.Prob

/-! ## Product Uniformity Helpers

These lemmas are adapted from the local `splat` development. They isolate the
finite-product facts needed for later joint-distribution arguments without
touching the current `Uniform.lean` bottlenecks.
-/

/-- Uniform measure on a cylinder set over `Fin m × Fin n` depends only on the
first coordinate and agrees with the corresponding one-coordinate uniform
measure. -/
theorem uniform_product_cylinder {m n : ℕ} [NeZero m] [NeZero n]
    (S₁ : Set (Fin m)) :
    uniformOn (Set.univ : Set (Fin m × Fin n)) { p | p.1 ∈ S₁ } =
      uniformOn (Set.univ : Set (Fin m)) S₁ := by
  have hS : MeasurableSet S₁ := by simp
  have hProd : MeasurableSet (S₁ ×ˢ (Set.univ : Set (Fin n))) := by
    simpa using hS.prod MeasurableSet.univ
  rw [ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ]
  rw [show { p : Fin m × Fin n | p.1 ∈ S₁ } = S₁ ×ˢ (Set.univ : Set (Fin n)) from by
    ext p
    simp]
  rw [Measure.count_apply hProd, Set.encard_prod, Measure.count_apply hS]
  simp
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := by simp
  have hcancel : (n : ℝ≥0∞)⁻¹ * (↑S₁.encard * n) = ↑S₁.encard := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (ENNReal.inv_mul_cancel_right (a := (↑S₁.encard : ℝ≥0∞)) (b := (n : ℝ≥0∞)) hn0 hn_top)
  calc
    ((m : ℝ≥0∞) * n)⁻¹ * (↑S₁.encard * n)
      = ((m : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹) * (↑S₁.encard * n) := by
          rw [ENNReal.mul_inv (Or.inl hm0) (Or.inr hn0)]
    _ = (m : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞)⁻¹ * (↑S₁.encard * n)) := by simp [mul_assoc]
    _ = (m : ℝ≥0∞)⁻¹ * ↑S₁.encard := by rw [hcancel]

/-- A bound on the first-coordinate marginal lifts to the corresponding
product-cylinder event. -/
theorem uniform_product_first_coord_bound {m n : ℕ} [NeZero m] [NeZero n]
    (P : Fin m → Prop) (p : ℝ≥0∞)
    (h : uniformOn (Set.univ : Set (Fin m)) { i | P i } ≤ p) :
    uniformOn (Set.univ : Set (Fin m × Fin n)) { ω | P ω.1 } ≤ p := by
  have hcyl :
      uniformOn (Set.univ : Set (Fin m × Fin n)) { ω | P ω.1 } =
        uniformOn (Set.univ : Set (Fin m)) { i | P i } := by
    simpa only [Set.mem_ofPred_eq] using
      uniform_product_cylinder (m := m) (n := n) { i : Fin m | P i }
  rw [hcyl]
  exact h

/-- The coordinate marginal of a finite product probability measure is the
corresponding factor measure. -/
theorem pi_map_eval_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    Measure.map (Function.eval i) (Measure.pi μ) = μ i := by
  exact (MeasureTheory.measurePreserving_eval (μ := μ) i).map_eq

/-- Product probability measures on a finite function space are determined by their
coordinate marginals. This is the exact product-measure version of the stronger
arbitrary-joint-distribution principle that remains assumed elsewhere. -/
theorem pi_eq_of_map_eval_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, Measure.map (Function.eval i) (Measure.pi μ) = Measure.map (Function.eval i) (Measure.pi ν)) :
    Measure.pi μ = Measure.pi ν := by
  have hfactor : ∀ i, μ i = ν i := by
    intro i
    calc
      μ i = Measure.map (Function.eval i) (Measure.pi μ) := by
        symm
        exact pi_map_eval_eq μ i
      _ = Measure.map (Function.eval i) (Measure.pi ν) := h i
      _ = ν i := pi_map_eval_eq ν i
  have hμν : μ = ν := funext hfactor
  simp [hμν]

/-- For finite product probability measures, equality of full measures is equivalent
to equality of all coordinate marginals. -/
theorem pi_eq_iff_map_eval_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.pi μ = Measure.pi ν ↔
      ∀ i, Measure.map (Function.eval i) (Measure.pi μ) = Measure.map (Function.eval i) (Measure.pi ν) := by
  constructor
  · intro h i
    simp [h]
  · exact pi_eq_of_map_eval_eq μ ν

end ZkStarks.Prob
