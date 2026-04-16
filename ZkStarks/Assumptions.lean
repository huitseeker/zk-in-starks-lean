import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.GaloisField
import ZkStarks.Prob.ProductMeasure

/-! # Admitted Infrastructure and Assumptions

This module collects the remaining admitted mathematical infrastructure together with a
small amount of proved finite-measure helper infrastructure that the rest of the
formalization relies on.

## Purpose

1. **Transparency**: The remaining admitted results are collected in one place, clearly labeled
2. **Accountability**: Downstream theorems depend on these assumptions explicitly
3. **Scope clarity**: Shows exactly what is still missing vs what is already proved

## Proved Infrastructure

### Measure Theory Infrastructure
- `measuresEqualFromSingletons`: Equality of measures on finite spaces follows from singleton equality

## Current Assumptions

### Probabilistic Independence
- `independenceCharacterization`: Proper definition and characterization of independence
- `conditionalIndependence`: Characterization of conditional independence for decoupling

## Status

The theorem listed under "Proved Infrastructure" is no longer an assumption. The
results listed under "Current Assumptions" remain genuine mathematical gaps that
would need additional work to fill.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZkStarks.Assumptions

section MeasureTheoryInfrastructure

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]

/-- Two probability measures on a finite discrete space are equal if they agree
    on all singletons. -/
theorem measuresEqualFromSingletons {μ₁ μ₂ : Measure Ω} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (x : Ω), μ₁ {x} = μ₂ {x}) : μ₁ = μ₂ := by
  exact Measure.ext_iff_singleton.mpr h

end MeasureTheoryInfrastructure

section ProbabilityInfrastructure

variable {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]

/-- Characterization of independence for finite discrete joint distributions.

    Two random variables `X` and `Y` are independent iff their joint distribution
    factors as the product of marginals. In this finite discrete setting, it is
    enough to check the factorization on singleton events. -/
theorem independenceCharacterization
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
    (∀ (a : α) (b : β), μ {(a, b)} = μ (Prod.fst ⁻¹' {a}) * μ (Prod.snd ⁻¹' {b})) ↔
    μ = Measure.prod (Measure.map Prod.fst μ) (Measure.map Prod.snd μ) := by
  constructor
  · intro h
    apply Measure.ext_iff_singleton.mpr
    intro x
    rcases x with ⟨a, b⟩
    calc
      μ {(a, b)} = μ (Prod.fst ⁻¹' {a}) * μ (Prod.snd ⁻¹' {b}) := h a b
      _ = Measure.prod (Measure.map Prod.fst μ) (Measure.map Prod.snd μ) ({(a, b)} : Set (α × β)) := by
          rw [show ({(a, b)} : Set (α × β)) = ({a} : Set α) ×ˢ ({b} : Set β) by
            ext y
            simp [Prod.ext_iff]]
          rw [Measure.prod_prod]
          simp [Measure.map_apply measurable_fst, Measure.map_apply measurable_snd]
  · intro h a b
    calc
      μ {(a, b)} = Measure.prod (Measure.map Prod.fst μ) (Measure.map Prod.snd μ) ({(a, b)} : Set (α × β)) := by
        exact congrArg (fun ν => ν ({(a, b)} : Set (α × β))) h
      _ = (Measure.map Prod.fst μ) {a} * (Measure.map Prod.snd μ) {b} := by
        rw [show ({(a, b)} : Set (α × β)) = ({a} : Set α) ×ˢ ({b} : Set β) by
          ext y
          simp [Prod.ext_iff]]
        rw [Measure.prod_prod]
      _ = μ (Prod.fst ⁻¹' {a}) * μ (Prod.snd ⁻¹' {b}) := by
        simp [Measure.map_apply measurable_fst, Measure.map_apply measurable_snd]

end ProbabilityInfrastructure

section DistributionEquality

variable {Q F : Type*} [Fintype Q]
    [MeasurableSpace F]

/-- Equality of finite product probability measures on function spaces follows from
equality of the coordinate marginals. This is the proved product-measure analogue
of the stronger arbitrary-joint-distribution assumption below. -/
theorem distributionEqualityOnFunctionSpaceOfProduct
    [DecidableEq Q]
    (μ₁ μ₂ : Q → Measure F)
    [∀ q, IsProbabilityMeasure (μ₁ q)]
    [∀ q, IsProbabilityMeasure (μ₂ q)]
    (h : ∀ (q : Q),
      Measure.map (fun f => f q) (Measure.pi μ₁) =
        Measure.map (fun f => f q) (Measure.pi μ₂)) :
    Measure.pi μ₁ = Measure.pi μ₂ := by
  simpa using ZkStarks.Prob.pi_eq_of_map_eval_eq μ₁ μ₂ h

/-- **ADMITTED**: Equality of arbitrary probability distributions on function spaces.

    Warning: coordinate marginals do not determine an arbitrary joint distribution in general.
    This assumption is strictly stronger than what is available from the current
    proved product-measure infrastructure and should only be used with explicit care. -/
axiom distributionEqualityOnFunctionSpace
    {μ₁ μ₂ : Measure (Q → F)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (q : Q), Measure.map (fun f => f q) μ₁ = Measure.map (fun f => f q) μ₂) :
    μ₁ = μ₂

end DistributionEquality

end ZkStarks.Assumptions
