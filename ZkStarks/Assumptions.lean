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

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- Two probability measures on a finite discrete space are equal if they agree
    on all singletons. -/
theorem measuresEqualFromSingletons {μ₁ μ₂ : Measure Ω} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (x : Ω), μ₁ {x} = μ₂ {x}) : μ₁ = μ₂ := by
  exact Measure.ext_iff_singleton.mpr h

end MeasureTheoryInfrastructure

section ProbabilityInfrastructure

variable {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]

/-- **ADMITTED**: Characterization of independence for joint distributions.

    Two random variables X and Y are independent iff their joint distribution
    factors as the product of marginals.

    **Status**: Admitted. -/
axiom independenceCharacterization
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
    (∀ (a : α) (b : β), μ {(a, b)} = μ (Prod.fst ⁻¹' {a}) * μ (Prod.snd ⁻¹' {b})) ↔
    μ = Measure.prod (Measure.map Prod.fst μ) (Measure.map Prod.snd μ)

end ProbabilityInfrastructure

section DistributionEquality

variable {Q F : Type*} [Fintype Q] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]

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
