import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Set.Lattice

/-! # Probabilistic Implication

This module formalizes the calculus of probabilistic implication used in
the paper, adapted from the splat architecture.

Key definitions:
- `ProbImpEv μ A B p` - Event-level: A ⟹[μ]_(p) B means μ(A ∩ Bᶜ) ≤ p
- `ProbImp μ r s P Q p` - Random-variable level implication

This matches §1.4 of the paper on probabilistic reasoning.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ZkStarks.Prob

/-- Event-level probabilistic implication: `A ⟹[μ]_(p) B` means
`μ (A ∩ Bᶜ) ≤ p`. This is exactly the definition in §1.4 of the paper. -/
def ProbImpEv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) (p : ℝ≥0∞) : Prop :=
  μ (A ∩ Bᶜ) ≤ p

notation:50 A " ⟹[" μ "]_(" p ")" B => ProbImpEv μ A B p

/-- Random-variable-level wrapper: `P ⟹[μ; r ⇒ s]_(p) Q` expands to the
event version on `{ω | P (r ω)}` and `{ω | Q (s ω)}`. -/
def ProbImp {Ω α β : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Ω → α) (s : Ω → β)
    (P : α → Prop) (Q : β → Prop) (p : ℝ≥0∞) : Prop :=
  ProbImpEv μ ({ω | P (r ω)}) ({ω | Q (s ω)}) p

notation:50 P " ⟹[" μ "; " r " ⇒ " s "].(" p ")" Q =>
  ProbImp μ r s P Q p

/-- If `p = 0`, probabilistic implication is almost-sure implication. -/
lemma zero_iff {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Set Ω} :
    (A ⟹[μ]_((0 : ℝ≥0∞)) B) ↔ μ (A ∩ Bᶜ) = 0 := by
  constructor
  · intro h; exact le_antisymm h bot_le
  · intro h; exact le_of_eq h

/-- Deterministic implication as a zero-error probabilistic implication. -/
lemma of_subset {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Set Ω} (hAB : A ⊆ B) :
    A ⟹[μ]_((0 : ℝ≥0∞)) B := by
  have h_empty : A ∩ Bᶜ = (∅ : Set Ω) := by
    ext ω
    constructor
    · intro hω
      exact (hω.2 (hAB hω.1)).elim
    · intro hω
      exact hω.elim
  simp [ProbImpEv, h_empty]

/-- Reflexivity of probabilistic implication with zero error. -/
lemma refl {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} :
    A ⟹[μ]_((0 : ℝ≥0∞)) A :=
  of_subset (Set.Subset.refl A)

/-- Increase the allowed error budget. -/
lemma mono_error {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Set Ω} {p q : ℝ≥0∞}
    (h : A ⟹[μ]_(p) B) (hpq : p ≤ q) :
    A ⟹[μ]_(q) B :=
  le_trans h hpq

/-- Chaining (union bound): if `A ⇒ₚ B` and `B ⇒_{p'} C` then `A ⇒_{p+p'} C`. -/
lemma chain {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C : Set Ω} {p p' : ℝ≥0∞}
    (h₁ : A ⟹[μ]_(p) B) (h₂ : B ⟹[μ]_(p') C) :
    A ⟹[μ]_(p + p') C := by
  have hsubset : A ∩ Cᶜ ⊆ (A ∩ Bᶜ) ∪ (B ∩ Cᶜ) := by grind
  calc
    μ (A ∩ Cᶜ)
        ≤ μ ((A ∩ Bᶜ) ∪ (B ∩ Cᶜ)) := measure_mono hsubset
    _ ≤ μ (A ∩ Bᶜ) + μ (B ∩ Cᶜ)     := measure_union_le _ _
    _ ≤ p + p'                       := add_le_add h₁ h₂

/-- Union bound for proving two postconditions from the same precondition. -/
lemma inter_right {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C : Set Ω} {p p' : ℝ≥0∞}
    (hB : A ⟹[μ]_(p) B) (hC : A ⟹[μ]_(p') C) :
    A ⟹[μ]_(p + p') (B ∩ C) := by
  have hsubset : A ∩ (B ∩ C)ᶜ ⊆ (A ∩ Bᶜ) ∪ (A ∩ Cᶜ) := by grind
  calc
    μ (A ∩ (B ∩ C)ᶜ)
        ≤ μ ((A ∩ Bᶜ) ∪ (A ∩ Cᶜ)) := measure_mono hsubset
    _ ≤ μ (A ∩ Bᶜ) + μ (A ∩ Cᶜ) := measure_union_le _ _
    _ ≤ p + p' := add_le_add hB hC

/-- Strengthen the right-hand event when the current precondition plus current
postcondition deterministically implies the stronger event. -/
lemma weaken_right_on {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C : Set Ω} {p : ℝ≥0∞}
    (h : A ⟹[μ]_(p) B) (hABC : A ∩ B ⊆ C) :
    A ⟹[μ]_(p) C := by
  have hsubset : A ∩ Cᶜ ⊆ A ∩ Bᶜ := by
    intro ω hω
    refine ⟨hω.1, ?_⟩
    intro hB
    exact hω.2 (hABC ⟨hω.1, hB⟩)
  exact le_trans (measure_mono hsubset) h

/-- Contrapositive (same randomness): `A ⇒ₚ B` implies `Bᶜ ⇒ₚ Aᶜ`. -/
lemma contrapositive {Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Set Ω} {p : ℝ≥0∞}
    (h : A ⟹[μ]_(p) B) :
    Bᶜ ⟹[μ]_(p) Aᶜ := by
  -- `Bᶜ ∩ A = A ∩ Bᶜ`, so the bound is identical.
  simpa [ProbImpEv, Set.inter_comm] using h

/-- Conjunction rule (deterministic `Q`) under independence:
If `A ⇒ₚ Q` and `B ⇒_{p'} Q`, with `A` independent of `B`, then
`(A ∩ B) ⇒_{p*p'} Q`. -/
lemma conj_of_indep_const {Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Set Ω} {Q : Prop} [Decidable Q]
    {p p' : ℝ≥0∞}
    (hA : A ⟹[μ]_(p) {_ω | Q})
    (hB : B ⟹[μ]_(p') {_ω | Q})
    (h_ind : IndepSet A B μ) :
    (A ∩ B) ⟹[μ]_((p * p')) {_ω | Q} := by
  classical
  by_cases hQ : Q
  · -- If `Q` is true, the failure event is empty.
    have hQtrue : ({ω | Q} : Set Ω) = Set.univ := by
      ext ω; simp [hQ]
    simp [ProbImpEv, hQtrue, Set.compl_univ, measure_empty]
  · -- If `Q` is false, the failure event is `A ∩ B`.
    have hQfalse : ({ω | Q} : Set Ω) = (∅ : Set Ω) := by
      ext ω; simp [hQ]
    have hA' : μ A ≤ p := by
      simpa [ProbImpEv, hQfalse, Set.compl_empty, Set.inter_univ] using hA
    have hB' : μ B ≤ p' := by
      simpa [ProbImpEv, hQfalse, Set.compl_empty, Set.inter_univ] using hB
    have hAB : μ (A ∩ B) = μ A * μ B := by
      simpa using (h_ind.measure_inter_eq_mul)
    calc
      μ ((A ∩ B) ∩ {ω | Q}ᶜ)
          = μ (A ∩ B) := by simp [hQfalse]
      _ = μ A * μ B := hAB
      _ ≤ p * p' := by
        refine mul_le_mul hA' hB' ?_ ?_
        · exact bot_le
        · exact bot_le

end ZkStarks.Prob
