module
public import ZkStarks.Lemmas.Permutation
public import ZkStarks.Lemmas.CanonicalMasking
public import ZkStarks.Prob.Finite
public section
@[expose] section

noncomputable section
open scoped Classical ENNReal
open Polynomial

namespace ZkStarks

variable {F : Type*} [Field F] {n : ℕ}

/-- Choose nonzero ratios for all regular transitions. When any transition
is muted, its multiplier can close the cycle regardless of all other rows. -/
lemma cycleMultipliers (a b : ℕ → F)
    (same : (∏ i ∈ Finset.range n, a i) = ∏ i ∈ Finset.range n, b i) :
    ∃ r : ℕ → F, (∏ i ∈ Finset.range n, r i) = 1 ∧
      ∀ i < n, a i ≠ 0 → b i ≠ 0 → r i * b i = a i := by
  let S := Finset.range n
  by_cases hit : ∃ j ∈ S, a j * b j = 0
  · obtain ⟨j, hj, he⟩ := hit
    let t := fun i => if a i * b i = 0 then 1 else a i / b i
    let u := ∏ i ∈ S.erase j, t i
    have hu : u ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      unfold t
      split
      · exact one_ne_zero
      · rename_i h
        exact div_ne_zero (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    refine ⟨fun i => if i = j then u⁻¹ else t i, ?_, ?_⟩
    · rw [← Finset.prod_erase_mul _ _ hj]
      have hp : (∏ i ∈ S.erase j, if i = j then u⁻¹ else t i) = u :=
        Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      rw [hp, ite_eq_left rfl, mul_inv_cancel₀ hu]
    · intro i _ ha hb
      have hi : i ≠ j := by rintro rfl; exact mul_ne_zero ha hb he
      simp [hi, t, ha, hb]
  · refine ⟨fun i => a i / b i, ?_, fun i _ _ hb => div_mul_cancel₀ _ hb⟩
    rw [Finset.prod_div_distrib, same, div_self]
    exact Finset.prod_ne_zero_iff.mpr fun i hi hb => hit ⟨i, hi, by rw [hb, mul_zero]⟩

/-- Global completeness on the ordered cycle x(0), ..., x(n) = x(0).
Equal product evaluations follow by reindexing a permutation. The interpolant
meets the boundary and every transition, including the wraparound row. -/
theorem mutedRunningProduct_complete (hn : 0 < n) (x : ℕ → F)
    (hinj : Set.InjOn x (Finset.range n)) (wrap : x n = x 0)
    (alpha : F) (w₁ w₂ : ℕ → F)
    (same : (∏ i ∈ Finset.range n, (alpha - w₁ i)) =
      ∏ i ∈ Finset.range n, (alpha - w₂ i)) :
    ∃ Z : F[X], Z.degree < n ∧ Z.eval (x 0) = 1 ∧
      ∀ i < n, mutedRunningProductIncrementalConstraint alpha (w₁ i) (w₂ i)
        (Z.eval (x i)) (Z.eval (x (i+1))) := by
  obtain ⟨r, hc, hr⟩ := cycleMultipliers (fun i => alpha - w₁ i) (fun i => alpha - w₂ i) same
  let z := fun j => ∏ i ∈ Finset.range j, r i
  let Z := Lagrange.interpolate (Finset.range n) x z
  have he (i : ℕ) (hi : i < n) : Z.eval (x i) = z i :=
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.mpr hi)
  refine ⟨Z, by simpa [Z] using Lagrange.degree_interpolate_lt (r := z) hinj,
    by simp [he 0 hn, z], ?_⟩
  intro i hi
  have hnext : Z.eval (x (i+1)) = z (i+1) := by
    by_cases h : i + 1 = n
    · rw [h, wrap, he 0 hn]
      simpa [z] using hc.symm
    exact he _ (by omega)
  rw [he i hi, hnext, mutedRunningProductIncrementalConstraint]
  by_cases ha : alpha - w₁ i = 0
  · simp [ha]
  by_cases hb : alpha - w₂ i = 0
  · simp [hb]
  simp only [z, Finset.prod_range_succ, mul_assoc, hr i hi ha hb, sub_self, mul_zero]

/-- One-sided event advantage, whose supremum is statistical distance.
The challenge and all non-aborted observations are kept in the coupling. -/
theorem visibleAbort_distance {V : Type*} [Fintype F] (R : Finset F)
    (μ : PMF (F × V)) (uniform : μ.map Prod.fst = FiniteLaw.uniform) :
    let honest := μ.map fun v => (v.1, if v.1 ∈ R then none else some v.2)
    let sim := μ.map fun v => (v.1, some v.2)
    (⨆ E : Set (F × Option V), honest.toOuterMeasure E - sim.toOuterMeasure E) =
      (R.card : ℝ≥0∞) / Fintype.card F := by
  let bad : Set (F × V) := Prod.fst ⁻¹' (R : Set F)
  have mass : μ.toOuterMeasure bad = (R.card : ℝ≥0∞) / Fintype.card F := by
    rw [show bad = Prod.fst ⁻¹' (R : Set F) from rfl, ← PMF.toOuterMeasure_map_apply,
      uniform, PMF.toOuterMeasure_apply_finset]
    simp [FiniteLaw.uniform, div_eq_mul_inv]
  dsimp only
  rw [← mass]
  apply le_antisymm
  · apply iSup_le
    intro E
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, tsub_le_iff_right]
    refine le_trans (μ.toOuterMeasure.mono ?_)
      (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) bad ((fun v => (v.1, some v.2)) ⁻¹' E))
    intro v hv
    by_cases h : v.1 ∈ R
    · exact Or.inl h
    · exact Or.inr (by simpa only [Set.mem_preimage, ite_eq_right h] using hv)
  · refine le_iSup_of_le {v | v.2 = none} ?_
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    simp [bad, Set.preimage]

end ZkStarks
