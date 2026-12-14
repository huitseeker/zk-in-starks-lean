module
public import ZkStarks.Theorems.ResidueAIR
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob
open scoped Classical
namespace ZkStarks.Coordinates

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

/-- Apply one base-linear coordinate of the public basis to each coefficient. -/
def project (l : K →ₗ[B] B) (f : K[X]) : B[X] :=
  f.sum fun i a => monomial i (l a)

lemma coeff_project (l : K →ₗ[B] B) (f : K[X]) (i : ℕ) :
    (project l f).coeff i = l (f.coeff i) := by
  rw [project, Polynomial.sum, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [coeff_monomial, hj]
  · intro hi
    simp [notMem_support_iff.mp hi]

lemma degree_project (l : K →ₗ[B] B) (f : K[X]) : (project l f).degree ≤ f.degree := by
  apply (degree_le_iff_coeff_zero _ _).2
  intro i hi
  rw [coeff_project, coeff_eq_zero_of_degree_lt hi, map_zero]

lemma project_mul (l : K →ₗ[B] B) (v : B[X]) (f : K[X]) :
    project l (v.map (algebraMap B K) * f) = v * project l f := by
  ext i
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_map, coeff_project, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Divisibility by a descended modulus survives coordinate projection. -/
theorem project_congr (l : K →ₗ[B] B) {v : B[X]} {f r : K[X]}
    (he : v.map (algebraMap B K) ∣ f - r) {z : K}
    (hz : v.eval₂ (algebraMap B K) z = 0) :
    (project l f).eval₂ (algebraMap B K) z = (project l r).eval₂ (algebraMap B K) z := by
  have hd : v ∣ project l f - project l r := by
    obtain ⟨q, hq⟩ := he
    refine ⟨project l q, ?_⟩
    rw [← project_mul, ← hq]
    ext i
    simp only [coeff_sub, coeff_project, map_sub]
  obtain ⟨q, hq⟩ := hd
  rw [← sub_eq_zero, ← eval₂_sub, hq, eval₂_mul, hz, zero_mul]

variable {p e h hp M nF nD : ℕ} [Fact p.Prime] [Fact (e > 0)]
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

local instance : DecidableEq (GaloisField p e) := Classical.decEq _

/-- The polynomial of the distinct conjugates descends, with no factor e
charged for a point already in the closure. -/
lemma descent (Q : Finset F) :
    ∃ v : (ZMod p)[X], v.map ι = vanishingPoly (galoisClosure Q) ∧
      v.Monic ∧ v.degree = (galoisClosure Q).card := by
  let f := vanishingPoly (galoisClosure Q)
  have hf : f.map (frobeniusRingHom (p := p) (e := e)) = f := by
    simp only [f, vanishingPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, frobeniusRingHom_apply, galoisClosure]
    rw [← Finset.prod_image (f := fun x => X - C x)
      (pow_injective_galoisField (p := p) (e := e)).injOn,
      galoisOrbit_image_pow_eq (p := p) (e := e)]
  have hl : f ∈ Polynomial.lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro i
    apply mem_range_algebraMap_zmod_of_pow_eq_self (p := p) (e := e)
    simpa [coeff_map] using congrArg (fun q => q.coeff i) hf
  obtain ⟨v, hv, _, hm⟩ := lifts_and_natDegree_eq_and_monic hl vanishingPoly.monic
  exact ⟨v, hv, hm, by rw [← degree_map_eq_of_injective (ι).injective, hv,
    vanishingPoly.degree_eq_card]⟩

/-- A simulator interpolating just the component values on the closure
recovers all requested coordinate evaluations. -/
theorem from_closure (Q : Finset F) (l : F →ₗ[ZMod p] ZMod p) (f r : F[X])
    (agree : ∀ z ∈ galoisClosure Q, f.eval z = r.eval z) (z : Q) :
    (project l f).eval₂ ι z.val = (project l r).eval₂ ι z.val := by
  obtain ⟨v, hv, _, _⟩ := descent Q
  apply project_congr l (v := v)
  · rw [hv]
    exact vanishingPoly_dvd_of_forall_eval_eq_zero _ fun y hy => by
      rw [eval_sub, agree y hy, sub_self]
  · rw [eval₂_eq_eval_map, hv]
    exact vanishingPoly.eval_eq_zero_iff_mem.mpr (lagrange_mem_galoisClosure_of_mem z.property)

/-- The witness budget counts the union of all rows needed by the quotient,
including the second translate when the component itself is opened at gz. -/
theorem witness_budget (S : Finset F) (hs : (galoisClosure S).card ≤ h) :
    EvaluationRangeDegreeReduction S h := by
  obtain ⟨v, hv, hm, hd⟩ := descent S
  apply evaluationRangeDegreeReduction_of_base_vanishing S h hm (hd.le.trans (by exact_mod_cast hs))
  intro z
  rw [eval₂_eq_eval_map, hv]
  exact vanishingPoly.eval_eq_zero_iff_mem.mpr z.property

theorem mask_budget (Q : Finset F) (hs : (Prob.galoisClosure Q).card ≤ hp)
    (values : galoisClosure Q → F) :
    ∃ t : Polynomial.degreeLT F hp, ∀ z : galoisClosure Q, t.val.eval z.val = values z :=
  canonical_bounded_interpolation _ hs values

omit [Fact (e > 0)] in
/-- Count both coordinate variants on the same supports. Z contains the
conjugates of the DEEP points and T the embedded base positions. -/
lemma row_counts (Z T : Finset F) (b : F) (hz : Z.card ≤ e * nF) (ht : T.card ≤ nD) :
    let shift := fun S : Finset F => S.image (b * ·)
    let plain := Z ∪ T
    let both := plain ∪ shift Z
    plain.card ≤ e * nF + nD ∧ (plain ∪ shift plain).card ≤ 2 * (e * nF + nD) ∧
    both.card ≤ 2 * e * nF + nD ∧
      (both ∪ shift both).card ≤ 3 * e * nF + 2 * nD := by
  intro shift plain both
  have hs (S : Finset F) : (shift S).card ≤ S.card := Finset.card_image_le
  have h₁ : plain.card ≤ e * nF + nD := (Finset.card_union_le _ _).trans (add_le_add hz ht)
  have h₂ : both.card ≤ 2 * e * nF + nD := by
    rw [mul_assoc]
    exact (Finset.card_union_le _ _).trans (by have := hs Z; omega)
  refine ⟨h₁, (Finset.card_union_le _ _).trans (by have := hs plain; omega), h₂, ?_⟩
  have sub : both ∪ shift both ⊆ both ∪ (shift T ∪ shift (shift Z)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  apply (Finset.card_le_card sub).trans
  rw [mul_assoc] at h₂ ⊢
  have := Finset.card_union_le (shift T) (shift (shift Z))
  exact (Finset.card_union_le _ _).trans (by
    have := hs T
    have := hs (shift Z)
    have := hs Z
    omega)

omit [Fact (e > 0)] in
/-- A base-field envelope retains every conjugate factor, without adding
any new factors or increasing the degree allowance. -/
lemma conjugate_factor {A : (ZMod p)[X]} {d : ℕ} {y : F}
    (hy : X ^ d - C y ∣ A.map ι) (i : ℕ) :
    X ^ d - C (y ^ p ^ i) ∣ A.map ι := by
  induction i with
  | zero => simpa using hy
  | succ i ih =>
    have hf : (frobeniusRingHom (p := p) (e := e)).comp ι = ι := by
      ext a
      simp [RingHom.comp_apply, ← map_pow, ZMod.pow_card]
    have hh := Polynomial.map_dvd (frobeniusRingHom (p := p) (e := e)) ih
    rw [Polynomial.map_map, hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, frobeniusRingHom_apply, ← pow_mul, ← pow_succ] at hh
    exact hh

end ZkStarks.Coordinates
