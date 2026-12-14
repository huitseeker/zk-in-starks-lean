module
public import ZkStarks.Lemmas.LagrangeDecomposition
public section
@[expose] section

noncomputable section
open Polynomial
open scoped Classical

namespace ZkStarks.LagrangeCosetGeometry

variable {F : Type*} [Field F] {d N extra hp : ℕ}
variable (G : LagrangeCosetGeometry F d)

/-- Encode Equation (18) with a final empty interpolation set. Its nodal
polynomial is 1 and its selector is the full product. The other d sets are
the original cosets. The last mask is the negative weighted sum. -/
structure Extra (G : LagrangeCosetGeometry F d) (N : ℕ) : Prop where
  first : ∀ i : Fin d, (G.cosets i.castSucc).card = N
  last : G.cosets (Fin.last d) = ∅
  unit : G.constants (Fin.last d) = 1

variable (hG : G.Extra N)
include hG

theorem extra_identity (q : F[X]) (t : Fin d → F[X]) :
    let u := lagrangeMaskPolynomials G.vanishing G.constants (G.components q) t
    (∑ i : Fin d, G.selector i.castSucc * u i.castSucc) +
      G.firstProduct * (G.components q (Fin.last d) -
        ∑ i : Fin d, C (G.constants i.castSucc) * t i) = q := by
  have he := G.masked_decomposition q t
  rw [Fin.sum_univ_castSucc, G.selector_last] at he
  have hv : G.vanishing (Fin.last d) = 1 := by simp [vanishing, hG.last, Lagrange.nodal]
  simpa only [lagrangeMaskPolynomials, Fin.snoc_last, hv, hG.unit, inv_one, C_1, one_mul] using he

lemma extra_last_degree (q : F[X]) (hq : q.degree < (d * N + extra : ℕ)) :
    (G.components q (Fin.last d)).degree < extra := by
  have hprod : G.firstProduct.degree = (d * N : ℕ) := by
    rw [degree_eq_natDegree G.firstProduct_monic.ne_zero]
    simp [firstProduct, vanishing, natDegree_prod_of_monic _ _ (fun _ _ => Lagrange.nodal_monic),
      hG.first]
  have hfull : (∏ i, G.vanishing i).degree = (d * N : ℕ) := by
    rw [Fin.prod_univ_castSucc, show G.vanishing (Fin.last d) = 1 by
      simp [vanishing, hG.last, Lagrange.nodal], mul_one]
    exact hprod
  have hs : (G.firstSum q).degree < (d * N : ℕ) := by
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
    intro i _
    have hi := G.firstComponents_degree q i
    have he := lagrangeSelectorPolynomial_mul_vanishing G.vanishing G.constants i.castSucc
    have hsel : G.selector i.castSucc ≠ 0 := by
      intro hz
      change G.selector i.castSucc * _ = _ at he
      rw [hz, zero_mul] at he
      exact (mul_ne_zero (C_ne_zero.mpr (G.constants_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun j _ => Lagrange.nodal_ne_zero)) he.symm
    rw [degree_mul, ← hfull]
    conv_rhs => rw [← degree_C_mul (G.constants_ne_zero i.castSucc), ← he, degree_mul]
    exact WithBot.add_lt_add_left (degree_ne_bot.mpr hsel)
      (by simpa only [vanishing, Lagrange.degree_nodal] using hi)
  have hu : (q - G.firstSum q).degree < (d * N + extra : ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt hq (hs.trans_le (by exact_mod_cast Nat.le_add_right _ _)))
  simp only [components, Fin.snoc_last, hG.unit, inv_one, C_1, one_mul]
  by_cases hz : (q - G.firstSum q) /ₘ G.firstProduct = 0
  · simp [hz]
  have ge := le_of_not_gt (mt (divByMonic_eq_zero_iff G.firstProduct_monic).mpr hz)
  rw [← degree_add_divByMonic G.firstProduct_monic ge, hprod, degree_eq_natDegree hz] at hu
  rw [degree_eq_natDegree hz]
  have ht : d * N + ((q - G.firstSum q) /ₘ G.firstProduct).natDegree < d * N + extra :=
    by exact_mod_cast hu
  exact_mod_cast Nat.lt_of_add_lt_add_left ht

theorem extra_masked_degree (q : F[X]) (hq : q.degree < (d * N + extra : ℕ))
    (t : Fin d → Polynomial.degreeLT F hp) (i : Fin (d + 1)) :
    (lagrangeMaskPolynomials G.vanishing G.constants (G.components q)
      (fun j => (t j).val) i).degree < (max (N + hp) extra : ℕ) := by
  cases i using Fin.lastCases with
  | last =>
    have hv : G.vanishing (Fin.last d) = 1 := by simp [vanishing, hG.last, Lagrange.nodal]
    simp only [lagrangeMaskPolynomials, Fin.snoc_last, hv, hG.unit, inv_one, C_1, one_mul]
    apply (degree_sub_le _ _).trans_lt
    refine max_lt ((G.extra_last_degree hG q hq).trans_le (by exact_mod_cast le_max_right _ _)) ?_
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
    intro j _
    rw [degree_C_mul (G.constants_ne_zero _)]
    exact (mem_degreeLT.mp (t j).property).trans_le
      (by exact_mod_cast (show hp ≤ max (N + hp) extra by omega))
  | cast j =>
    simp only [lagrangeMaskPolynomials, Fin.snoc_castSucc, components]
    have ht := G.firstComponents_degree q j
    rw [hG.first] at ht
    apply (degree_add_le _ _).trans_lt
    refine max_lt (ht.trans_le (by exact_mod_cast (show N ≤ max (N + hp) extra by omega))) ?_
    rw [degree_mul, vanishing, Lagrange.degree_nodal, hG.first]
    exact (WithBot.add_lt_add_left (x := (N : WithBot ℕ)) WithBot.coe_ne_bot
      (mem_degreeLT.mp (t j).property)).trans_le (by exact_mod_cast le_max_left _ _)

end ZkStarks.LagrangeCosetGeometry
