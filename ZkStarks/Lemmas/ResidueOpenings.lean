module
public import ZkStarks.Lemmas.ResidueDecomposition
public import ZkStarks.Lemmas.EnvelopeDescent
public import Mathlib.RingTheory.AdjoinRoot
public section
@[expose] section

noncomputable section
open Polynomial
open scoped BigOperators Classical

namespace ZkStarks

variable {F : Type*} [Field F] {d : ℕ}

/-- Equation (6) holds in the polynomial ring, including at zero and when
the characteristic divides the number of components. -/
-- span: paper=e:air:quotientfftdecomposition
theorem residueComponents_remainder (hd : 0 < d) (q : F[X]) (y : F) :
    q %ₘ (X ^ d - C y) =
      ∑ i : Fin d, monomial i.val ((residueComponents d q i).eval y) := by
  have hm := monic_X_pow_sub_C y hd.ne'
  have hsmall : (∑ i : Fin d, monomial i.val ((residueComponents d q i).eval y)).degree <
      (X ^ d - C y).degree := by
    rw [degree_X_pow_sub_C hd]
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
    intro i _
    exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast i.isLt)
  refine (modByMonic_eq_of_dvd_sub hm ?_).trans ((modByMonic_eq_self_iff hm).mpr hsmall)
  conv_rhs => lhs; rw [← residueComponents_decomposition d hd q]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  let f := residueComponents d q i
  have h : X - C y ∣ f - C (f.eval y) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  have hc := polynomial_comp_dvd_comp (q := X ^ d) h
  rw [sub_comp, X_comp, C_comp, sub_comp, C_comp] at hc
  rw [← C_mul_X_pow_eq_monomial, mul_comm (C _), ← mul_sub]
  exact dvd_mul_of_dvd_right hc _

theorem residueComponents_eval (hd : 0 < d) (q : F[X]) (y : F) (i : Fin d) :
    (q %ₘ (X ^ d - C y)).coeff i.val = (residueComponents d q i).eval y := by
  rw [residueComponents_remainder hd, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_monomial, show j.val ≠ i.val from fun h => hji (Fin.ext h)]
  · simp

end ZkStarks
