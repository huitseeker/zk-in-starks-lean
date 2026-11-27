module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public section
@[expose] section

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

variable {F : Type*} [Field F]

/-- Split coefficients according to their exponent modulo `d`. This constructs
the FFT-style quotient components for any polynomial. -/
def residueComponents (d : ℕ) (q : Polynomial F) (i : Fin d) : Polynomial F :=
  q.sum fun k a => if k % d = i.val then Polynomial.monomial (k / d) a else 0

/-- The residue-class split is an unconditional polynomial identity when the
number of components is positive. -/
theorem residueComponents_decomposition (d : ℕ) (hd : 0 < d) (q : Polynomial F) :
    ∑ i : Fin d, Polynomial.X ^ i.val * (residueComponents d q i).comp (Polynomial.X ^ d) = q := by
  simp only [residueComponents, Polynomial.sum, Polynomial.sum_comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k) := by
      apply Finset.sum_congr rfl
      intro k _
      let i : Fin d := ⟨k % d, Nat.mod_lt k hd⟩
      rw [Finset.sum_eq_single i]
      · change Polynomial.X ^ (k % d) *
          (if k % d = k % d then Polynomial.monomial (k / d) (q.coeff k) else 0).comp
            (Polynomial.X ^ d) = Polynomial.monomial k (q.coeff k)
        rw [ite_eq_left rfl, Polynomial.monomial_comp, ← pow_mul,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.X_pow_mul_monomial,
          Nat.add_comm, Nat.mod_add_div]
      · intro j _ hji
        have hj : k % d ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp only [ite_eq_right hj, Polynomial.zero_comp, mul_zero]
      · simp
    _ = q := Polynomial.sum_monomial_eq q

/-- A quotient below `d * B` splits into components below `B`. This applies to
the enlarged quotient degree after witness randomization. -/
theorem residueComponents_degree (d B : ℕ) (hd : 0 < d) (q : Polynomial F)
    (hq : q.degree < (d * B : ℕ)) (i : Fin d) :
    (residueComponents d q i).degree < B := by
  unfold residueComponents Polynomial.sum
  apply (Polynomial.degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
  intro k hk
  dsimp only
  by_cases hki : k % d = i.val
  · rw [ite_eq_left hki]
    have hkdeg : (k : WithBot ℕ) < (d * B : ℕ) :=
      (Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hk)).trans_lt hq
    have hknat : k < d * B := by exact_mod_cast hkdeg
    have hdiv : k / d < B := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using hknat)
    exact (Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast hdiv)
  · rw [ite_eq_right hki, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _

end ZkStarks
