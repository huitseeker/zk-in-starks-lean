import ZkStarks.ExtensionField

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

section FrobeniusPeriodic

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

/-! ### Target Lemma for Aristotle

This extracts a purely finite-field helper from the long proof of
`galoisOrbit.invariant_under_galois`. It is orthogonal to `Prob/Uniform.lean`
and useful for future cleanup of `ExtensionField.lean`.
-/

/-- Frobenius periodicity for the extension field `F_{p^e}`. -/
lemma frobenius_periodic (x : GaloisField p e) :
    x ^ (p ^ e) = x := by
  haveI : Finite (GaloisField p e) := by infer_instance
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  have h_card : Fintype.card (GaloisField p e) = p ^ e := by
    rw [Nat.card_eq_fintype_card.symm]
    exact GaloisField.card p e (ne_of_gt ‹Fact (e > 0)›.1)
  rw [← h_card]
  exact FiniteField.pow_card x

/-- Iterated Frobenius powers only depend on the exponent modulo `e`. -/
lemma frobenius_pow_mod (x : GaloisField p e) (n : ℕ) :
    x ^ (p ^ (n % e)) = x ^ (p ^ n) := by
  have h_key : ∀ q : ℕ, x ^ (p ^ (n % e)) = x ^ (p ^ (n % e + e * q)) := by
    intro q
    induction q with
    | zero =>
        simp
    | succ q ih =>
        have h_step : n % e + e * (q + 1) = (n % e + e * q) + e := by ring
        rw [h_step]
        have h_reduce : x ^ (p ^ ((n % e + e * q) + e)) = x ^ (p ^ (n % e + e * q)) := by
          rw [show p ^ ((n % e + e * q) + e) = p ^ (n % e + e * q) * p ^ e by rw [pow_add]]
          rw [pow_mul]
          exact frobenius_periodic (x := x ^ p ^ (n % e + e * q))
        rw [h_reduce]
        exact ih
  have h_apply := h_key (n / e)
  have h_div_mod : e * (n / e) + n % e = n := Nat.div_add_mod n e
  have h_eq : n % e + e * (n / e) = n := by
    have : n % e + e * (n / e) = e * (n / e) + n % e := by ring
    rw [this, h_div_mod]
  rw [h_eq] at h_apply
  exact h_apply

end FrobeniusPeriodic

end ZkStarks
