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
  sorry

/-- Iterated Frobenius powers only depend on the exponent modulo `e`. -/
lemma frobenius_pow_mod (x : GaloisField p e) (n : ℕ) :
    x ^ (p ^ (n % e)) = x ^ (p ^ n) := by
  sorry

end FrobeniusPeriodic

end ZkStarks
