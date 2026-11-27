module
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import ZkStarks.Polynomials
public section
@[expose] section

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

/-! ## Extension Fields and Galois Theory

This module formalizes the key concepts for working with extension field evaluations.

Key for Lemma 1 (Extension field evaluation):
- Each extension field query reveals e base field elements
- The vanishing polynomial of the Galois closure is over the base field
- Evaluation maps and their properties on the closure
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

/-- The orbit of a set Q ⊆ F under the action of the Galois group.
    This is the union of all Galois conjugates of elements in Q.
    For F_{p^e}/F_p, the Galois group is cyclic of order e. -/
def galoisOrbit (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  -- The Galois orbit is the image of Q under all powers of Frobenius
  -- For each x ∈ Q, its orbit is {x, x^p, x^{p^2}, ..., x^{p^{e-1}}}
  Q.biUnion (fun x => (Finset.range e).image (fun i => x ^ (p ^ i)))

namespace galoisOrbit

omit he in
/-- The size of the orbit is at most e · |Q|.
    Each element of Q has at most e conjugates. -/
lemma card_bound (Q : Finset (GaloisField p e)) :
    (galoisOrbit Q).card ≤ e * Q.card := by
  simp [galoisOrbit]
  -- Each element of Q contributes at most e elements to the orbit
  calc
    (Q.biUnion fun x => Finset.image (fun i => x ^ p ^ i) (Finset.range e)).card
        ≤ ∑ x ∈ Q, (Finset.image (fun i => x ^ p ^ i) (Finset.range e)).card := by
          apply Finset.card_biUnion_le
    _ ≤ ∑ x ∈ Q, (Finset.range e).card := by
          apply Finset.sum_le_sum
          intro x hx
          apply Finset.card_image_le
    _ = ∑ x ∈ Q, e := by simp
    _ = e * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end galoisOrbit

/-- Compute the full Frobenius orbit of an element x.
    Returns {x, x^p, x^{p^2}, ..., x^{p^{e-1}}} as a finset. -/
def frobeniusOrbit (x : GaloisField p e) : Finset (GaloisField p e) :=
  (Finset.range e).image (fun i => x ^ (p ^ i))

-- Finite fields have a Fintype instance
instance : Fintype (GaloisField p e) :=
  Fintype.ofFinite (GaloisField p e)

/-- Keep the enumeration order used by the existing Comparator statements.
Replacing it with a direct equality instance changes their elaboration. -/
noncomputable instance : LinearOrder (GaloisField p e) :=
  letI := Fintype.equivFin (GaloisField p e)
  LinearOrder.lift' (Fintype.equivFin (GaloisField p e)).toEmbedding
    (Fintype.equivFin (GaloisField p e)).injective

lemma self_mem_frobeniusOrbit (x : GaloisField p e) :
    x ∈ frobeniusOrbit x := by
  simp only [frobeniusOrbit, Finset.mem_image, Finset.mem_range]
  exact ⟨0, he.1, by simp⟩

omit he in
lemma mem_frobeniusOrbit_iff {x z : GaloisField p e} :
    z ∈ frobeniusOrbit x ↔ ∃ i : Fin e, x ^ (p ^ (i : ℕ)) = z := by
  constructor
  · intro hz
    simp only [frobeniusOrbit, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, hi⟩
    simp only [frobeniusOrbit, Finset.mem_image, Finset.mem_range]
    exact ⟨i, i.2, hi⟩

lemma frobenius_periodic (x : GaloisField p e) :
    x ^ (p ^ e) = x := by
  have : Finite (GaloisField p e) := by infer_instance
  have : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  have h_card : Fintype.card (GaloisField p e) = p ^ e := by
    rw [Nat.card_eq_fintype_card.symm]
    exact GaloisField.card p e (ne_of_gt he.1)
  rw [← h_card]
  exact FiniteField.pow_card x

omit he in
lemma mem_galoisOrbit_of_mem_frobeniusOrbit {Q : Finset (GaloisField p e)}
    {x z : GaloisField p e} (hx : x ∈ Q) (hz : z ∈ frobeniusOrbit x) :
    z ∈ galoisOrbit Q := by
  rcases mem_frobeniusOrbit_iff.mp hz with ⟨i, hi⟩
  simp only [galoisOrbit, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  exact ⟨x, hx, (i : ℕ), i.2, hi⟩

omit he in
/-- Key lemma: For a polynomial over the base field, evaluation commutes with Frobenius.
    That is, r(z^p) = r(z)^p for any r ∈ F_p[X] and z ∈ F_{p^e}.

    Proof: Using the Freshman's dream in characteristic p. For r(X) = Σ a_i X^i:
    r(z)^p = (Σ a_i z^i)^p = Σ a_i^p z^{ip} = Σ a_i z^{ip} = r(z^p)

    The key steps are:
    1. (Σ a_i z^i)^p = Σ (a_i z^i)^p in characteristic p (Freshman's dream)
    2. (a_i z^i)^p = a_i^p z^{ip} = a_i z^{ip} since a_i ∈ F_p satisfies a_i^p = a_i
    3. Σ a_i z^{ip} = Σ a_i (z^p)^i = r(z^p) -/
lemma algebraMap_zmod_pow_pow_eq_self (a : ZMod p) (i : ℕ) :
    (algebraMap (ZMod p) (GaloisField p e) a) ^ (p ^ i) =
      algebraMap (ZMod p) (GaloisField p e) a := by
  induction i with
  | zero =>
      norm_num
  | succ i ih =>
      rw [pow_succ, pow_mul, ih, ← map_pow, ZMod.pow_card]

omit he in
lemma eval_frobenius_commute (r : Polynomial (ZMod p)) (z : GaloisField p e) (i : ℕ) :
    r.eval₂ (algebraMap (ZMod p) (GaloisField p e)) (z ^ (p ^ i)) =
    (r.eval₂ (algebraMap (ZMod p) (GaloisField p e)) z) ^ (p ^ i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
      simp_all +decide [add_pow_char_pow]
  | monomial n a =>
      simp +decide [mul_pow, ← pow_mul, mul_comm, algebraMap_zmod_pow_pow_eq_self]

end ZkStarks
