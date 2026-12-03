module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.Lagrange
public section
@[expose] section

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

noncomputable instance boundedPolynomialFintype {F : Type*} [Semiring F] [Fintype F] (h : ℕ) :
    Fintype (Polynomial.degreeLT F h) :=
  Fintype.ofEquiv (Fin h → F) (Polynomial.degreeLTEquiv F h).toEquiv.symm

/-! ## Polynomials and Vanishing Polynomials

This module defines:
- Vanishing polynomials for sets (v_H(X) = ∏_{h ∈ H}(X - h))
- Evaluation maps for polynomials
- Randomized witness polynomials

Key results for Lemma 1 (Extension field evaluation):
- Evaluation map linearity and kernel characterization
- Coprimality of vanishing polynomials for disjoint sets
- Randomizer space structure
-/

section VanishingPolynomials

variable {F : Type*} [Field F]

/-- The vanishing polynomial of a finite set S ⊆ F.
    This is v_S(X) = ∏_{s ∈ S} (X - s), which vanishes exactly on S. -/
def vanishingPoly (S : Finset F) : Polynomial F :=
  S.prod (fun s => (X - C s))

namespace vanishingPoly

lemma degree_eq_card {S : Finset F} : (vanishingPoly S).degree = S.card :=
  Lagrange.degree_nodal (s := S) (v := id)

lemma vanishes_on {S : Finset F} (s : F) (hs : s ∈ S) : (vanishingPoly S).eval s = 0 :=
  Lagrange.eval_nodal_at_node (v := id) hs

lemma X_sub_C_dvd {S : Finset F} {s : F} (hs : s ∈ S) :
    (X - C s) ∣ vanishingPoly S :=
  Lagrange.X_sub_C_dvd_nodal id hs

lemma eval_eq_zero_iff_mem {S : Finset F} {x : F} :
    (vanishingPoly S).eval x = 0 ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hmem
    have haway : ∀ y ∈ S, x ≠ y := fun y hy heq => hmem (by simpa [heq] using hy)
    exact Lagrange.eval_nodal_not_at_node (v := id) haway hx
  · exact Lagrange.eval_nodal_at_node (v := id)

lemma coprime_of_disjoint {S T : Finset F} (h : Disjoint S T) :
    IsCoprime (vanishingPoly S) (vanishingPoly T) := by
  unfold vanishingPoly
  apply IsCoprime.prod_left
  intro a ha
  apply IsCoprime.prod_right
  intro b hb
  have hab : a ≠ b := fun heq => Finset.disjoint_left.mp h ha (by simpa [heq] using hb)
  exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit

lemma monic {S : Finset F} : (vanishingPoly S).Monic :=
  Lagrange.nodal_monic (s := S) (v := id)

end vanishingPoly

end VanishingPolynomials


section EvaluationMaps

variable {F : Type*} [Field F]

/-- The evaluation map E_Q : F[X] → F^Q that sends a polynomial p to its
    values on a finite set Q ⊆ F.
    This is a linear map between F-vector spaces. -/
def evalMap (Q : Finset F) : Polynomial F →ₗ[F] (Q → F) where
  toFun p := fun q => p.eval q.val
  map_add' _ _ := funext fun _ => Polynomial.eval_add
  map_smul' c p := funext fun i => Polynomial.eval_smul c p i

namespace evalMap

/-- The kernel of the evaluation map consists of polynomials divisible by
    the vanishing polynomial of Q.

    Proof: A polynomial p is in the kernel iff it evaluates to 0 at all q ∈ Q.
    This happens iff (X - q) divides p for all q ∈ Q, which is equivalent to
    vanishingPoly Q dividing p. -/
lemma kernel_eq_ideal_vanishing {Q : Finset F} [DecidableEq F] :
    LinearMap.ker (evalMap Q) = (Ideal.span {vanishingPoly Q}).restrictScalars F := by
  ext p
  simp [LinearMap.mem_ker, evalMap, Ideal.mem_span_singleton, vanishingPoly]
  constructor
  · -- Forward: p vanishes on Q → vanishingPoly Q ∣ p
    intro h
    -- The linear factors are pairwise coprime, so their product divides p.
    apply Finset.prod_dvd_of_coprime
    · intro q₁ _ q₂ _ h_ne
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h_ne).isUnit
    · intro q hq
      exact dvd_iff_isRoot.mpr (congr_fun h ⟨q, hq⟩)
  · -- Backward: vanishingPoly Q ∣ p → p vanishes on Q
    rintro h_dvd
    funext q
    rcases h_dvd with ⟨c, rfl⟩
    simpa [eval_mul, vanishingPoly] using Or.inl (vanishingPoly.vanishes_on q.1 q.2)

end evalMap

end EvaluationMaps

section Randomization

variable {F : Type*} [Field F]

/-- The randomizer space: v_H(X) · F[X]^{< h}, which is the space of
    polynomials divisible by v_H(X) with degree < |H| + h. -/
def randomizerSpace (H : Finset F) (h : ℕ) : Submodule F (Polynomial F) :=
  Submodule.map
    (LinearMap.mulLeft F (vanishingPoly H))
    (Polynomial.degreeLT F h)

namespace randomizerSpace

/-- The dimension of the randomizer space equals h.

    Proof: The randomizer space is the image of F[X]^{< h} under multiplication
    by vanishingPoly H. Since vanishingPoly H is monic and nonzero, the map
    r ↦ vanishingPoly H · r is injective, giving dimension h. -/
lemma dim_eq {H : Finset F} {h : ℕ} (_hH : H.Nonempty) :
    Module.finrank F (randomizerSpace H h) = h := by
  have h_ne : vanishingPoly H ≠ 0 := Monic.ne_zero (vanishingPoly.monic (S := H))
  have h_range : randomizerSpace H h =
      LinearMap.range ((LinearMap.mulLeft F (vanishingPoly H)).comp
        (Polynomial.degreeLT F h).subtype) := by
    ext x
    simp [randomizerSpace, Submodule.mem_map, LinearMap.mem_range]
  have h_inj : Function.Injective ((LinearMap.mulLeft F (vanishingPoly H)).comp
      (Polynomial.degreeLT F h).subtype) := by
    intro x y h_eq
    exact Subtype.ext (mul_left_injective₀ h_ne (by simpa using h_eq))
  rw [h_range, LinearMap.finrank_range_of_inj h_inj,
    Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F h)]
  simp

end randomizerSpace

end Randomization

end ZkStarks
