module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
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

/-- The degree of the vanishing polynomial equals the size of the set. -/
lemma degree_eq_card {S : Finset F} : (vanishingPoly S).degree = S.card := by
  -- Use induction on the finite set
  classical
  induction S using Finset.induction_on with
  | empty =>
    -- Empty product is 1, which has degree 0
    simp [vanishingPoly]
  | insert a S' ha ih =>
    -- vanishingPoly (insert a S') = (X - a) * vanishingPoly S'
    rw [vanishingPoly, Finset.prod_insert ha]
    -- Use the induction hypothesis via vanishingPoly S'
    rw [← vanishingPoly] at *
    rw [degree_mul, degree_X_sub_C, ih]
    simp [ha]; ring

/-- The vanishing polynomial vanishes on every element of the set. -/
lemma vanishes_on {S : Finset F} (s : F) (hs : s ∈ S) : (vanishingPoly S).eval s = 0 := by
  rw [vanishingPoly]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_eq_zero (i := s)
  · exact hs
  · simp

/-- If `s ∈ S`, then `(X - C s)` divides the vanishing polynomial of `S`. -/
lemma X_sub_C_dvd {S : Finset F} {s : F} (hs : s ∈ S) :
    (X - C s) ∣ vanishingPoly S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      cases hs
  | @insert a S ha ih =>
      rw [vanishingPoly, Finset.prod_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (ih hs') _

/-- A point is a root of `vanishingPoly S` exactly when it belongs to `S`. -/
lemma eval_eq_zero_iff_mem {S : Finset F} {x : F} :
    (vanishingPoly S).eval x = 0 ↔ x ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [vanishingPoly]
  | @insert a S ha ih =>
      rw [vanishingPoly, Finset.prod_insert ha, eval_mul, eval_sub, eval_X, eval_C]
      constructor
      · intro hx
        rcases mul_eq_zero.mp hx with hxa | hS
        · exact Finset.mem_insert.mpr <| Or.inl (sub_eq_zero.mp hxa)
        · exact Finset.mem_insert.mpr <| Or.inr (ih.mp hS)
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp
        · exact mul_eq_zero.mpr <| Or.inr (ih.mpr hx)

/-- The vanishing polynomial is coprime with another vanishing polynomial
    if their root sets are disjoint.

    Proof: Two polynomials over a field are coprime iff they have no common roots.
    vanishingPoly S vanishes exactly on S, and vanishingPoly T vanishes exactly on T.
    Since S and T are disjoint, they have no common roots, so the polynomials are coprime. -/
lemma coprime_of_disjoint {S T : Finset F} (h : Disjoint S T) :
    IsCoprime (vanishingPoly S) (vanishingPoly T) := by
  -- Proof by induction on S.
  -- Base case: vanishingPoly ∅ = 1, which is coprime to everything.
  -- Inductive step: If vanishingPoly S' is coprime to vanishingPoly T,
  -- and (X - C a) is coprime to vanishingPoly T (since a ∉ T by disjointness),
  -- then (X - C a) * vanishingPoly S' is coprime to vanishingPoly T.
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [vanishingPoly, isCoprime_one_left]
  | insert a S' ha ih =>
    rw [vanishingPoly, Finset.prod_insert ha]
    rw [IsCoprime.mul_left_iff]
    constructor
    · -- Show (X - C a) is coprime to vanishingPoly T
      have haT : a ∉ T := by
        intro h_a_in_T
        have h_a_in_S : a ∈ insert a S' := Finset.mem_insert_self a S'
        exact Finset.disjoint_left.mp h h_a_in_S h_a_in_T
      have h_coprime : ∀ t ∈ T, IsCoprime (X - C a) (X - C t) := by
        intro t ht
        apply isCoprime_X_sub_C_of_isUnit_sub
        -- In a field, a - b is a unit iff a ≠ b
        apply (sub_ne_zero_of_ne (show a ≠ t by
          intro h_eq
          apply haT
          rw [h_eq]
          exact ht)).isUnit
      -- Show IsCoprime (X - C a) (vanishingPoly T)
      -- by unfolding vanishingPoly and using prod_right_iff
      rw [vanishingPoly]
      rw [IsCoprime.prod_right_iff]
      exact h_coprime
    · -- Show vanishingPoly S' is coprime to vanishingPoly T
      apply ih
      exact Finset.disjoint_of_subset_left (Finset.subset_insert a S') h

/-- The vanishing polynomial is monic. -/
lemma monic {S : Finset F} : (vanishingPoly S).Monic := by
  rw [vanishingPoly]
  apply monic_prod_of_monic
  intro s _
  exact monic_X_sub_C s

end vanishingPoly

end VanishingPolynomials

section RootBounds

variable {F : Type*} [Field F] [DecidableEq F]

/-- Copied from `splat`: a nonzero polynomial has at most `natDegree` distinct roots. -/
lemma poly_roots_card_bound (p : Polynomial F) (_hp : p ≠ 0) :
    p.roots.toFinset.card ≤ p.natDegree := by
  exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)

end RootBounds

section EvaluationMaps

variable {F : Type*} [Field F]

/-- The evaluation map E_Q : F[X] → F^Q that sends a polynomial p to its
    values on a finite set Q ⊆ F.
    This is a linear map between F-vector spaces. -/
def evalMap (Q : Finset F) : Polynomial F →ₗ[F] (Q → F) where
  toFun p := fun q => p.eval q.val
  map_add' p q := by
    funext i
    simp
  map_smul' c p := by
    funext i
    simp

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
    have h_zero : ∀ q : Q, p.eval q.val = 0 := by
      intro q
      simpa using congr_fun h q
    have h_dvd : ∀ q ∈ Q, (X - C q) ∣ p := by
      intro q hq
      rw [dvd_iff_isRoot]
      exact h_zero ⟨q, hq⟩
    -- Since the linear factors are coprime, their product divides p
    have h_coprime : ∀ q₁ q₂ : F, q₁ ≠ q₂ → IsCoprime (X - C q₁) (X - C q₂) := by
      intro q₁ q₂ h_ne
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply (sub_ne_zero_of_ne h_ne).isUnit
    apply Finset.prod_dvd_of_coprime
    · -- Show pairwise coprimality on the set Q
      intro q₁ hq₁ q₂ hq₂ h_ne
      exact h_coprime q₁ q₂ (by simpa using h_ne)
    · -- Show each factor divides p
      exact h_dvd
  · -- Backward: vanishingPoly Q ∣ p → p vanishes on Q
    rintro h_dvd
    funext q
    rcases h_dvd with ⟨c, rfl⟩
    simp [eval_mul]
    apply Or.inl
    exact vanishingPoly.vanishes_on q.1 q.2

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
    by vanishingPoly H. Since vanishingPoly H ≠ 0 (as H is nonempty), the map
    r ↦ vanishingPoly H · r is injective, giving dimension h. -/
lemma dim_eq {H : Finset F} {h : ℕ} (_hH : H.Nonempty) :
    Module.finrank F (randomizerSpace H h) = h := by
  -- The randomizer space is the image of degreeLT under multiplication by vanishingPoly H
  rw [randomizerSpace]
  -- Key facts we need:
  -- 1. The dimension of degreeLT F h equals h (standard result)
  -- 2. Multiplication by vanishingPoly H is injective (since vanishingPoly H ≠ 0)
  -- 3. Submodule.map gives us the range of the linear map restricted to the submodule

  -- First, establish that vanishingPoly H ≠ 0 when H is nonempty
  have h_vanishing_ne_zero : vanishingPoly H ≠ 0 := by
    -- vanishingPoly is monic with degree H.card > 0 (since H is nonempty)
    have h_monic := vanishingPoly.monic (S := H)
    have h_degree : (vanishingPoly H).degree = H.card := vanishingPoly.degree_eq_card
    have h_card_pos : H.card > 0 := by
      have h_nonempty : H.Nonempty := by assumption
      exact Finset.Nonempty.card_pos h_nonempty
    have h_deg_pos : (vanishingPoly H).degree > 0 := by
      rw [h_degree]
      exact_mod_cast h_card_pos
    -- A polynomial with positive degree cannot be zero
    intro h_zero
    rw [h_zero] at h_deg_pos
    simp at h_deg_pos

  -- Strategy: The goal (after unfolding randomizerSpace) is to show that
  -- Submodule.map (mulLeft vanishingPoly) (degreeLT F h) has dimension h.
  -- Since vanishingPoly ≠ 0, multiplication is injective, so the image has
  -- the same dimension as the source (degreeLT F h, which has dimension h).

  -- Key approach: Create a linear equivalence between degreeLT and the randomizerSpace.
  -- The randomizerSpace is the range of mulLeft ∘ subtype, and since mulLeft is injective,
  -- this map is injective, giving us a linear equiv from degreeLT to its image.

  -- Step 1: Create the linear equivalence using the injective composition
  have h_equiv : Polynomial.degreeLT F h ≃ₗ[F]
      LinearMap.range ((LinearMap.mulLeft F (vanishingPoly H)).comp (Polynomial.degreeLT F h).subtype) := by
    apply LinearEquiv.ofInjective
    -- Show the composition is injective
    intro x y h_eq
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h_eq
    -- Use injectivity of multiplication by vanishingPoly
    have h_cancel : x.val = y.val := by
      apply (mul_left_injective₀ h_vanishing_ne_zero)
      simpa using h_eq
    exact Subtype.ext h_cancel

  -- Step 2: Use the linear equivalence to show equal dimensions
  have h_finrank_eq : Module.finrank F (LinearMap.range ((LinearMap.mulLeft F (vanishingPoly H)).comp (Polynomial.degreeLT F h).subtype)) =
      Module.finrank F (Polynomial.degreeLT F h) := by
    rw [← LinearEquiv.finrank_eq h_equiv]

  -- Step 3: Relate the goal to the linear map range
  have h_map_eq_range : Submodule.map (LinearMap.mulLeft F (vanishingPoly H)) (Polynomial.degreeLT F h) =
      LinearMap.range ((LinearMap.mulLeft F (vanishingPoly H)).comp (Polynomial.degreeLT F h).subtype) := by
    ext x
    simp [Submodule.mem_map, LinearMap.mem_range]

  rw [h_map_eq_range]
  rw [h_finrank_eq]

  -- Step 4: The dimension of degreeLT F h is h (from the standard basis)
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F h)]
  simp

end randomizerSpace

end Randomization

end ZkStarks
