# ZK in STARKs Lean Formalization Walkthrough

*2026-04-19T17:03:00Z by Showboat 0.6.1*
<!-- showboat-id: 3d0a5685-806a-4d1b-9039-3b34e1b4865b -->

This walkthrough is for auditing the Lean formalization against the paper. It is intentionally linear: start from the root import surface, then follow the paper items in order through the concrete Lean structures, measures, lemmas, and theorem aliases. The goal is not to re-prove the paper in prose, but to show where each paper object lives and how the formalized theorem path is assembled.

## 0. Audit Entry Point
The root module is the audit spine. It imports every paper-facing module and names the short theorem aliases an auditor should eventually reach: Theorem 4 for Protocol 1 (Toy IOP using FRI), the modeled Protocol 3 (IOP for AIR using DEEP-ALI) theorem path, and Theorem 8 for the Lagrange path.

```bash
sed -n '1,80p' ZkStarks.lean
```

```output
import ZkStarks.Basics
import ZkStarks.LagrangeCode
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.Decoupling
import ZkStarks.Lemmas.AIR
import ZkStarks.Lemmas.AIRSemantics
import ZkStarks.Prob.AIRPaper
import ZkStarks.Prob.AIRQuotient
import ZkStarks.Prob.Canonical
import ZkStarks.Lemmas.Canonical
import ZkStarks.Lemmas.Lagrange
import ZkStarks.Theorems.ToyZK
import ZkStarks.Theorems.AIRZK
import ZkStarks.Theorems.CanonicalZK

/-! # ZK in STARKs: Formalization

This project formalizes the lemmas and theorems from "A note on adding zero-knowledge to STARK"
by Ulrich Haböck and Al Kindi.

## Paper Reference Mapping

- `ZkStarks.Lemmas.Evaluation`: Lemma 1 (Extension field evaluation)
- `ZkStarks.Lemmas.Decoupling`: Lemma 2 (Decoupling Lemma) and
  Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
- `ZkStarks.Theorems.ToyZK`: Protocol 1 (Toy IOP using FRI) and
  Theorem 4 (perfect honest-verifier zero-knowledge)
- `ZkStarks.Lemmas.AIR`, `ZkStarks.Lemmas.AIRSemantics`,
  `ZkStarks.Prob.AIRPaper`, and `ZkStarks.Theorems.AIRZK`:
  Protocol 3 (IOP for AIR using DEEP-ALI), Lemma 3 (Quotient components),
  and Theorem 6 (perfect honest-verifier zero-knowledge)
- `ZkStarks.Lemmas.Canonical`, `ZkStarks.Prob.Canonical`, and
  `ZkStarks.Theorems.CanonicalZK`: the canonical decomposition theorem path
- `ZkStarks.Lemmas.Lagrange`: Lemma 5 and Theorem 8 for the Lagrange
  decomposition path

## Architecture

- `ZkStarks.Basics` - Basic linear algebra over finite fields
- `ZkStarks.Polynomials` - Polynomial spaces and vanishing polynomials
- `ZkStarks.ExtensionField` - Extension fields and Galois theory basics
- `ZkStarks.Prob` - Uniform, product, AIR, and canonical measure helpers

## References

- Paper: "A note on adding zero-knowledge to STARK" (2024)
-/

namespace ZkStarks

/-- Primary paper-facing theorem aliases for audit navigation. -/
def paperFacingEntryPoints : List String :=
  [ "ZkStarks.theorem4_protocol1_toy_iop_hvzk",
    "ZkStarks.theorem6_protocol3_modeled_layer_two_hvzk",
    "ZkStarks.theorem8_lagrange_modeled_hvzk" ]

end ZkStarks
```

The repository is deliberately small at the audit surface. There are no hidden Aristotle/dev modules in the root import closure; the root file points at the modules that matter for the paper proof path.

```bash
find ZkStarks -type f | sort
```

```output
ZkStarks/Basics.lean
ZkStarks/ExtensionField.lean
ZkStarks/LagrangeCode.lean
ZkStarks/Lemmas/AIR.lean
ZkStarks/Lemmas/AIRSemantics.lean
ZkStarks/Lemmas/Canonical.lean
ZkStarks/Lemmas/Decoupling.lean
ZkStarks/Lemmas/Evaluation.lean
ZkStarks/Lemmas/Lagrange.lean
ZkStarks/Polynomials.lean
ZkStarks/Prob.lean
ZkStarks/Prob/AIRPaper.lean
ZkStarks/Prob/AIRQuotient.lean
ZkStarks/Prob/Canonical.lean
ZkStarks/Prob/ProductMeasure.lean
ZkStarks/Prob/Uniform.lean
ZkStarks/Theorems/AIRZK.lean
ZkStarks/Theorems/CanonicalZK.lean
ZkStarks/Theorems/ToyZK.lean
```

## 1. Foundations: Fields, Polynomial Spaces, Vanishing Polynomials
The paper statements are generic in finite fields and field extensions. The Lean foundation starts with finite-dimensional polynomial spaces, vanishing polynomials over query domains, and extension-field evaluation infrastructure. These are the objects later reused by Lemma 1 (Extension field evaluation), Protocol 3 (IOP for AIR using DEEP-ALI), and the Lagrange path.

```bash
awk '{print}' ZkStarks/Basics.lean | sed -n '1,110p'
```

```output
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT

noncomputable section
open scoped BigOperators Classical

namespace ZkStarks

/-! ## Basic field and vector space definitions

This module provides the foundational linear algebra structures used throughout
the formalization, adopted from the splat architecture.

Key concepts:
- `Vec F n` - vectors of length n over field F
- `PolySpace F n` - polynomials of degree < n over field F
- Finite field basics for prime fields and extension fields
-/

section VectorSpaces

variable {F : Type*} [Field F]

/-- Column vectors of length `n` over `F`. We use functions `Fin n → F`. -/
abbrev Vec (F : Type*) (n : ℕ) := Fin n → F

/-- The space of polynomials over field F with degree strictly less than n.
    This is an n-dimensional vector space over F. -/
abbrev PolySpace (F : Type*) [Field F] (n : ℕ) :=
  Polynomial.degreeLT F n

namespace PolySpace

variable {n : ℕ}

/-- The dimension of the polynomial space equals n. -/
lemma dim_eq [Fintype F] : Module.finrank F (PolySpace F n) = n := by
  rw [PolySpace]
  -- Use the basis to show finrank equals n (the cardinality of Fin n)
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F n)]
  simp

/-- Access the underlying polynomial. -/
def toPoly (p : PolySpace F n) : Polynomial F := p.val

end PolySpace

end VectorSpaces

section FiniteFields

/-- A prime field F_p is represented as `ZMod p` where p is prime. -/
abbrev PrimeField (p : ℕ) [Fact p.Prime] := ZMod p

/-- Field extensions: We work with fields F that contain F_p as a subfield.
    Mathlib provides field extensions via `Algebra` typeclass. -/
class FieldExtension (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] where
  /-- The algebra structure witnessing F_p ⊆ F. -/
  algebra : Algebra (PrimeField p) F
  /-- The degree of the extension [F : F_p] = e. -/
  degree : ℕ
  finrank_eq_degree : Module.finrank (PrimeField p) F = degree

/-- The degree of a field extension [F : F_p]. -/
def extensionDegree (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [FieldExtension F p] : ℕ :=
  FieldExtension.degree F p

end FiniteFields

section Subspaces

variable {F : Type*} [Field F]

/-- Subspaces of `F^n` are Lean's `Submodule F (Fin n → F)`. -/
abbrev SubspaceVec (F : Type*) [Field F] (n : ℕ) := Submodule F (Vec F n)

end Subspaces

end ZkStarks
```

```bash
sed -n '1,140p' ZkStarks/Polynomials.lean
```

```output
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import ZkStarks.Basics

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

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
    all_goals simp [ha]; ring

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
```

```bash
sed -n '1,130p' ZkStarks/ExtensionField.lean
```

```output
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import ZkStarks.Basics
import ZkStarks.Polynomials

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

/-- The Galois group Gal(F/F_p) for a finite field extension. -/
abbrev GaloisGroupF := (GaloisField p e) ≃ₐ[ZMod p] (GaloisField p e)

/-- The orbit of a set Q ⊆ F under the action of the Galois group.
    This is the union of all Galois conjugates of elements in Q.
    For F_{p^e}/F_p, the Galois group is cyclic of order e. -/
def galoisOrbit (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  -- The Galois orbit is the image of Q under all powers of Frobenius
  -- For each x ∈ Q, its orbit is {x, x^p, x^{p^2}, ..., x^{p^{e-1}}}
  Q.biUnion (fun x => (Finset.range e).image (fun i => x ^ (p ^ i)))

namespace galoisOrbit

/-- The Galois orbit is invariant under the Galois group action.

    Key insight: The Galois group of F_{p^e}/F_p is cyclic of order e,
    generated by Frobenius φ(x) = x^p. For any σ ∈ Gal(F_{p^e}/F_p),
    there exists k such that σ acts as σ(x) = x^(p^k).

    If x = y^(p^i) is in the Galois orbit, then:
    σ(x) = σ(y^(p^i)) = σ(y)^(p^i) = y^(p^(k+i))

    Using Frobenius periodicity (y^(p^e) = y), this equals y^(p^((k+i) mod e)),
    which is in the orbit by definition. -/
lemma invariant_under_galois (Q : Finset (GaloisField p e)) :
    ∀ σ : GaloisGroupF, ∀ x ∈ galoisOrbit Q, σ.1 x ∈ galoisOrbit Q := by
  intro σ x hx
  -- Unpack the Galois orbit definition: x = y^(p^i) for some y ∈ Q, i < e
  simp only [galoisOrbit, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hx ⊢
  rcases hx with ⟨y, hyQ, i, hi, rfl⟩
  -- σ is a ring automorphism, so it preserves powers via AlgEquiv.map_pow
  have hσ_pow : σ.1 (y ^ (p ^ i)) = (σ.1 y) ^ (p ^ i) := by
    exact map_pow σ y (p ^ i)
  rw [hσ_pow]
  -- The Galois group is cyclic generated by Frobenius φ(z) = z^p
  -- Every σ equals Frobenius^n for some unique n < e (the finrank)
  have hσ_frob : ∃ k < e, σ.1 y = y ^ (p ^ k) := by
    have h_char := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (GaloisField p e)
    have h_finrank : Module.finrank (ZMod p) (GaloisField p e) = e := by
      apply GaloisField.finrank p
      exact ne_of_gt he.1
    -- Extract k from the bijection
    have h_surjective := h_char.2 σ
    rcases h_surjective with ⟨⟨k, hk⟩, hσ_eq⟩
    use k
    constructor
    · -- Show k < e using the finrank equality
      rw [h_finrank] at hk
      exact hk
    · -- Prove σ(y) = y^(p^k) using the characterization of Frobenius power
      rw [← hσ_eq]
      have h_frob_pow : ∀ (m : ℕ),
          (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p e) ^ m).1 y = y ^ (p ^ m) := by
        intro m
        induction m with
        | zero =>
          simp
        | succ m ih =>
          have h_pow : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p e) ^ (m + 1)).1 y =
              ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p e) ^ m).1
                ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p e)).1 y)) := by
            simp [pow_succ, AlgEquiv.mul_apply]
          rw [h_pow]
          have h_frob1 : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p e)).1 y = y ^ p := by
            -- Use simp with the coercion lemma
            have h_card : Fintype.card (ZMod p) = p := ZMod.card p
            simp [h_card]
          rw [h_frob1]
          -- Use the fact that ring automorphisms preserve powers
          have h_map_pow : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p e) ^ m).1 (y ^ p) =
              ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p e) ^ m).1 y) ^ p := by
            simp [map_pow]
          rw [h_map_pow, ih]
          -- Simplify: (y ^ p ^ m) ^ p = y ^ (p ^ m * p) = y ^ p ^ (m + 1)
          rw [← pow_mul, show p ^ m * p = p ^ (m + 1) by rw [pow_succ]]
      exact h_frob_pow k
  rcases hσ_frob with ⟨k, hk_lt, hk_eq⟩
  rw [hk_eq]
  -- Now σ(y)^(p^i) = y^(p^k)^(p^i) = y^(p^(k+i))
  -- Reduce (k+i) modulo e using Frobenius periodicity: y^(p^e) = y
  have h1 : (y ^ (p ^ k)) ^ (p ^ i) = y ^ (p ^ (k + i)) := by
    rw [← pow_mul, pow_add]
  rw [h1]
  -- The result is in the Galois orbit with index (k+i) % e
  use y, hyQ, (k + i) % e
  constructor
  · exact Nat.mod_lt _ he.1
  · -- Need to show: y^(p^(k+i)) = y^(p^((k+i) % e))
    -- Key property: For any element in F_{p^e}, x^(p^e) = x (Frobenius periodicity)
    haveI : Finite (GaloisField p e) := by infer_instance
    haveI : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
    have h_card : Fintype.card (GaloisField p e) = p ^ e := by
      rw [Nat.card_eq_fintype_card.symm]
      exact GaloisField.card p e (ne_of_gt he.1)
    have h_frob_period : ∀ (x : GaloisField p e), x ^ (p ^ e) = x := by
      intro x
      rw [← h_card]
      exact FiniteField.pow_card x
    -- Main lemma: y^(p^n) depends only on n mod e
    have h_frob_order : ∀ (n : ℕ), y ^ (p ^ (n % e)) = y ^ (p ^ n) := by
      intro n
      -- Use the division algorithm: n = e * (n/e) + n % e
      have h_div_mod : e * (n / e) + n % e = n := Nat.div_add_mod n e
      -- We need to show y^(p^(n % e)) = y^(p^n)
```

## 2. Lemma 1 (Extension field evaluation)
Lemma 1 is the measure-theoretic backbone: masked witness evaluations over an extension-field query set become independent of the witness once the randomizer degree has enough budget. The probability layer proves uniformity on the actual evaluation range, then the lemma layer packages single-witness and joint-witness statements.

```bash
for f in ZkStarks/Prob/ProductMeasure.lean ZkStarks/Lemmas/Evaluation.lean ZkStarks/Prob/Uniform.lean; do rg --with-filename -n '^(structure|def|theorem|lemma) ' "$f"; done | sed -n '1,160p'
```

```output
ZkStarks/Prob/ProductMeasure.lean:24:theorem uniform_product_cylinder {m n : ℕ} [NeZero m] [NeZero n]
ZkStarks/Prob/ProductMeasure.lean:53:theorem uniform_product_first_coord_bound {m n : ℕ} [NeZero m] [NeZero n]
ZkStarks/Prob/ProductMeasure.lean:63:theorem pi_map_eval_eq
ZkStarks/Prob/ProductMeasure.lean:75:theorem pi_eq_of_map_eval_eq
ZkStarks/Prob/ProductMeasure.lean:95:theorem pi_eq_iff_map_eval_eq
ZkStarks/Lemmas/Evaluation.lean:82:def galoisClosure (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
ZkStarks/Lemmas/Evaluation.lean:88:lemma galoisClosure_card_bound (Q : Finset (GaloisField p e)) :
ZkStarks/Lemmas/Evaluation.lean:100:structure QuerySet' (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
ZkStarks/Lemmas/Evaluation.lean:135:lemma galoisClosure_card_le_h
ZkStarks/Lemmas/Evaluation.lean:157:lemma qF_card_mul_le_h
ZkStarks/Lemmas/Evaluation.lean:203:theorem lemma1_extension_field_evaluation
ZkStarks/Lemmas/Evaluation.lean:251:theorem lemma1_single_witness
ZkStarks/Lemmas/Evaluation.lean:294:def JointEvaluationSpace
ZkStarks/Lemmas/Evaluation.lean:320:def jointRandomizedWitnessEvaluationFun
ZkStarks/Lemmas/Evaluation.lean:332:def jointRandomizedWitnessEvaluationMeasure
ZkStarks/Lemmas/Evaluation.lean:347:def jointRandomizedWitnessEvaluationProbabilityMeasure
ZkStarks/Lemmas/Evaluation.lean:360:lemma jointRandomizedWitnessEvaluationMeasure_eq_pi
ZkStarks/Lemmas/Evaluation.lean:403:lemma jointRandomizedWitnessEvaluationMeasure_congr
ZkStarks/Lemmas/Evaluation.lean:420:lemma jointRandomizedWitnessEvaluationMeasure_map_eval
ZkStarks/Lemmas/Evaluation.lean:454:lemma uniformEvaluationProbabilityMeasure_isProbabilityMeasure
ZkStarks/Lemmas/Evaluation.lean:472:lemma uniformEvaluationProbabilityMeasure_apply_singleton
ZkStarks/Lemmas/Evaluation.lean:483:lemma randomizedWitnessEvaluationMeasure_univ
ZkStarks/Lemmas/Evaluation.lean:499:lemma jointRandomizedWitnessEvaluationMeasure_univ
ZkStarks/Lemmas/Evaluation.lean:524:lemma jointRandomizedWitnessEvaluationProbabilityMeasure_isProbabilityMeasure
ZkStarks/Lemmas/Evaluation.lean:548:lemma jointRandomizedWitnessEvaluationMeasure_witness_independent_of_degreeReduction
ZkStarks/Lemmas/Evaluation.lean:570:lemma jointRandomizedWitnessEvaluationMeasure_witness_independent_of_card_mul_le
ZkStarks/Lemmas/Evaluation.lean:590:lemma jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
ZkStarks/Lemmas/Evaluation.lean:613:lemma jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
ZkStarks/Lemmas/Evaluation.lean:663:def MultiWitnessEvaluationUniform
ZkStarks/Lemmas/Evaluation.lean:680:theorem extension_field_evaluation
ZkStarks/Lemmas/Evaluation.lean:699:theorem uniform_distribution_eval
ZkStarks/Prob/Uniform.lean:97:def PolynomialsDegreeLt (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
ZkStarks/Prob/Uniform.lean:105:def PolynomialsDegreeLt.fromCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
ZkStarks/Prob/Uniform.lean:122:def PolynomialsDegreeLt.toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
ZkStarks/Prob/Uniform.lean:128:lemma PolynomialsDegreeLt.fromCoeffs_toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
ZkStarks/Prob/Uniform.lean:159:def PolynomialsDegreeLt.equivFun {p : ℕ} [Fact p.Prime] {h : ℕ} :
ZkStarks/Prob/Uniform.lean:198:def PolynomialsDegreeLt.zero {p : ℕ} [Fact p.Prime] {h : ℕ} : PolynomialsDegreeLt p h :=
ZkStarks/Prob/Uniform.lean:204:def PolynomialsDegreeLt.add {p : ℕ} [Fact p.Prime] {h : ℕ}
ZkStarks/Prob/Uniform.lean:210:def PolynomialsDegreeLt.neg {p : ℕ} [Fact p.Prime] {h : ℕ}
ZkStarks/Prob/Uniform.lean:217:def PolynomialsDegreeLt.sub {p : ℕ} [Fact p.Prime] {h : ℕ}
ZkStarks/Prob/Uniform.lean:239:lemma card_polynomials_degree_lt (p : ℕ) [Fact p.Prime] (h : ℕ) :
ZkStarks/Prob/Uniform.lean:257:def uniformPolynomialMeasure
ZkStarks/Prob/Uniform.lean:267:def uniformPolynomialProbabilityMeasure
ZkStarks/Prob/Uniform.lean:279:lemma uniformPolynomialProbabilityMeasure_isProbabilityMeasure
ZkStarks/Prob/Uniform.lean:315:def galoisClosure
ZkStarks/Prob/Uniform.lean:322:lemma galoisClosure_card_bound
ZkStarks/Prob/Uniform.lean:330:def EvaluationSpace
ZkStarks/Prob/Uniform.lean:357:def evaluationFun
ZkStarks/Prob/Uniform.lean:365:def evaluationMeasure
ZkStarks/Prob/Uniform.lean:384:def evaluationProbabilityMeasure
ZkStarks/Prob/Uniform.lean:397:def uniformEvaluationMeasure
ZkStarks/Prob/Uniform.lean:407:def uniformEvaluationProbabilityMeasure
ZkStarks/Prob/Uniform.lean:446:def restrictedEvaluationMap
ZkStarks/Prob/Uniform.lean:458:def EvaluationRange
ZkStarks/Prob/Uniform.lean:470:def EvaluationRangeDegreeReduction
ZkStarks/Prob/Uniform.lean:478:lemma eval₂_modByMonic_eq_of_eval₂_eq_zero
ZkStarks/Prob/Uniform.lean:503:theorem evaluationRangeDegreeReduction_of_base_vanishing
ZkStarks/Prob/Uniform.lean:528:def galoisClosureMinpolyProduct
ZkStarks/Prob/Uniform.lean:533:lemma minpoly_eval₂_frobenius_pow_eq_zero
ZkStarks/Prob/Uniform.lean:542:lemma galoisClosureMinpolyProduct_monic
ZkStarks/Prob/Uniform.lean:550:lemma galoisClosureMinpolyProduct_degree_le
ZkStarks/Prob/Uniform.lean:571:lemma galoisClosureMinpolyProduct_eval₂_eq_zero
ZkStarks/Prob/Uniform.lean:589:theorem evaluationRangeDegreeReduction_of_card_mul_le
ZkStarks/Prob/Uniform.lean:622:def restrictedEvaluationMapToRange
ZkStarks/Prob/Uniform.lean:629:def zeroEvaluationRange
ZkStarks/Prob/Uniform.lean:635:def EvaluationRange.inclusion
ZkStarks/Prob/Uniform.lean:642:def evaluationRangeMeasure
ZkStarks/Prob/Uniform.lean:653:def evaluationRangeProbabilityMeasure
ZkStarks/Prob/Uniform.lean:665:def uniformEvaluationRangeProbabilityMeasure
ZkStarks/Prob/Uniform.lean:675:lemma evaluationMeasure_eq_map_evaluationRangeMeasure
ZkStarks/Prob/Uniform.lean:692:lemma evaluationProbabilityMeasure_eq_map_evaluationRangeProbabilityMeasure
ZkStarks/Prob/Uniform.lean:712:lemma evaluationMap_surjective_onto_range
ZkStarks/Prob/Uniform.lean:727:def restrictedEvaluationMapToRangeFiberEquivZero
ZkStarks/Prob/Uniform.lean:780:theorem restrictedEvaluationMapToRange_constant_fibers
ZkStarks/Prob/Uniform.lean:792:lemma restrictedEvaluationMapToRange_zero_fiber_card_ne_zero
ZkStarks/Prob/Uniform.lean:805:def restrictedEvalMapOnReps
ZkStarks/Prob/Uniform.lean:831:def randomizedWitnessEval
ZkStarks/Prob/Uniform.lean:845:def randomizedWitnessEvaluationFun
ZkStarks/Prob/Uniform.lean:855:def randomizedWitnessEvaluationMeasure
ZkStarks/Prob/Uniform.lean:870:def randomizedWitnessEvaluationProbabilityMeasure
ZkStarks/Prob/Uniform.lean:885:lemma vanishingPoly_eval₂_eq_zero_iff_mem_image
ZkStarks/Prob/Uniform.lean:910:lemma vanishingPoly_eval₂_ne_zero_of_not_mem_image
ZkStarks/Prob/Uniform.lean:920:lemma galoisClosure_disjoint_from_trace_image
ZkStarks/Prob/Uniform.lean:957:def evaluationAffineEquiv
ZkStarks/Prob/Uniform.lean:988:theorem evaluationAffine_preserves_EvaluationRange_of_degreeReduction
ZkStarks/Prob/Uniform.lean:1035:lemma evaluationAffineRangeMap_val
ZkStarks/Prob/Uniform.lean:1049:lemma evaluationAffineRangeMap_injective
ZkStarks/Prob/Uniform.lean:1085:lemma map_count_eq_of_equiv
ZkStarks/Prob/Uniform.lean:1104:lemma map_uniformEvaluationRangeProbabilityMeasure_affine_eq
ZkStarks/Prob/Uniform.lean:1126:lemma map_count_EvaluationRange_affine_eq
ZkStarks/Prob/Uniform.lean:1142:lemma card_eq_card_mul_of_constant_fibers
ZkStarks/Prob/Uniform.lean:1157:lemma card_preimage_eq_card_mul_of_constant_fibers
ZkStarks/Prob/Uniform.lean:1192:lemma map_count_eq_smul_count_of_constant_fibers
ZkStarks/Prob/Uniform.lean:1217:theorem evaluationRangeMeasure_eq_smul_count
ZkStarks/Prob/Uniform.lean:1234:lemma map_normalizedCount_eq_normalizedCount_of_constant_fibers
ZkStarks/Prob/Uniform.lean:1272:theorem evaluationRangeProbabilityMeasure_eq_uniform_of_constant_fibers
ZkStarks/Prob/Uniform.lean:1293:theorem evaluationRangeProbabilityMeasure_eq_uniform
ZkStarks/Prob/Uniform.lean:1310:lemma map_uniformEvaluationMeasure_affine_eq
ZkStarks/Prob/Uniform.lean:1325:lemma randomizedWitnessEvaluationMeasure_eq_map_evaluationMeasure
ZkStarks/Prob/Uniform.lean:1343:lemma randomizedWitnessEvaluationMeasure_eq_map_range
ZkStarks/Prob/Uniform.lean:1378:theorem randomizedWitnessEvaluationMeasure_eq_smul_uniformRangeAmbient
ZkStarks/Prob/Uniform.lean:1430:theorem witness_independence_of_degreeReduction
ZkStarks/Prob/Uniform.lean:1466:theorem witness_independence_of_card_mul_le
ZkStarks/Prob/Uniform.lean:1486:lemma randomizedWitnessEvaluationProbabilityMeasure_eq_map_evaluationProbabilityMeasure
ZkStarks/Prob/Uniform.lean:1506:lemma randomizedWitnessEvaluationProbabilityMeasure_eq_map_range
ZkStarks/Prob/Uniform.lean:1544:theorem randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient
ZkStarks/Prob/Uniform.lean:1588:theorem witness_independence_probability_of_degreeReduction
ZkStarks/Prob/Uniform.lean:1621:theorem witness_independence_probability_of_card_mul_le
ZkStarks/Prob/Uniform.lean:1660:def reedSolomonMatrix {m n : ℕ} (αs : Fin m → F) : Matrix (Fin m) (Fin n) F :=
ZkStarks/Prob/Uniform.lean:1668:def codeHasDistanceAtLeast {m n : ℕ} (G : Matrix (Fin m) (Fin n) F) (d : ℕ) : Prop :=
ZkStarks/Prob/Uniform.lean:1680:lemma zero_positions_card_le_of_distance
ZkStarks/Prob/Uniform.lean:1707:lemma card_eval_zero_le_natDegree_of_injective
ZkStarks/Prob/Uniform.lean:1730:lemma reed_solomon_distance
ZkStarks/Prob/Uniform.lean:1858:lemma reedSolomonMatrix_surjective
ZkStarks/Prob/Uniform.lean:1907:structure EvaluationsUniform
ZkStarks/Prob/Uniform.lean:1927:theorem evaluationsUniform_of_card_mul_le
ZkStarks/Prob/Uniform.lean:1951:structure EvaluationsIndependent
```

The key source types are `PolynomialsDegreeLt`, the evaluation range, and randomized witness evaluation measures. The theorem path avoids an ambient full-function-space bridge: uniformity is proved on the range and then transported through affine translations.

```bash
sed -n '90,175p' ZkStarks/Prob/Uniform.lean
```

```output
As a vector space, it has dimension h with basis {1, X, X², ..., X^{h-1}}.

The uniform measure assigns equal probability 1/p^h to each polynomial.
-/

/-- The finite type of polynomials of degree < h over ZMod p.
    This is the sample space for randomizers. -/
def PolynomialsDegreeLt (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
  { poly : Polynomial (ZMod p) // poly.degree < h }

-- Polynomials of degree < h are equivalent to functions Fin h → ZMod p
-- via their coefficients. This gives us the Fintype instance.

/-- The monomial basis construction: given coefficients for degrees 0..h-1,
    build the polynomial Σᵢ cᵢ·Xⁱ -/
def PolynomialsDegreeLt.fromCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (coeffs : Fin h → ZMod p) : PolynomialsDegreeLt p h :=
  ⟨∑ i : Fin h, Polynomial.monomial i.val (coeffs i), by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial]
    split_ifs with h_eq
    · -- Case: m = i.val, but i.val < h ≤ m, contradiction
      omega
    · -- Case: m ≠ i.val, coefficient is 0
      rfl
  ⟩

/-- Extract coefficients from a polynomial of degree < h -/
def PolynomialsDegreeLt.toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (poly : PolynomialsDegreeLt p h) : Fin h → ZMod p :=
  fun i => poly.val.coeff i.val

/-- Reconstructing a bounded-degree polynomial from its coefficients is exact.
    This is the local analogue of the coefficient-recovery lemmas used in `splat`. -/
lemma PolynomialsDegreeLt.fromCoeffs_toCoeffs {p : ℕ} [Fact p.Prime] {h : ℕ}
    (poly : PolynomialsDegreeLt p h) :
    PolynomialsDegreeLt.fromCoeffs (PolynomialsDegreeLt.toCoeffs poly) = poly := by
  apply Subtype.ext
  ext m
  change (∑ i : Fin h, Polynomial.monomial i.val (poly.val.coeff i.val)).coeff m = poly.val.coeff m
  by_cases hm : m < h
  · let i : Fin h := ⟨m, hm⟩
    rw [Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hji
      have hne : j.val ≠ m := by
        intro h_eq
        apply hji
        exact Fin.eq_of_val_eq (h_eq.trans rfl)
      simp [Polynomial.coeff_monomial, hne]
    · simp [i]
  · have hzero : poly.val.coeff m = 0 := by
      have hdeg : poly.val.degree < h := poly.2
      rw [Polynomial.degree_lt_iff_coeff_zero] at hdeg
      exact hdeg m (le_of_not_gt hm)
    rw [Polynomial.finset_sum_coeff, hzero]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial]
    by_cases h_eq : i.val = m
    · exfalso
      exact hm (h_eq.symm ▸ i.is_lt)
    · simp [h_eq]

def PolynomialsDegreeLt.equivFun {p : ℕ} [Fact p.Prime] {h : ℕ} :
    PolynomialsDegreeLt p h ≃ (Fin h → ZMod p) where
  toFun := PolynomialsDegreeLt.toCoeffs
  invFun := PolynomialsDegreeLt.fromCoeffs
  left_inv poly := by
    simpa using PolynomialsDegreeLt.fromCoeffs_toCoeffs poly
  right_inv coeffs := by
    -- Proof that toCoeffs ∘ fromCoeffs = id
    funext i
    simp [toCoeffs, fromCoeffs, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    -- After simplification, we have a sum over Fin h where each term is:
    -- if x.val = i.val then coeffs x else 0
    -- Only x = i contributes, giving coeffs i
    rw [Finset.sum_eq_single i]
    · -- Case x = i: the if condition is true, giving coeffs i
      simp
    · -- Case x ≠ i: the if condition is false, giving 0
```

```bash
sed -n '458,610p' ZkStarks/Prob/Uniform.lean
```

```output
def EvaluationRange
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) : Type :=
  Set.range (restrictedEvaluationMap Q h)

/-- Degree-reduction target for the corrected range model.

    This is the exact algebraic fact needed to replace ambient bridge hypotheses
    downstream: every base-field polynomial has a degree-`< h` representative
    with the same evaluations on the Galois-closed query set. For Galois-closed
    sets this should follow by reducing modulo the closure vanishing polynomial,
    whose coefficients should lie in the base field. -/
def EvaluationRangeDegreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ) : Prop :=
  ∀ f : Polynomial (ZMod p),
    ∃ r : PolynomialsDegreeLt p h, restrictedEvaluationMap Q h r = evaluationFun Q f

/-- Reducing a polynomial modulo a monic polynomial that vanishes at `x`
    preserves its value at `x`. -/
lemma eval₂_modByMonic_eq_of_eval₂_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {P f : Polynomial (ZMod p)} {x : GaloisField p e}
    (hP : P.Monic)
    (hx : P.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x = 0) :
    (f %ₘ P).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x =
      f.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x := by
  have h := congrArg
    (fun poly : Polynomial (ZMod p) =>
      poly.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x)
    (Polynomial.modByMonic_add_div f hP)
  change (f %ₘ P + P * (f /ₘ P)).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) x =
    f.eval₂ (algebraMap (ZMod p) (GaloisField p e)) x at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hx, zero_mul, add_zero] at h
  exact h

/-- Degree reduction from any monic base-field polynomial that vanishes on
    the Galois-closed query set.

    This is the reusable algebraic core: once such a `P` is available, ordinary
    polynomial remainder gives the desired representative of degree `< h`. Below
    we instantiate `P` as the product of the minimal polynomials of the original
    query points, avoiding a separate coefficient-descent proof for the
    extension-field vanishing polynomial of `Q̄`. -/
theorem evaluationRangeDegreeReduction_of_base_vanishing
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    {P : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish :
      ∀ q : galoisClosure Q,
        P.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q = 0) :
    EvaluationRangeDegreeReduction Q h := by
  intro f
  let r : PolynomialsDegreeLt p h :=
    ⟨f %ₘ P, (Polynomial.degree_modByMonic_lt f hP_monic).trans_le hP_degree⟩
  refine ⟨r, ?_⟩
  funext q
  exact eval₂_modByMonic_eq_of_eval₂_eq_zero (P := P) (f := f)
    hP_monic (hP_vanish q)

/-- A base-field polynomial that vanishes on the Galois closure of `Q`.

    Instead of descending the extension-field vanishing polynomial of `Q̄`, we
    multiply the minimal polynomials of the original query points. This is a
    more direct Lean formulation of the same paper idea: each minimal polynomial
    has base-field coefficients and vanishes on the full Frobenius orbit of its
    query point. -/
def galoisClosureMinpolyProduct
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) : Polynomial (ZMod p) :=
  Q.prod (fun q => minpoly (ZMod p) q)

lemma minpoly_eval₂_frobenius_pow_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (x : GaloisField p e) (i : ℕ) :
    (minpoly (ZMod p) x).eval₂ (algebraMap (ZMod p) (GaloisField p e))
      (x ^ (p ^ i)) = 0 := by
  rw [eval_frobenius_commute]
  rw [← Polynomial.aeval_def, minpoly.aeval]
  exact zero_pow (pow_ne_zero i (Fact.out : Nat.Prime p).ne_zero)

lemma galoisClosureMinpolyProduct_monic
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) :
    (galoisClosureMinpolyProduct Q).Monic := by
  rw [galoisClosureMinpolyProduct]
  exact Polynomial.monic_prod_of_monic Q (fun q => minpoly (ZMod p) q)
    (fun q _ => minpoly.monic (Algebra.IsIntegral.isIntegral q))

lemma galoisClosureMinpolyProduct_degree_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) :
    (galoisClosureMinpolyProduct Q).degree ≤ e * Q.card := by
  refine Polynomial.degree_le_of_natDegree_le ?_
  rw [galoisClosureMinpolyProduct]
  rw [Polynomial.natDegree_prod_of_monic]
  · calc
      ∑ x ∈ Q, (minpoly (ZMod p) x).natDegree
          ≤ ∑ _x ∈ Q, e := by
              refine Finset.sum_le_sum ?_
              intro x _hx
              calc
                (minpoly (ZMod p) x).natDegree
                    ≤ Module.finrank (ZMod p) (GaloisField p e) := minpoly.natDegree_le x
                _ = e := GaloisField.finrank p (ne_of_gt (Fact.out : e > 0))
      _ = e * Q.card := by
          simp [mul_comm]
  · intro x _hx
    exact minpoly.monic (Algebra.IsIntegral.isIntegral x)

lemma galoisClosureMinpolyProduct_eval₂_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (q : galoisClosure Q) :
    (galoisClosureMinpolyProduct Q).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) q = 0 := by
  rcases q with ⟨q, hq⟩
  simp only [galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range] at hq
  rcases hq with ⟨x, hxQ, i, _hi, rfl⟩
  rw [galoisClosureMinpolyProduct]
  rw [Polynomial.eval₂_finset_prod]
  exact Finset.prod_eq_zero hxQ (minpoly_eval₂_frobenius_pow_eq_zero x i)

/-- The paper-shaped degree-reduction theorem for base-field evaluations.

    If the randomizer degree bound dominates the total Frobenius-orbit budget
    `e * |Q|`, every base-field polynomial has a degree-`< h` representative
    with the same evaluations on the Galois closure. -/
theorem evaluationRangeDegreeReduction_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (h : ℕ)
    (h_card : e * Q.card ≤ h) :
    EvaluationRangeDegreeReduction Q h := by
  have h_card' : (e * Q.card : WithBot ℕ) ≤ (h : WithBot ℕ) := by
    exact_mod_cast h_card
  exact evaluationRangeDegreeReduction_of_base_vanishing Q h
    (galoisClosureMinpolyProduct_monic Q)
    ((galoisClosureMinpolyProduct_degree_le Q).trans h_card')
    (galoisClosureMinpolyProduct_eval₂_eq_zero Q)

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {h : ℕ} : Fintype (EvaluationRange Q h) := by
  unfold EvaluationRange
  infer_instance

instance {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {h : ℕ} : Nonempty (EvaluationRange Q h) := by
  let r : PolynomialsDegreeLt p h :=
    Classical.choice (inferInstance : Nonempty (PolynomialsDegreeLt p h))
  exact ⟨⟨restrictedEvaluationMap Q h r, ⟨r, rfl⟩⟩⟩
```

```bash
sed -n '1430,1515p' ZkStarks/Prob/Uniform.lean
```

```output
theorem witness_independence_of_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : EvaluationRangeDegreeReduction Q h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationMeasure H w1 Q h =
      randomizedWitnessEvaluationMeasure H w2 Q h := by
  have h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0 := by
    intro q
    exact vanishingPoly_eval₂_ne_zero_of_not_mem_image H
      (galoisClosure_disjoint_from_trace_image H Q h_disjoint q q.property)
  calc
    randomizedWitnessEvaluationMeasure H w1 Q h
        = ((Fintype.card { r : PolynomialsDegreeLt p h //
            restrictedEvaluationMapToRange Q h r = zeroEvaluationRange Q h } : ℕ) : ℝ≥0∞) •
            Measure.map (EvaluationRange.inclusion Q h)
              (Measure.count : Measure (EvaluationRange Q h)) := by
              exact randomizedWitnessEvaluationMeasure_eq_smul_uniformRangeAmbient
                H w1 Q h h_reduce h_nonzero
    _ = randomizedWitnessEvaluationMeasure H w2 Q h := by
              symm
              exact randomizedWitnessEvaluationMeasure_eq_smul_uniformRangeAmbient
                H w2 Q h h_reduce h_nonzero

/-- Count-measure witness independence from the paper-shaped degree budget
    `e * |Q| ≤ h`. This is the concrete replacement for passing an abstract
    `EvaluationRangeDegreeReduction` hypothesis. -/
theorem witness_independence_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w1 w2 : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    randomizedWitnessEvaluationMeasure H w1 Q h =
      randomizedWitnessEvaluationMeasure H w2 Q h := by
  exact witness_independence_of_degreeReduction H w1 w2 Q h
    (evaluationRangeDegreeReduction_of_card_mul_le Q h h_card) h_disjoint

/-- Probability analogue: randomized witness evaluation is plain evaluation
    followed by the affine bijection. -/
lemma randomizedWitnessEvaluationProbabilityMeasure_eq_map_evaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_nonzero : ∀ q : galoisClosure Q,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) (GaloisField p e)) q ≠ 0) :
    randomizedWitnessEvaluationProbabilityMeasure H w Q h =
      Measure.map (evaluationAffineEquiv H w Q h_nonzero) (evaluationProbabilityMeasure Q h) := by
  rw [randomizedWitnessEvaluationProbabilityMeasure, evaluationProbabilityMeasure, Measure.map_map
    Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- The normalized randomized witness law is the pushforward of the corrected
    range-valued randomizer law through the affine map into the ambient
    evaluation space. -/
lemma randomizedWitnessEvaluationProbabilityMeasure_eq_map_range
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
```

`ZkStarks.Lemmas.Evaluation` lifts the single-witness law to the joint transcript used by the theorem wrappers. This is where the paper's multiple witness polynomials become a product/joint evaluation law.

```bash
sed -n '80,235p' ZkStarks/Lemmas/Evaluation.lean
```

```output
/-- The Galois closure of a set Q ⊆ F, denoted Q̄ in the paper.
    This is the union of all Galois orbits of elements in Q. -/
def galoisClosure (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  galoisOrbit Q

omit he in
/-- The size of the Galois closure satisfies |Q̄| ≤ e · |Q|.
    This is because each element of Q has at most e conjugates. -/
lemma galoisClosure_card_bound (Q : Finset (GaloisField p e)) :
    (galoisClosure Q).card ≤ e * Q.card := by
  apply galoisOrbit.card_bound

/-! ## Query Set Structure

The query set structure captures Q_F (extension field queries) and Q_D
(base field domain queries) with their cardinality bounds and disjointness
from the trace domain H.
-/

/-- The combined query set structure for Lemma 1 (Extension field evaluation). -/
structure QuerySet' (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p)) (h : ℕ) (n_F n_D : ℕ) where
  /-- Extension field queries (out-of-domain) -/
  Q_F : Finset (GaloisField p e)
  /-- Base field domain queries (in-domain, but outside H) -/
  Q_D : Finset (ZMod p)
  /-- Cardinality bound: |Q_F| ≤ n_F -/
  h_Q_F_card : Q_F.card ≤ n_F
  /-- Cardinality bound: |Q_D| ≤ n_D -/
  h_Q_D_card : Q_D.card ≤ n_D
  /-- Q_F is disjoint from H (trace domain), i.e., Q_F ∩ H = ∅ -/
  h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))
  /-- Q_D is disjoint from H (trace domain) -/
  h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H

/-! ## Cardinality Bound Proof

The key bound: |Q̄| ≤ e·n_F + n_D ≤ h

Since Q_D ⊆ F_p (the base field), elements of Q_D are fixed by the Galois group,
so they don't expand the Galois closure. Only Q_F contributes to the closure size:
|Q̄| ≤ e·|Q_F| ≤ e·n_F ≤ e·n_F + n_D ≤ h.
-/

section CardinalityBound

variable {H : Finset (ZMod p)}  -- Trace domain
variable {h : ℕ}              -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds

/-- The size of the Galois closure satisfies the key bound:
    |Q̄| ≤ e·n_F ≤ h (when the condition from the paper holds).

    The theorem-level uniformity path below uses the sharper degree budget
    `e * |Q_F| ≤ h` and the corrected range codomain. -/
lemma galoisClosure_card_le_h
    {H : Finset (ZMod p)}
    {h : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H h n_F n_D)
    (h_bound : e * n_F + n_D ≤ h) :
    (galoisClosure qs.Q_F).card ≤ h := by
  -- Step 1: |Q̄| ≤ e · |Q_F| (each element has at most e conjugates)
  have h_Qbar_card : (galoisClosure qs.Q_F).card ≤ e * qs.Q_F.card := by
    apply galoisClosure_card_bound
  -- Step 2: |Q_F| ≤ n_F (by the query set bound)
  have h_Q_F_le_n_F : qs.Q_F.card ≤ n_F := qs.h_Q_F_card
  -- Step 3: e · |Q_F| ≤ e · n_F (multiply the inequality)
  have h_e_Q_F_le_e_n_F : e * qs.Q_F.card ≤ e * n_F := by
    apply Nat.mul_le_mul_left
    exact h_Q_F_le_n_F
  -- Step 4: Combine: |Q̄| ≤ e·|Q_F| ≤ e·n_F ≤ e·n_F + n_D ≤ h
  linarith [h_Qbar_card, h_e_Q_F_le_e_n_F, h_bound]

/-- The concrete degree budget used by the range-model degree-reduction theorem:
    `e * |Q_F| ≤ h`. This follows directly from the paper's
    `e * n_F + n_D ≤ h` query budget and `|Q_F| ≤ n_F`. -/
lemma qF_card_mul_le_h
    {H : Finset (ZMod p)}
    {h : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H h n_F n_D)
    (h_bound : e * n_F + n_D ≤ h) :
    e * qs.Q_F.card ≤ h := by
  have h_e_Q_F_le_e_n_F : e * qs.Q_F.card ≤ e * n_F := by
    exact Nat.mul_le_mul_left e qs.h_Q_F_card
  linarith [h_e_Q_F_le_e_n_F, h_bound]

end CardinalityBound

/-! ## Lemma 1 (Extension field evaluation): The Main Theorem

**Lemma 1 (Extension field evaluation):**

For query sets Q_F ⊆ F \ H and Q_D ⊆ D with |Q_F| ≤ n_F and |Q_D| ≤ n_D,
and when e·n_F + n_D ≤ h, the joint distribution of evaluations
(ŵ_i(z))_{z∈Q̄, i∈[M]} is:
1. Uniform over F^{M·|Q̄|}
2. Independent of the witness polynomials w_i

This theorem applies the measure-theoretic results from `Prob.Uniform` to
establish the key properties needed for zero-knowledge.
-/

section Lemma1Proof

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns

/-- The main theorem: Lemma 1 (Extension field evaluation) is uniform and independent.

    This is the foundational lemma for the zero-knowledge property. It establishes
    that when the randomizer degree is large enough (h ≥ e·n_F + n_D), the
    evaluations of randomized witnesses are uniformly distributed and do not
    reveal information about the underlying witnesses.

    **Proof structure:**
    1. Show the paper-shaped degree budget `e * |Q_F| ≤ h`
    2. Apply range-valued randomized-witness uniformity
    3. Apply bridge-free witness independence
    -/
theorem lemma1_extension_field_evaluation
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0) :
    -- Assume measurable space structures exist
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    -- Conclusion: Evaluations are uniform and independent for each witness
    ∀ (i : Fin M),
      EvaluationsUniform H (w i) qs.Q_F hdeg ∧
      EvaluationsIndependent H qs.Q_F hdeg := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 i
  -- Step 1: Prove |Q̄| ≤ hdeg and `e * |Q_F| ≤ hdeg`
  have h_card : (galoisClosure qs.Q_F).card ≤ hdeg :=
    galoisClosure_card_le_h qs h_bound
  have h_degree_budget : e * qs.Q_F.card ≤ hdeg :=
    qF_card_mul_le_h qs h_bound
  -- Step 2: Prove corrected range-valued uniformity.
  have h_uniform : EvaluationsUniform H (w i) qs.Q_F hdeg :=
    evaluationsUniform_of_card_mul_le H (w i) qs.Q_F hdeg
      h_degree_budget qs.h_Q_F_disjoint
  -- Step 3: Prove independence using the bridge-free independence theorem.
  have h_independent :
    ∀ (w1 w2 : Polynomial (ZMod p)),
```

```bash
sed -n '55,125p' ZkStarks/Prob/ProductMeasure.lean
```

```output
    (h : uniformOn (Set.univ : Set (Fin m)) { i | P i } ≤ p) :
    uniformOn (Set.univ : Set (Fin m × Fin n)) { ω | P ω.1 } ≤ p := by
  convert h using 1
  convert uniform_product_cylinder { i : Fin m | P i } using 1
  infer_instance

/-- The coordinate marginal of a finite product probability measure is the
corresponding factor measure. -/
theorem pi_map_eval_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    Measure.map (Function.eval i) (Measure.pi μ) = μ i := by
  exact (MeasureTheory.measurePreserving_eval (μ := μ) i).map_eq

/-- Product probability measures on a finite function space are determined by their
coordinate marginals. This is the exact product-measure version of the stronger
arbitrary-joint-distribution principle that remains assumed elsewhere. -/
theorem pi_eq_of_map_eval_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, Measure.map (Function.eval i) (Measure.pi μ) = Measure.map (Function.eval i) (Measure.pi ν)) :
    Measure.pi μ = Measure.pi ν := by
  have hfactor : ∀ i, μ i = ν i := by
    intro i
    calc
      μ i = Measure.map (Function.eval i) (Measure.pi μ) := by
        symm
        exact pi_map_eval_eq μ i
      _ = Measure.map (Function.eval i) (Measure.pi ν) := h i
      _ = ν i := pi_map_eval_eq ν i
  have hμν : μ = ν := funext hfactor
  simp [hμν]

/-- For finite product probability measures, equality of full measures is equivalent
to equality of all coordinate marginals. -/
theorem pi_eq_iff_map_eval_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.pi μ = Measure.pi ν ↔
      ∀ i, Measure.map (Function.eval i) (Measure.pi μ) = Measure.map (Function.eval i) (Measure.pi ν) := by
  constructor
  · intro h i
    simp [h]
  · exact pi_eq_of_map_eval_eq μ ν

end ZkStarks.Prob
```

## 3. Protocol 1 (Toy IOP using FRI) and Theorem 4
The toy wrapper is the cleanest end-to-end instance. It defines honest and simulator transcript measures directly from `jointRandomizedWitnessEvaluationMeasure`, proves equality via Lemma 1 (Extension field evaluation), and exposes the paper-facing alias `theorem4_protocol1_toy_iop_hvzk`.

```bash
rg -n '^(structure|def|theorem|lemma) ' ZkStarks/Theorems/ToyZK.lean
```

```output
42:def toyWitnessQuerySet
50:lemma toyWitnessQuerySet_disjoint
73:def toyMixedQueryVanishingProduct
79:lemma toyMixedQueryVanishingProduct_monic
86:lemma toyMixedQueryVanishingProduct_degree_le
100:lemma toyMixedQueryVanishingProduct_eval₂_eq_zero
124:lemma toyWitnessQuerySet_degreeReduction
153:def ProtocolTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
161:def ToyFullWitnessTranscript
242:def honestTranscriptMeasure
265:def simulatorTranscriptMeasure
283:def honestTranscriptProbabilityMeasure
299:def simulatorTranscriptProbabilityMeasure
324:def fullHonestTranscriptMeasure
340:def fullSimulatorTranscriptMeasure
355:def fullHonestTranscriptProbabilityMeasure
371:def fullSimulatorTranscriptProbabilityMeasure
414:structure ToyProtocolZK
476:structure ToyFullWitnessProtocolZK
520:theorem toy_protocol_zk
561:theorem toy_full_witness_protocol_zk
594:theorem toy_full_witness_protocol_zk_of_bound
610:theorem theorem4_protocol1_toy_iop_hvzk
```

```bash
sed -n '40,180p' ZkStarks/Theorems/ToyZK.lean
```

```output
/-- The paper's witness-query set for Protocol 1 (Toy IOP using FRI): extension-field queries
    together with embedded base-field `Q_D` queries. -/
def toyWitnessQuerySet
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) : Finset (GaloisField p e) :=
  qs.Q_F ∪ qs.Q_D.image (algebraMap (ZMod p) (GaloisField p e))

/-- The full toy witness-query set avoids the trace domain when the original
    `Q_F` and `Q_D` query sets do. -/
lemma toyWitnessQuerySet_disjoint
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) :
    ∀ q ∈ toyWitnessQuerySet qs,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  intro q hq h_trace
  have h_trace_image : q ∈ H.image (algebraMap (ZMod p) (GaloisField p e)) := h_trace
  simp only [toyWitnessQuerySet, Finset.mem_union, Finset.mem_image] at hq
  simp only [Finset.mem_image] at h_trace
  rcases hq with hqF | ⟨x, hxQD, hxq⟩
  · exact qs.h_Q_F_disjoint q hqF h_trace_image
  · rcases h_trace with ⟨y, hyH, hyq⟩
    have hinj : Function.Injective (algebraMap (ZMod p) (GaloisField p e)) :=
      RingHom.injective (algebraMap (ZMod p) (GaloisField p e))
    have hxy : x = y := hinj (by rw [hxq, hyq])
    exact qs.h_Q_D_disjoint x hxQD (by simpa [hxy] using hyH)

/-- Mixed vanishing polynomial for the toy paper query set.

    Extension-field query points cost up to `e` base-field degrees through their
    minimal polynomials. Embedded base-field query points cost only one degree
    each through the ordinary linear factors. -/
def toyMixedQueryVanishingProduct
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) : Polynomial (ZMod p) :=
  galoisClosureMinpolyProduct qs.Q_F * vanishingPoly qs.Q_D

lemma toyMixedQueryVanishingProduct_monic
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) :
    (toyMixedQueryVanishingProduct qs).Monic := by
  exact (galoisClosureMinpolyProduct_monic qs.Q_F).mul vanishingPoly.monic

lemma toyMixedQueryVanishingProduct_degree_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) :
    (toyMixedQueryVanishingProduct qs).degree ≤ e * qs.Q_F.card + qs.Q_D.card := by
  unfold toyMixedQueryVanishingProduct
  calc
    (galoisClosureMinpolyProduct qs.Q_F * vanishingPoly qs.Q_D).degree
        ≤ (galoisClosureMinpolyProduct qs.Q_F).degree + (vanishingPoly qs.Q_D).degree := by
          exact Polynomial.degree_mul_le _ _
    _ ≤ (e * qs.Q_F.card : WithBot ℕ) + (qs.Q_D.card : WithBot ℕ) := by
          exact add_le_add (galoisClosureMinpolyProduct_degree_le qs.Q_F)
            (by rw [vanishingPoly.degree_eq_card])

lemma toyMixedQueryVanishingProduct_eval₂_eq_zero
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (q : galoisClosure (toyWitnessQuerySet qs)) :
    (toyMixedQueryVanishingProduct qs).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) q = 0 := by
  rcases q with ⟨q, hq⟩
  simp only [galoisClosure, galoisOrbit, toyWitnessQuerySet, Finset.mem_biUnion,
    Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨x, hx, i, _hi, rfl⟩
  rw [toyMixedQueryVanishingProduct, Polynomial.eval₂_mul]
  rcases hx with hxF | ⟨a, haQD, rfl⟩
  · apply mul_eq_zero_of_left
    rw [galoisClosureMinpolyProduct, Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero hxF (minpoly_eval₂_frobenius_pow_eq_zero x i)
  · apply mul_eq_zero_of_right
    change (vanishingPoly qs.Q_D).eval₂
        (algebraMap (ZMod p) (GaloisField p e))
        ((algebraMap (ZMod p) (GaloisField p e)) a ^ p ^ i) = 0
    rw [algebraMap_zmod_pow_pow_eq_self (p := p) (e := e) a i]
    rw [vanishingPoly, Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero haQD (by simp)

lemma toyWitnessQuerySet_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    EvaluationRangeDegreeReduction (toyWitnessQuerySet qs) hdeg := by
  have h_query_budget : e * qs.Q_F.card + qs.Q_D.card ≤ hdeg := by
    calc
      e * qs.Q_F.card + qs.Q_D.card ≤ e * n_F + n_D := by
        exact Nat.add_le_add (Nat.mul_le_mul_left e qs.h_Q_F_card) qs.h_Q_D_card
      _ ≤ hdeg := h_bound
  have h_degree :
      (toyMixedQueryVanishingProduct qs).degree ≤ (hdeg : WithBot ℕ) := by
    exact (toyMixedQueryVanishingProduct_degree_le qs).trans (by exact_mod_cast h_query_budget)
  exact evaluationRangeDegreeReduction_of_base_vanishing (toyWitnessQuerySet qs) hdeg
    (toyMixedQueryVanishingProduct_monic qs)
    h_degree
    (toyMixedQueryVanishingProduct_eval₂_eq_zero qs)

/-- The transcript of a ZK-STARK protocol interaction.

    For Protocol 1 (Toy IOP using FRI), the transcript includes:
    - Challenge values (λ, out-of-domain point z_F, in-domain points x_i from Q_D)
    - Witness evaluations ŵ_i(z) for all query points z ∈ Q_F ∪ Q_D
    - FRI proof transcript (commitments, query responses)

    The baseline `ProtocolTranscript` below is the historical `Q_F`-only model.
    `ToyFullWitnessTranscript` is the paper-shaped witness-query model including
    embedded `Q_D`. -/
def ProtocolTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M : ℕ) (Q_F : Finset (GaloisField p e)) : Type :=
  -- Same as JointEvaluationSpace p e Q_F M
  JointEvaluationSpace p e Q_F M

/-- Paper-shaped toy witness transcript, including both `Q_F` and embedded `Q_D`
    witness evaluations. This still excludes quotient/FRI data, which are not part
    of the toy witness-query component. -/
def ToyFullWitnessTranscript
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (M : ℕ) (qs : QuerySet' p e H hdeg n_F n_D) : Type :=
  JointEvaluationSpace p e (toyWitnessQuerySet qs) M

instance ToyFullWitnessTranscript.measurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D M : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))] :
    MeasurableSpace (ToyFullWitnessTranscript M qs) := by
  delta ToyFullWitnessTranscript
  infer_instance

instance ToyFullWitnessTranscript.discreteMeasurableSpace
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg n_F n_D M : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
```

```bash
sed -n '240,330p' ZkStarks/Theorems/ToyZK.lean
```

```output

    This equals `jointRandomizedWitnessEvaluationMeasure` on the Galois closure of Q_F. -/
def honestTranscriptMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (ProtocolTranscript p e M qs.Q_F) :=
  jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg

/-- The simulator transcript measure for Protocol 1 (Toy IOP using FRI).

    This is the finite simulator measure on witness-evaluation transcripts.
    The simulator uses zero witnesses; by witness independence, this has the
    same finite law as honest execution for any witness.

    By Lemma 1 (Extension field evaluation), this equals the honest transcript measure
    (witness-independence). -/
def simulatorTranscriptMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (ProtocolTranscript p e M qs.Q_F) :=
  -- The simulator uses the zero witness; by witness independence
  -- (Lemma 1 (Extension field evaluation)),
  -- this produces the same distribution as any other witness
  jointRandomizedWitnessEvaluationMeasure H (fun _ => 0) qs.Q_F hdeg

/-- The normalized honest transcript probability measure for Protocol 1 (Toy IOP using FRI). -/
def honestTranscriptProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (ProtocolTranscript p e M qs.Q_F) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg

/-- The normalized simulator transcript probability measure for Protocol 1 (Toy IOP using FRI). -/
def simulatorTranscriptProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)] :
    Measure (ProtocolTranscript p e M qs.Q_F) :=
  jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ => 0) qs.Q_F hdeg

/-! ## Paper Witness-Query Transcript Including Q_D

The paper's toy theorem also queries witness evaluations at the in-domain set
`Q_D`. Those base-field points are embedded into the extension field and added to
the witness-query set here. The remaining algebraic input is the mixed
degree-reduction fact for `Q_F ∪ Q_D`, which is sharper than the earlier
`e * |Q| ≤ h` sufficient condition because base-field points do not contribute
`e` conjugates.
-/

/-- Honest finite measure on the toy witness-query transcript including `Q_D`. -/
def fullHonestTranscriptMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
```

```bash
sed -n '414,620p' ZkStarks/Theorems/ToyZK.lean
```

```output
structure ToyProtocolZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) where
  /-- Witness evaluations are uniform (from Lemma 1 (Extension field evaluation)).
      Uses Lemma 1 (Extension field evaluation) to prove uniformity. -/
  h_simulator_uniform :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ (i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsUniform H (w i) qs.Q_F hdeg

  /-- Simulator correctness: the simulator produces the same transcript distribution
      as honest execution.

      This states that `simulatorTranscriptMeasure qs = honestTranscriptMeasure qs w`.
      The equality follows from witness independence (Lemma 1 (Extension field evaluation)) on the joint measure:
      all witnesses produce the same randomized evaluation distribution. -/
  h_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    simulatorTranscriptMeasure qs = honestTranscriptMeasure qs w

  /-- Probability-level simulator correctness: the normalized simulator transcript
      distribution equals the normalized honest transcript distribution. -/
  h_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    simulatorTranscriptProbabilityMeasure qs = honestTranscriptProbabilityMeasure qs w

  /-- Evaluations are independent of which witness was used.
      Uses Lemma 1 (Extension field evaluation) to prove independence. -/
  h_simulator_independent :
    ∀ (_w : Fin M → Polynomial (ZMod p)),
    ∀ (_i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsIndependent H qs.Q_F hdeg

/-- Strengthened toy theorem surface for the paper's witness-query transcript.

    Unlike `ToyProtocolZK`, this includes the embedded `Q_D` query points. The
    mixed-query degree-reduction obligation is discharged by
    `toyWitnessQuerySet_degreeReduction`: extension-field queries cost `e`
    degrees and embedded base-field queries cost one degree. -/
structure ToyFullWitnessProtocolZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D) where
  /-- Mixed-query degree reduction for the full witness-query set. -/
  h_degree_reduction : EvaluationRangeDegreeReduction (toyWitnessQuerySet qs) hdeg
  /-- The full witness-query set avoids the trace domain. -/
  h_disjoint :
    ∀ q ∈ toyWitnessQuerySet qs,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))
  /-- Finite-measure simulator correctness on `Q_F ∪ Q_D`. -/
  h_full_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [MeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)],
    fullSimulatorTranscriptMeasure (M := M) qs = fullHonestTranscriptMeasure (M := M) qs w
  /-- Probability-measure simulator correctness on `Q_F ∪ Q_D`. -/
  h_full_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [DiscreteMeasurableSpace (EvaluationSpace (toyWitnessQuerySet qs))]
    [MeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange (toyWitnessQuerySet qs) hdeg)],
    fullSimulatorTranscriptProbabilityMeasure (M := M) qs =
      fullHonestTranscriptProbabilityMeasure (M := M) qs w

/-- Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge).

    This theorem constructs a ToyProtocolZK structure. All fields are now proved:
    - h_simulator_uniform: witness evaluations are uniform
      (Lemma 1 (Extension field evaluation))
    - h_simulator_correct: simulator equals honest measure (witness independence)
    - h_simulator_probability_correct: normalized simulator equals honest distribution
    - h_simulator_independent: evaluations are witness-independent
      (Lemma 1 (Extension field evaluation)) -/
theorem toy_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (_w : Fin M → Polynomial (ZMod p))  -- Non-randomized witnesses
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    ToyProtocolZK H hdeg M n_F n_D qs h_bound h_H_nonempty h_h_pos := by
  constructor
  · -- h_simulator_uniform: Witness evaluations are uniform by Lemma 1 (Extension field evaluation)
    intro w i _ _ _ _
    exact evaluationsUniform_of_card_mul_le H (w i) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_correct: The simulator measure equals the honest measure
    -- This follows from witness independence (Lemma 1 (Extension field evaluation)): all witnesses produce
    -- the same randomized evaluation distribution.
    intro w _ _ _ _
    -- Use the joint measure witness independence lemma from the helper layer:
    -- the product measure over all witnesses is independent of the witness choice.
    symm
    exact jointRandomizedWitnessEvaluationMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_probability_correct: normalized simulator equals honest distribution
    intro w _ _ _ _
    symm
    exact jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint
  · -- h_simulator_independent: Evaluations are witness-independent by Lemma 1 (Extension field evaluation)
    intro w i _ _ _ _
    have h_card : (ZkStarks.galoisClosure qs.Q_F).card ≤ hdeg := galoisClosure_card_le_h qs h_bound
    exact ⟨h_card, qs.h_Q_F_disjoint,
           fun w1 w2 => witness_independence_of_card_mul_le H w1 w2 (qs.Q_F) hdeg
             (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint⟩

/-- Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge)
    witness-query upgrade: simulator correctness for the Protocol 1 (Toy IOP using FRI) transcript
    containing both `Q_F` and embedded `Q_D` witness evaluations. -/
theorem toy_full_witness_protocol_zk
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_reduce : EvaluationRangeDegreeReduction (toyWitnessQuerySet qs) hdeg)
    (h_disjoint :
      ∀ q ∈ toyWitnessQuerySet qs,
        q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    ToyFullWitnessProtocolZK H hdeg M n_F n_D qs := by
  refine
    { h_degree_reduction := h_reduce
      h_disjoint := h_disjoint
      h_full_simulator_correct := ?_
      h_full_simulator_probability_correct := ?_ }
  · intro w _ _ _ _ _ _
    symm
    exact jointRandomizedWitnessEvaluationMeasure_witness_independent_of_degreeReduction
      H w (fun _ => 0) (toyWitnessQuerySet qs) hdeg h_reduce h_disjoint
  · intro w _ _ _ _ _ _
    symm
    exact jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
      H w (fun _ => 0) (toyWitnessQuerySet qs) hdeg h_reduce h_disjoint

/-- Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge)
    strengthened to the paper's full witness-query set
    `Q_F ∪ algebraMap(Q_D)`.

    The only extra algebra over the baseline theorem is mixed degree reduction:
    the polynomial used for reduction is a product of minimal polynomials for
    `Q_F` and ordinary linear factors for the embedded base-field `Q_D`. -/
theorem toy_full_witness_protocol_zk_of_bound
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    ToyFullWitnessProtocolZK H hdeg M n_F n_D qs :=
  toy_full_witness_protocol_zk (M := M) qs
    (toyWitnessQuerySet_degreeReduction qs h_bound)
    (toyWitnessQuerySet_disjoint qs)

/-- Public paper-numbered alias for Theorem 4 (The IOP from Protocol 1
(Toy IOP using FRI) is perfect honest-verifier zero-knowledge), on the modeled
Protocol 1 witness-query transcript. -/
theorem theorem4_protocol1_toy_iop_hvzk
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) :
    ToyFullWitnessProtocolZK H hdeg M n_F n_D qs :=
  toy_full_witness_protocol_zk_of_bound (M := M) qs h_bound

```

## 4. Lemma 2 (Decoupling Lemma) and Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
This module contains two layers. The earlier structures record algebraic certificates for mask and batch behavior. The paper-facing measure layer defines mask-polynomial source laws, batch transcript pushforwards, source translation criteria, and deterministic transcript pushforwards. This is the formal decoupling mechanism used when a later transcript component is a deterministic function of an already-equal pretranscript law.

```bash
rg -n '^(structure|def|theorem|lemma) ' ZkStarks/Lemmas/Decoupling.lean
```

```output
68:structure MaskPolynomial where
77:structure MaskEvaluationsUniform
111:theorem mask_uniform
128:structure BatchingRandomness (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] where
139:lemma batchingRandomness_pow_nonzero
161:def batchPolynomial
173:lemma batchPolynomial_eval
192:structure BatchPolynomialUniform
220:theorem batch_polynomial_uniform
253:structure FRIIsolatedTranscript
286:theorem decoupling_lemma
343:structure FRIComponentsIndependent
367:theorem decoupling_fri_components
393:structure FRITranscriptIsolated
416:theorem fri_transcript_independent
466:structure MaskBatchTranscript
485:def maskPolynomialSourceMeasure
492:def maskPolynomialSourceProbabilityMeasure
500:lemma maskPolynomialSourceMeasure_map_equiv
510:lemma maskPolynomialSourceProbabilityMeasure_map_equiv
526:def maskBatchTranscriptMap
537:def maskBatchTranscriptMeasure
550:def maskBatchTranscriptProbabilityMeasure
570:theorem maskBatchTranscriptMeasure_eq_of_source_equiv
619:theorem maskBatchTranscriptProbabilityMeasure_eq_of_source_equiv
717:def extensionMaskPolynomialSourceMeasure
723:def extensionMaskPolynomialSourceProbabilityMeasure
729:def extensionMaskSourceTranslate
743:lemma extensionMaskPolynomialSourceMeasure_map_translate
753:lemma extensionMaskPolynomialSourceProbabilityMeasure_map_translate
768:def paperMaskBatchTranscriptMap
777:def paperMaskBatchTranscriptMeasure
787:def paperMaskBatchTranscriptProbabilityMeasure
807:structure Protocol2DeepQuotientData
826:def protocol2DeepQuotientBatchPart
842:lemma protocol2DeepQuotient_eval_eq_of_witness_eval_eq
881:lemma protocol2DeepQuotientBatchPart_eval_eq_of_qd_agreement
921:lemma paperMaskBatchTranscriptMap_translate
946:theorem paperMaskBatchTranscriptMeasure_eq_of_bounded_vanishing_difference
1000:theorem paperMaskBatchTranscriptProbabilityMeasure_eq_of_bounded_vanishing_difference
1060:structure Protocol2BatchDifferenceCertificate
1084:theorem paperMaskBatchTranscriptMeasure_eq_of_protocol2_deep_quotient_agreement
1122:theorem paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement
1171:def deterministicTranscriptMeasure
1178:theorem deterministicTranscriptMeasure_eq_of_eq
1187:def deterministicHonestTranscriptMeasure
1194:def deterministicSimulatorTranscriptMeasure
1203:theorem deterministic_simulator_correct_of_pretranscript_eq
1226:theorem deterministicTranscriptMeasure_eq_of_maskBatch_source_equiv
1251:theorem deterministicTranscriptMeasure_eq_of_maskBatchProbability_source_equiv
1283:theorem deterministicTranscriptMeasure_eq_of_paperMaskBatch_bounded_vanishing_difference
1303:theorem deterministicTranscriptMeasure_eq_of_paperMaskBatchProbability_bounded_vanishing_difference
1324:theorem deterministicTranscriptMeasure_eq_of_protocol2_deep_quotient_agreement
1360:theorem deterministicTranscriptMeasure_eq_of_protocol2_deep_quotient_probability_agreement
```

```bash
sed -n '1,80p' ZkStarks/Lemmas/Decoupling.lean
```

```output
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Uniform
import ZkStarks.Lemmas.Evaluation

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Lemma 2 (Decoupling Lemma)

This module formalizes Lemma 2 (Decoupling Lemma) from the paper:

**Lemma 2 (Decoupling Lemma), current modeled form:**
Fix Q_F and Q_D as in Lemma 1 (Extension field evaluation), and fix λ ∈ F
in Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]).
Given the values ŵ_i(z)|_{z ∈ Q_F ∪ Q_D}, i = 1,..., M,
the joint distribution of R(z)|_{z ∈ Q_D} and the batch polynomial h(X)
is independent of ŵ_1(X), ..., ŵ_M(X).

## Key Insight

The mask polynomial R(X) in Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
acts as a perfect isolator
in the information-theoretic sense. It statistically separates the transcript
following the commitment of R(X) from everything that has happened before.

The Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) batch polynomial
has the shape:
    h(X) = R(X) + B_λ(X)
where `B_λ(X)` is the deterministic λ-batched DEEP quotient expression built
from the already claimed witness evaluations.

Given the evaluation values ŵ_i(z), the values h(z) are determined at the
query points. The certificate-style declarations below record the algebraic
inputs used by the paper's argument. The measure-level API now includes the
mask-polynomial source law, the mask+batch transcript pushforward, and a
source-equivalence criterion; deterministic FRI/batching transcript maps are
then handled by the pushforward theorem at the end of this file.

The intended paper argument is:
1. The ŵ_i(X) are determined by their values and the witness polynomials
2. R(X) is uniform and independent
3. The batching randomness λ creates a random linear combination where
the R(X) term "stirs" the distribution to be uniform
4. The explicit source translation equivalence is the bounded polynomial
translation proved below: if two batch parts differ by a bounded polynomial
vanishing on the opened mask coordinates, translating `R` by that difference
preserves the pre-FRI transcript law.
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

section DecouplingStatement

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds

/-- The mask polynomial R(X) ∈ F_p[X]^{< |H| + hdeg}.
    This is sampled uniformly and acts as an information-theoretic isolator. -/
structure MaskPolynomial where
  /-- The polynomial R(X) -/
  R : Polynomial (ZMod p)
  /-- Degree bound: R ∈ F_p[X]^{< |H| + hdeg} -/
  h_degree_lt : R.degree < H.card + hdeg

/-- Certificate for the cardinality/dimension hypotheses behind mask-evaluation
uniformity. This is not itself a measure equality; it records the side
conditions used by the paper argument. -/
structure MaskEvaluationsUniform
    {p : ℕ} [Fact p.Prime]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
```

```bash
sed -n '466,640p' ZkStarks/Lemmas/Decoupling.lean
```

```output
structure MaskBatchTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_D : Finset (ZMod p)) where
  /-- The mask values `R(z)` for `z ∈ Q_D`, embedded in the extension field. -/
  mask_evals : Q_D → GaloisField p e
  /-- The batched polynomial `h(X)`. -/
  batch_poly : Polynomial (GaloisField p e)

noncomputable instance maskBatchTranscriptMeasurableSpace
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (MaskBatchTranscript p e Q_D) :=
  ⊤

noncomputable instance maskBatchTranscriptDiscreteMeasurableSpace
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (MaskBatchTranscript p e Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Counting source law for the Lemma 2 (Decoupling Lemma) mask polynomial. -/
def maskPolynomialSourceMeasure
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)] :
    Measure (MaskPolynomialSource p H hdeg) :=
  uniformPolynomialMeasure p (H.card + hdeg)

/-- Normalized source law for the Lemma 2 (Decoupling Lemma) mask polynomial. -/
def maskPolynomialSourceProbabilityMeasure
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (h_mask_degree_pos : H.card + hdeg > 0) :
    Measure (MaskPolynomialSource p H hdeg) :=
  uniformPolynomialProbabilityMeasure p (H.card + hdeg) h_mask_degree_pos

/-- Counting mask source measure is invariant under any source equivalence. -/
lemma maskPolynomialSourceMeasure_map_equiv
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (T : MaskPolynomialSource p H hdeg ≃ MaskPolynomialSource p H hdeg) :
    Measure.map T (maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg)) =
      maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg) := by
  rw [maskPolynomialSourceMeasure]
  exact map_count_eq_of_equiv T

/-- Normalized mask source measure is invariant under any source equivalence. -/
lemma maskPolynomialSourceProbabilityMeasure_map_equiv
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (h_mask_degree_pos : H.card + hdeg > 0)
    (T : MaskPolynomialSource p H hdeg ≃ MaskPolynomialSource p H hdeg) :
    Measure.map T
        (maskPolynomialSourceProbabilityMeasure
          (p := p) (H := H) (hdeg := hdeg) h_mask_degree_pos) =
      maskPolynomialSourceProbabilityMeasure
        (p := p) (H := H) (hdeg := hdeg) h_mask_degree_pos := by
  rw [maskPolynomialSourceProbabilityMeasure, uniformPolynomialProbabilityMeasure,
    Measure.map_smul]
  rw [map_count_eq_of_equiv T]

/-- Deterministic map from a sampled mask polynomial to the Lemma 2 (Decoupling Lemma) pre-FRI
mask+batch transcript. -/
def maskBatchTranscriptMap
    (Q_D : Finset (ZMod p))
    (lambda : GaloisField p e)
    (w_hat : Fin M → Polynomial (ZMod p)) :
    MaskPolynomialSource p H hdeg → MaskBatchTranscript p e Q_D :=
  fun R =>
    { mask_evals := fun z =>
        algebraMap (ZMod p) (GaloisField p e) (R.val.eval z.1)
      batch_poly := batchPolynomial p e M lambda w_hat R.val }

/-- Counting pre-FRI mask+batch transcript law from Lemma 2 (Decoupling Lemma). -/
def maskBatchTranscriptMeasure
    (Q_D : Finset (ZMod p))
    (lambda : GaloisField p e)
    (w_hat : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)] :
    Measure (MaskBatchTranscript p e Q_D) :=
  Measure.map
    (maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      (M := M) Q_D lambda w_hat)
    (maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg))

/-- Normalized pre-FRI mask+batch transcript law from Lemma 2 (Decoupling Lemma). -/
def maskBatchTranscriptProbabilityMeasure
    (Q_D : Finset (ZMod p))
    (lambda : GaloisField p e)
    (w_hat : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (h_mask_degree_pos : H.card + hdeg > 0) :
    Measure (MaskBatchTranscript p e Q_D) :=
  Measure.map
    (maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      (M := M) Q_D lambda w_hat)
    (maskPolynomialSourceProbabilityMeasure
      (p := p) (H := H) (hdeg := hdeg) h_mask_degree_pos)

/-- Measure-level Lemma 2 (Decoupling Lemma) criterion, counting version.

If changing the randomized witness polynomials can be absorbed by a bijection of
the mask-polynomial source, then the pre-FRI mask+batch transcript law is
unchanged. This isolates the paper-specific algebraic work: construct `T` and
prove `hT` from the batch polynomial identity. -/
theorem maskBatchTranscriptMeasure_eq_of_source_equiv
    (Q_D : Finset (ZMod p))
    (lambda : GaloisField p e)
    (w_hat w_hat' : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (T : MaskPolynomialSource p H hdeg ≃ MaskPolynomialSource p H hdeg)
    (hT : ∀ R,
      maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat R =
        maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat' (T R)) :
    maskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        (M := M) Q_D lambda w_hat =
      maskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        (M := M) Q_D lambda w_hat' := by
  let f :=
    maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      (M := M) Q_D lambda w_hat
  let g :=
    maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      (M := M) Q_D lambda w_hat'
  have hf : f = fun R => g (T R) := by
    funext R
    exact hT R
  calc
    maskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        (M := M) Q_D lambda w_hat
        = Measure.map (fun R => g (T R))
            (maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg)) := by
            rw [maskBatchTranscriptMeasure]
            change Measure.map f
                (maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg)) =
              Measure.map (fun R => g (T R))
                (maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg))
            rw [hf]
    _ = Measure.map (g ∘ T)
          (maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg)) := by
          rfl
    _ = Measure.map g
          (Measure.map T
            (maskPolynomialSourceMeasure (p := p) (H := H) (hdeg := hdeg))) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    _ = maskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat' := by
          rw [maskPolynomialSourceMeasure_map_equiv (p := p) (H := H) (hdeg := hdeg) T]
          rfl

/-- Measure-level Lemma 2 (Decoupling Lemma) criterion, normalized probability version. -/
theorem maskBatchTranscriptProbabilityMeasure_eq_of_source_equiv
    (Q_D : Finset (ZMod p))
    (lambda : GaloisField p e)
    (w_hat w_hat' : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (h_mask_degree_pos : H.card + hdeg > 0)
    (T : MaskPolynomialSource p H hdeg ≃ MaskPolynomialSource p H hdeg)
    (hT : ∀ R,
      maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat R =
        maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat' (T R)) :
    maskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        (M := M) Q_D lambda w_hat h_mask_degree_pos =
      maskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        (M := M) Q_D lambda w_hat' h_mask_degree_pos := by
  let f :=
    maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      (M := M) Q_D lambda w_hat
  let g :=
    maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
```

```bash
sed -n '768,1025p' ZkStarks/Lemmas/Decoupling.lean
```

```output
def paperMaskBatchTranscriptMap
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    ExtensionMaskPolynomialSource p e (H.card + hdeg) → MaskBatchTranscript p e Q_D :=
  fun R =>
    { mask_evals := fun z => R.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1)
      batch_poly := R.val + batchPart }

/-- Counting pre-FRI law for the paper-correct Lemma 2 (Decoupling Lemma) model. -/
def paperMaskBatchTranscriptMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    Measure (MaskBatchTranscript p e Q_D) :=
  Measure.map
    (paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart)
    (extensionMaskPolynomialSourceMeasure (p := p) (e := e) (H.card + hdeg))

/-- Normalized pre-FRI law for the paper-correct Lemma 2 (Decoupling Lemma) model. -/
def paperMaskBatchTranscriptProbabilityMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    Measure (MaskBatchTranscript p e Q_D) :=
  Measure.map
    (paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart)
    (extensionMaskPolynomialSourceProbabilityMeasure
      (p := p) (e := e) (H.card + hdeg))

/-! ### Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) DEEP quotient formula -/

/-- Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) DEEP quotient
data for the witness family `w_hat`.

For each witness polynomial and each claimed `Q_F` point, the quotient
polynomial is characterized by the paper equation
`(X - z_j) * q_{i,j}(X) = ŵ_i(X) - v_i(z_j)`.
The `points` and `values` parameters are shared between honest/simulator
instances when applying Lemma 2 (Decoupling Lemma). -/
structure Protocol2DeepQuotientData
    {m M : ℕ}
    (points : Fin m → GaloisField p e)
    (values : Fin M → Fin m → GaloisField p e)
    (w_hat : Fin M → Polynomial (ZMod p)) where
  /-- DEEP quotient polynomials `(ŵ_i(X)-v_i(z_j))/(X-z_j)`. -/
  quotients : Fin M → Fin m → Polynomial (GaloisField p e)
  /-- Defining quotient equation from Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]). -/
  h_quotient : ∀ i j,
    (Polynomial.X - Polynomial.C (points j)) * quotients i j =
      (w_hat i).map (algebraMap (ZMod p) (GaloisField p e)) -
        Polynomial.C (values i j)

/-- Deterministic witness-dependent batch part in Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]),
excluding the mask polynomial `R`.

This is the second term in the paper equation
`h(X) = R(X) + Σ_i λ^{|Q_F|(i-1)} Σ_j λ^j q_{i,j}(X)`.
Lean uses zero-based indices, so the inner exponent is `j + 1`. -/
def protocol2DeepQuotientBatchPart
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat) :
    Polynomial (GaloisField p e) :=
  ∑ i : Fin M,
    (lambda ^ (m * i.1)) •
      (∑ j : Fin m, (lambda ^ (j.1 + 1)) • data.quotients i j)

/-- Evaluation of one Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
DEEP quotient is determined by the witness value at the evaluation point and
the claimed value at the corresponding `Q_F` point. -/
lemma protocol2DeepQuotient_eval_eq_of_witness_eval_eq
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (i : Fin M) (j : Fin m) (x : GaloisField p e)
    (h_x_ne : x ≠ points j)
    (h_witness_eval :
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x) :
    (data.quotients i j).eval x = (data'.quotients i j).eval x := by
  have _he_used := he
  have h1 := congrArg (fun P : Polynomial (GaloisField p e) => P.eval x)
    (data.h_quotient i j)
  have h2 := congrArg (fun P : Polynomial (GaloisField p e) => P.eval x)
    (data'.h_quotient i j)
  have hden : x - points j ≠ 0 := sub_ne_zero.mpr h_x_ne
  apply mul_left_cancel₀ hden
  calc
    (x - points j) * (data.quotients i j).eval x
        = (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x -
            values i j := by
            simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_map, mul_comm, mul_left_comm,
              mul_assoc] using h1
    _ = (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x -
            values i j := by rw [h_witness_eval]
    _ = (x - points j) * (data'.quotients i j).eval x := by
            simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_map, mul_comm, mul_left_comm,
              mul_assoc] using h2.symm

/-- The Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) batch part has
the same value on `Q_D` for two witness families that agree on `Q_D`, provided
the DEEP query points are disjoint from `Q_D`. -/
lemma protocol2DeepQuotientBatchPart_eval_eq_of_qd_agreement
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1))
    (x : Q_D) :
    (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data).eval
        (algebraMap (ZMod p) (GaloisField p e) x.1) =
      (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data').eval
        (algebraMap (ZMod p) (GaloisField p e) x.1) := by
  have _he_used := he
  simp [protocol2DeepQuotientBatchPart, Polynomial.eval_finset_sum, Polynomial.eval_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact protocol2DeepQuotient_eval_eq_of_witness_eval_eq
    (p := p) (e := e) data data' i j
    (algebraMap (ZMod p) (GaloisField p e) x.1)
    (h_qd_disjoint x j) (h_qd_witness_eval i x)

/-- Pointwise source-translation identity behind Lemma 2 (Decoupling Lemma).

If `delta = batchPart - batchPart'` is a bounded mask-source polynomial and
`delta` vanishes on `Q_D`, then translating the mask by `delta` preserves the
opened mask values and changes `R + batchPart'` into `R + batchPart`. -/
lemma paperMaskBatchTranscriptMap_translate
    (Q_D : Finset (ZMod p))
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0)
    (R : ExtensionMaskPolynomialSource p e (H.card + hdeg)) :
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart R =
      paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart' (extensionMaskSourceTranslate (p := p) (e := e) delta R) := by
  apply congrArg₂ (MaskBatchTranscript.mk (p := p) (e := e) (Q_D := Q_D))
  · funext z
    simp [extensionMaskSourceTranslate, h_delta_eval z]
  · simp [extensionMaskSourceTranslate, h_delta_poly,
      sub_eq_add_neg, add_comm, add_left_comm]

/-- Measure-level Lemma 2 (Decoupling Lemma), counting version.

This is the explicit source-translation theorem requested by the paper proof:
when two deterministic Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
batch parts differ by a bounded polynomial that vanishes on the
opened `Q_D` mask positions, the joint law of `R|_{Q_D}` and `R + batchPart`
is identical. -/
theorem paperMaskBatchTranscriptMeasure_eq_of_bounded_vanishing_difference
    (Q_D : Finset (ZMod p))
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0) :
    paperMaskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart =
      paperMaskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart' := by
  let f :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart
  let g :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart'
  let T := extensionMaskSourceTranslate (p := p) (e := e) delta
  have hf : f = fun R => g (T R) := by
    funext R
    exact paperMaskBatchTranscriptMap_translate
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart batchPart' delta h_delta_poly h_delta_eval R
  calc
    paperMaskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart
        = Measure.map (fun R => g (T R))
            (extensionMaskPolynomialSourceMeasure
              (p := p) (e := e) (H.card + hdeg)) := by
            rw [paperMaskBatchTranscriptMeasure]
            change Measure.map f
                (extensionMaskPolynomialSourceMeasure
                  (p := p) (e := e) (H.card + hdeg)) =
              Measure.map (fun R => g (T R))
                (extensionMaskPolynomialSourceMeasure
                  (p := p) (e := e) (H.card + hdeg))
            rw [hf]
    _ = Measure.map (g ∘ T)
          (extensionMaskPolynomialSourceMeasure
            (p := p) (e := e) (H.card + hdeg)) := by
          rfl
    _ = Measure.map g
          (Measure.map T
            (extensionMaskPolynomialSourceMeasure
              (p := p) (e := e) (H.card + hdeg))) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    _ = paperMaskBatchTranscriptMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          Q_D batchPart' := by
          rw [extensionMaskPolynomialSourceMeasure_map_translate
            (p := p) (e := e) delta]
          rfl

/-- Measure-level Lemma 2 (Decoupling Lemma), normalized probability version. -/
theorem paperMaskBatchTranscriptProbabilityMeasure_eq_of_bounded_vanishing_difference
    (Q_D : Finset (ZMod p))
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0) :
    paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart =
      paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart' := by
  let f :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart
  let g :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart'
  let T := extensionMaskSourceTranslate (p := p) (e := e) delta
  have hf : f = fun R => g (T R) := by
    funext R
    exact paperMaskBatchTranscriptMap_translate
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart batchPart' delta h_delta_poly h_delta_eval R
  calc
    paperMaskBatchTranscriptProbabilityMeasure
        (p := p) (e := e) (H := H) (hdeg := hdeg)
```

```bash
sed -n '1171,1338p' ZkStarks/Lemmas/Decoupling.lean
```

```output
def deterministicTranscriptMeasure
    (transcriptMap : PreTranscript → Transcript)
    (μ : Measure PreTranscript) :
    Measure Transcript :=
  Measure.map transcriptMap μ

/-- Deterministic transcript maps preserve equality of input distributions. -/
theorem deterministicTranscriptMeasure_eq_of_eq
    (transcriptMap : PreTranscript → Transcript)
    {μ₁ μ₂ : Measure PreTranscript}
    (hμ : μ₁ = μ₂) :
    deterministicTranscriptMeasure transcriptMap μ₁ =
      deterministicTranscriptMeasure transcriptMap μ₂ := by
  rw [hμ]

/-- Honest transcript measure for a deterministic layer above a modeled pre-transcript. -/
def deterministicHonestTranscriptMeasure
    (transcriptMap : PreTranscript → Transcript)
    (μ_honest : Measure PreTranscript) :
    Measure Transcript :=
  deterministicTranscriptMeasure transcriptMap μ_honest

/-- Simulator transcript measure for a deterministic layer above a modeled pre-transcript. -/
def deterministicSimulatorTranscriptMeasure
    (transcriptMap : PreTranscript → Transcript)
    (μ_simulator : Measure PreTranscript) :
    Measure Transcript :=
  deterministicTranscriptMeasure transcriptMap μ_simulator

/-- Generic ZK pushforward step: if the modeled pre-FRI honest and simulator
distributions are equal, then every deterministic FRI/batching transcript map has equal
honest and simulator output distributions. -/
theorem deterministic_simulator_correct_of_pretranscript_eq
    (transcriptMap : PreTranscript → Transcript)
    {μ_honest μ_simulator : Measure PreTranscript}
    (hμ : μ_honest = μ_simulator) :
    deterministicHonestTranscriptMeasure transcriptMap μ_honest =
      deterministicSimulatorTranscriptMeasure transcriptMap μ_simulator := by
  exact deterministicTranscriptMeasure_eq_of_eq transcriptMap hμ

end DeterministicTranscriptPushforward

section MaskBatchDeterministicPushforward

variable {H : Finset (ZMod p)}
variable {hdeg : ℕ}
variable {M : ℕ}
variable {Q_D : Finset (ZMod p)}
variable {Transcript : Type*} [MeasurableSpace Transcript]

/-- Lemma 2 (Decoupling Lemma) connected to deterministic FRI/batching pushforward, counting version.

Once the paper-specific mask-source translation proves equality of pre-FRI
mask+batch laws, every deterministic transcript map out of that pre-FRI object
has equal honest and simulator/output laws. -/
theorem deterministicTranscriptMeasure_eq_of_maskBatch_source_equiv
    (lambda : GaloisField p e)
    (w_hat w_hat' : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (transcriptMap : MaskBatchTranscript p e Q_D → Transcript)
    (T : MaskPolynomialSource p H hdeg ≃ MaskPolynomialSource p H hdeg)
    (hT : ∀ R,
      maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat R =
        maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat' (T R)) :
    deterministicHonestTranscriptMeasure transcriptMap
        (maskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat) =
      deterministicSimulatorTranscriptMeasure transcriptMap
        (maskBatchTranscriptMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat') := by
  exact deterministic_simulator_correct_of_pretranscript_eq transcriptMap
    (maskBatchTranscriptMeasure_eq_of_source_equiv
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M)
      Q_D lambda w_hat w_hat' T hT)

/-- Lemma 2 (Decoupling Lemma) connected to deterministic FRI/batching pushforward, normalized
probability version. -/
theorem deterministicTranscriptMeasure_eq_of_maskBatchProbability_source_equiv
    (lambda : GaloisField p e)
    (w_hat w_hat' : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (MaskPolynomialSource p H hdeg)]
    [DiscreteMeasurableSpace (MaskPolynomialSource p H hdeg)]
    (h_mask_degree_pos : H.card + hdeg > 0)
    (transcriptMap : MaskBatchTranscript p e Q_D → Transcript)
    (T : MaskPolynomialSource p H hdeg ≃ MaskPolynomialSource p H hdeg)
    (hT : ∀ R,
      maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat R =
        maskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat' (T R)) :
    deterministicHonestTranscriptMeasure transcriptMap
        (maskBatchTranscriptProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat h_mask_degree_pos) =
      deterministicSimulatorTranscriptMeasure transcriptMap
        (maskBatchTranscriptProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          (M := M) Q_D lambda w_hat' h_mask_degree_pos) := by
  exact deterministic_simulator_correct_of_pretranscript_eq transcriptMap
    (maskBatchTranscriptProbabilityMeasure_eq_of_source_equiv
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M)
      Q_D lambda w_hat w_hat' h_mask_degree_pos T hT)

/-- Paper-correct Lemma 2 (Decoupling Lemma) connected to deterministic
FRI/batching pushforward, counting version.

The source translation is now concrete: the difference between two
witness-dependent batch parts is represented by a bounded extension-field mask
polynomial `delta` that vanishes on the opened `Q_D` mask coordinates. -/
theorem deterministicTranscriptMeasure_eq_of_paperMaskBatch_bounded_vanishing_difference
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0)
    (transcriptMap : MaskBatchTranscript p e Q_D → Transcript) :
    deterministicHonestTranscriptMeasure transcriptMap
        (paperMaskBatchTranscriptMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg) Q_D batchPart) =
      deterministicSimulatorTranscriptMeasure transcriptMap
        (paperMaskBatchTranscriptMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg) Q_D batchPart') := by
  exact deterministic_simulator_correct_of_pretranscript_eq transcriptMap
    (paperMaskBatchTranscriptMeasure_eq_of_bounded_vanishing_difference
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart batchPart' delta h_delta_poly h_delta_eval)

/-- Paper-correct Lemma 2 (Decoupling Lemma) connected to deterministic
FRI/batching pushforward, normalized probability version. -/
theorem deterministicTranscriptMeasure_eq_of_paperMaskBatchProbability_bounded_vanishing_difference
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0)
    (transcriptMap : MaskBatchTranscript p e Q_D → Transcript) :
    deterministicHonestTranscriptMeasure transcriptMap
        (paperMaskBatchTranscriptProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg) Q_D batchPart) =
      deterministicSimulatorTranscriptMeasure transcriptMap
        (paperMaskBatchTranscriptProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg) Q_D batchPart') := by
  exact deterministic_simulator_correct_of_pretranscript_eq transcriptMap
    (paperMaskBatchTranscriptProbabilityMeasure_eq_of_bounded_vanishing_difference
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart batchPart' delta h_delta_poly h_delta_eval)

/-- Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) concrete
Lemma 2 (Decoupling Lemma) followed by deterministic transcript pushforward,
counting version. -/
theorem deterministicTranscriptMeasure_eq_of_protocol2_deep_quotient_agreement
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (cert : Protocol2BatchDifferenceCertificate
      (p := p) (e := e) (H := H) (hdeg := hdeg) lambda data data')
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
```

## 5. Protocol 3 (IOP for AIR using DEEP-ALI): AIR Data and Lemma 3 (Quotient components)
Protocol 3 is split into semantic and theorem layers. `AIR.lean` contains the quotient-space interfaces and Lemma 3 (Quotient components). `AIRSemantics.lean` models constraints, query transcripts, FFT/coset reconstruction, and the paper-shaped finite-field/query setup. `Prob/AIRPaper.lean` turns the paper setup into concrete Layer 2 measures. `Theorems/AIRZK.lean` packages the final theorem surface.

```bash
sed -n '70,235p' ZkStarks/Lemmas/AIR.lean
```

```output
structure TraceDomain where
  /-- The underlying finite set -/
  carrier : Finset (ZMod p)
  /-- H is a multiplicative subgroup: closed under multiplication,
      contains 1, and closed under inverses. -/
  h_subgroup : (∀ x ∈ carrier, ∀ y ∈ carrier, x * y ∈ carrier) ∧
    (1 ∈ carrier) ∧
    (∀ x ∈ carrier, ∃ y ∈ carrier, x * y = 1)
  /-- Generator g of the subgroup: every element of H is a power of g -/
  g : ZMod p
  /-- H is cyclic with generator g: the map i ↦ g^i is surjective onto H -/
  h_cyclic : ∀ x ∈ carrier, ∃ i : ℕ, i < carrier.card ∧ x = g ^ i
  /-- H is smooth: size is a power of 2 (required for FFT) -/
  h_smooth : ∃ k : ℕ, carrier.card = 2 ^ k

/-- AIR constraint polynomial structure -/
structure AIRConstraint where
  /-- The constraint polynomial P_i ∈ F_p[X, X_1, ..., X_M, Y_1, ..., Y_M] -/
  P : Polynomial (ZMod p)
  /-- Selector polynomial s_i(X) for enforcement domain H_i -/
  selector : Polynomial (ZMod p)
  /-- Degree in selector variable ≤ 1 (affine constraints only) -/
  h_selector_degree : selector.degree ≤ 1
  /-- Maximum total degree of constraints -/
  degree_bound : ℕ

/-- The quotient polynomial q(X) and its decomposition -/
structure QuotientDecomposition where
  /-- The quotient polynomial q(X) ∈ F[X]^{< (d-1)·|H|} -/
  q : Polynomial (GaloisField p e)
  /-- Decomposition components q_i(X) ∈ F[X]^{<|H|} -/
  components : Fin d → Polynomial (GaloisField p e)
  /-- FFT decomposition formula: q(X) = Σᵢ X^{(i-1)·|H|} · q_i(X^d)
      This expresses the quotient as a sum of components with d-th power shifts. -/
  h_decomposition :
    q = ∑ i : Fin d, (Polynomial.X ^ (i.1 * H.card)) * (components i).comp (Polynomial.X ^ d)

omit he in
lemma QuotientDecomposition.eval_eq_sum_components
    (qd : QuotientDecomposition (H := H) (d := d) (p := p) (e := e))
    (z : GaloisField p e) :
    qd.q.eval z =
      ∑ i : Fin d,
        z ^ (i.1 * H.card) * (qd.components i).eval (z ^ d) := by
  rw [qd.h_decomposition, Polynomial.eval_finset_sum]
  simp [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]

-- ADAPTER INTERFACE: Quotient Evaluation Measure
--
-- The paper does not make the AIR quotient law primitive. It proves that the full
-- witness-plus-quotient Layer 2 transcript is a deterministic function of randomized
-- witness values on an enlarged splitting-field environment `Qbar`.
--
-- See `ZkStarks.Prob.AIRPaper` for the paper-shaped measure construction:
-- `airPaperLayerTwoJointMeasure` pushes the `Qbar` witness-value law through the
-- deterministic reconstruction map from `AIRSemantics.lean`, and
-- `airPaperLayerTwoQuotientMeasure` is its quotient projection.
--
-- The interface below remains useful as a theorem-wrapper adapter: once the
-- paper-shaped Layer 2 measure is specialized back to the wrapper transcript type,
-- it can provide these fields. It should not be read as the primitive proof object
-- used by Lemma 3 (Quotient components).
--
-- What an adapter would need to expose:
--
-- 1. TYPE: Quotient evaluation space
--    `QuotientEvaluationSpace (d : ℕ) (Q_D : Finset (GaloisField p e)) : Type`
--    Represents: evaluations (q_i(z)) for i ∈ [d], z ∈ Q_D
--    Definition: `Fin d → Q_D → GaloisField p e` (function from component index and point to value)
--
-- 2. TYPE: Joint witness+quotient evaluation space
--    `JointWitnessQuotientSpace (M d : ℕ) (Q_F Q_D : Finset (GaloisField p e)) : Type`
--    Represents: combined evaluations (ŵ_i(z)) for z ∈ Q_F and (q_j(z)) for z ∈ Q_D
--    Definition: `(Fin M → Q_F → F) × (Fin d → Q_D → F)` or custom structure
--
-- 3. MEASURE: Quotient evaluation measure (DERIVED)
--    `quotientEvaluationMeasure {d : ℕ} (Q_D : Finset (GaloisField p e)) : Measure (QuotientEvaluationSpace d Q_D)`
--    Represents: distribution of quotient polynomial evaluations at points in Q_D
--    Construction: quotient projection of the paper-shaped Layer 2 pushforward measure.
--
-- 4. MEASURE: Joint witness+quotient measure (DERIVED)
--    `jointWitnessQuotientMeasure (w : Fin M → Polynomial (ZMod p)) : Measure (JointWitnessQuotientSpace M d Q_F Q_D)`
--    Represents: combined distribution of witness and quotient evaluations
--    Construction: deterministic pushforward from randomized witness values on `Qbar`,
--    not an arbitrary product and not a direct primitive constraint law.
--
-- 5. THEOREM: Quotient evaluations are witness-independent (DERIVED)
--    `quotientEvaluationsIndependent (w w' : Fin M → Polynomial (ZMod p)) :
--      quotientEvaluationMeasure Q_D = quotientEvaluationMeasure Q_D`
--    Note: equality follows because the `Qbar` witness-value law is witness-independent
--    and reconstruction/projection are deterministic.

-- TYPED INTERFACE: Quotient Evaluation Layer (Legacy Compatibility Adapter)
--
-- These Lean types define the older `GaloisField p e` theorem-wrapper adapter.
-- The paper-faithful quotient law is not primitive here: it is the generic
-- `Ksplit` pushforward in `ZkStarks.Prob.AIRPaper`. This adapter is retained so
-- existing theorem wrappers can consume the paper-shaped law after specialization.

/-- Legacy quotient evaluation space: evaluations (q_i(z)) for i ∈ [d], z ∈ Q_D.
    Q_D is in the base field ZMod p (as per QuerySet'), but evaluations are in extension field.
    The primary paper-shaped type is `AIRQuotientEvaluationSpaceOver` in
    `ZkStarks.Prob.AIRPaper`. -/
def QuotientEvaluationSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d : ℕ) (Q_D : Finset (ZMod p)) : Type :=
  Fin d → Q_D → GaloisField p e

/-- Legacy joint witness+quotient evaluation space.
    Q_F is in extension field, Q_D is in base field (as per QuerySet').
    The primary paper-shaped type is `AIRJointWitnessQuotientSpaceOver` in
    `ZkStarks.Prob.AIRPaper`.
    NOTE: Not declared as a product measure - the joint structure is intentionally
    left open for proper implementation via pushforward of underlying randomizers. -/
structure JointWitnessQuotientSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ) (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) where
  /-- Witness evaluations on Q_F (extension field).
      This uses `JointEvaluationSpace` to match the existing witness-only transcript model.
      Note: EvaluationSpace is defined on `galoisClosure Q_F`, not `Q_F` directly. -/
  witness_evals : JointEvaluationSpace p e Q_F M
  /-- Quotient evaluations on Q_D (base field, embedded into extension for evaluation).
      Each quotient component is evaluated at points in Q_D. -/
  quotient_evals : Fin d → Q_D → GaloisField p e

-- Establish MeasurableSpace for the structure via discrete measurable space
-- Since this is a finite type (structure of finite function types), all sets are measurable

noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (JointWitnessQuotientSpace p e M d Q_F Q_D) :=
  ⊤  -- The top (discrete) measurable space where all sets are measurable

noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (JointWitnessQuotientSpace p e M d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- LEGACY ADAPTER INTERFACE: Quotient Evaluation Measure (Non-Tautological Version)
    This is NOT the primitive paper implementation. It is a typed theorem-wrapper
    interface that a measure layer can satisfy after deriving the Layer 2 transcript
    law by the paper-shaped pushforward construction in `ZkStarks.Prob.AIRPaper`.

    The fields specify exactly what properties a quotient evaluation measure must have
    to honestly model the AIR quotient polynomial evaluations.

    CRITICAL FIX (from previous tautological version):
    - Old: μ_quotient didn't depend on w, so μ_quotient = μ_quotient was tautological
    - New: μ_quotient depends on witness family w, independence compares μ_quotient w vs μ_quotient w'
    -/
structure AIRQuotientMeasureInterface
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) where
  /-- The witness-parameterized quotient evaluation measure.
      Paper-shaped construction: quotient projection of the deterministic pushforward
      from randomized witness values on `Qbar`.

      Type signature: `(w : Fin M → Polynomial (ZMod p)) -> Measure (...)`
      OLD (tautological): didn't depend on w
      NEW (repaired): explicitly takes w as parameter -/
```

```bash
sed -n '238,370p' ZkStarks/Lemmas/AIR.lean
```

```output
    (w : Fin M → Polynomial (ZMod p)) →
    Measure (QuotientEvaluationSpace p e d_air qs.Q_D)
  /-- Witness-independence of quotient evaluations (NON-TAUTOLOGICAL).
      States that any two witness families produce the same quotient measure.
      This is the key zero-knowledge property.

      OLD (tautological): μ_quotient = μ_quotient (no w binders did any work)
      NEW (repaired): μ_quotient w = μ_quotient w' (compares different witness inputs) -/
  h_quotient_witness_independent :
    ∀ [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)],
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
    μ_quotient w = μ_quotient w'
  /-- The witness-parameterized joint witness+quotient measure.
      This combines witness and quotient evaluations honestly.
      NOTE: Not declared as a product measure. For the paper's FFT decomposition,
      implementation should use the deterministic `Qbar` reconstruction pushforward
      from `ZkStarks.Prob.AIRPaper`.

      Type signature: `(w : Fin M → Polynomial (ZMod p)) -> Measure (...)`
      OLD (tautological): didn't depend on w
      NEW (repaired): explicitly takes w as parameter -/
  μ_joint :
    ∀ [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)],
    (w : Fin M → Polynomial (ZMod p)) →
    Measure (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)
  /-- Witness-independence of the joint measure (NON-TAUTOLOGICAL).
      States that the full transcript distribution doesn't reveal witnesses.

      OLD (tautological): μ_joint = μ_joint (no w binders did any work)
      NEW (repaired): μ_joint w = μ_joint w' (compares different witness inputs) -/
  h_joint_witness_independent :
    ∀ [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)],
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
    μ_joint w = μ_joint w'

-- PROJECTION: Witness-only component of enriched transcript.
--
-- This projection map extracts the witness-evaluation component from the enriched
-- Layer 1+2 transcript space. It is used to state marginal compatibility:
-- the witness-component of `μ_joint w` should equal the existing witness-only measure.

-- Note: `witness_evals` has type `JointEvaluationSpace p e Q_F M`
-- which equals `Fin M → EvaluationSpace (galoisClosure Q_F)`.
-- This exactly matches the existing witness-only transcript model.

/-- Projection from enriched witness+quotient space to witness-only evaluation space.

    This extracts `witness_evals` from `JointWitnessQuotientSpace`.
    It discards `quotient_evals`.

    **Type:** `JointWitnessQuotientSpace ... → JointEvaluationSpace p e Q_F M` -/
def projectToWitnessOnly {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)}
    (t : JointWitnessQuotientSpace p e M d Q_F Q_D) : JointEvaluationSpace p e Q_F M :=
  t.witness_evals

/-- Witness-only marginal type alias for compatibility.

    This is an alias for the witness-only measure type that matches the projection output.
    The projection `projectToWitnessOnly` produces `JointEvaluationSpace p e Q_F M`
    (which is `Fin M → EvaluationSpace (galoisClosure Q_F)`). -/
def WitnessOnlyTranscriptType (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M : ℕ) (Q_F : Finset (GaloisField p e)) : Type :=
  JointEvaluationSpace p e Q_F M

/-- The witness-only marginal of `μ_joint w` should equal the existing witness-only transcript
    measure (`jointRandomizedWitnessEvaluationMeasure`). This field captures that compatibility.

    **Statement:** The marginal of `μ_joint w` projected onto witness component equals
    the witness-only transcript measure.

    **Status:** Typed obligation. Future `Prob/` implementation must satisfy this. -/
structure AIRMarginalCompatibility
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) where
  /-- The witness-component marginal of `μ_joint w` equals the witness-only transcript measure.
      This ensures compatibility between the enriched model and the existing witness-only model.

      **Formal statement:**
      `Measure.map projectToWitnessOnly (q_interface.μ_joint w) = jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg`

      **What this means:** If we project the enriched joint measure onto just the witness
      evaluations, we recover exactly the existing witness-only measure. -/
  h_marginal_compatible :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    Measure.map projectToWitnessOnly (q_interface.μ_joint w) =
      jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg

-- TYPED DEPENDENCY: Witness+Quotient ZK Surface (Layer 2 Connection)
--
-- This structure makes the quotient-layer blocker explicit: it takes an
-- `AIRQuotientMeasureInterface` as a parameter and shows what would be
-- proved if quotient measures were implemented.
--
-- **Current status:** The structure depends on the interface but does not
-- provide an implementation. The interface parameter represents the exact
-- obligation a future `Prob/` layer must satisfy.
--
-- **Architecture:**
-- - Layer 1 (proved): Witness evaluations via Lemma 1 (Extension field evaluation)
-- - Layer 2 (interface defined, implementation missing): Quotient evaluations
-- - Layer 3 (out of scope): FRI/batching

structure AIRWitnessQuotientZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    -- Layer 2 interface: quotient measure implementation obligation
    (q_interface : @AIRQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    -- Measurable space instances required for the interface
    [MeasurableSpace (QuotientEvaluationSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointWitnessQuotientSpace p e M d_air qs.Q_F qs.Q_D)] where
  /-- Layer 1 (proved): Witness evaluations are uniform.
      This is established by Lemma 1 (Extension field evaluation).
      It does not depend on the quotient interface. -/
```

```bash
sed -n '60,330p' ZkStarks/Lemmas/AIRSemantics.lean
```

```output
structure AIRConstraintSystem
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra (ZMod p) K]
    (M C : ℕ) where
  /-- Selector polynomials `s_i(X)` from Protocol 3 (IOP for AIR using DEEP-ALI). -/
  selector : Fin C → Polynomial (ZMod p)
  /-- Semantic evaluator for each constraint polynomial `P_i`. -/
  constraint : Fin C → AIRConstraintEvaluator K M
  /-- Reduced degree parameter `d` from Protocol 3 (IOP for AIR using DEEP-ALI). -/
  reducedDegree : ℕ

/-- Protocol 3 (IOP for AIR using DEEP-ALI) verifier challenge data used before the FRI layer. -/
structure AIRChallenges (K : Type*) where
  /-- The batching challenge `λ ∈ F`. -/
  lambda : K

section AmbientField

variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]

/-- Embed a base-field point into the ambient field. -/
def embedBasePoint (x : ZMod p) : K :=
  algebraMap (ZMod p) K x

/-- Evaluate a base-field witness polynomial at an ambient-field point. -/
def witnessEvalAt
    {M : ℕ}
    (w : Fin M → Polynomial (ZMod p))
    (x : K) :
    WitnessValueVector K M :=
  fun i => (w i).eval₂ (algebraMap (ZMod p) K) x

/-- Evaluate the shifted witness family at `g * x`. -/
def shiftedWitnessEvalAt
    {M : ℕ}
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (x : K) :
    WitnessValueVector K M :=
  witnessEvalAt (K := K) w ((embedBasePoint (K := K) g) * x)

/-- Evaluate the selector polynomial `s_i(X)` at an ambient-field point. -/
def selectorEval
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (i : Fin C)
    (x : K) :
    K :=
  (air.selector i).eval₂ (algebraMap (ZMod p) K) x

/-- The paper's overall AIR constraint expression at a point `x`.

This is the left-hand side of Equation `e:air:overall:constraint`:
`Σ λ^(i-1) P_i(s_i(X), ŵ(X), ŵ(gX))`.

Since Lean indexes `Fin C` from `0`, we use `λ^(i.1)` to model the paper's exponent. -/
def overallConstraintAt
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (w : Fin M → Polynomial (ZMod p))
    (x : K) :
    K :=
  ∑ i : Fin C,
    challenges.lambda ^ i.1 *
      (air.constraint i).eval
        x
        (selectorEval (K := K) air i x)
        (witnessEvalAt (K := K) w x)
        (shiftedWitnessEvalAt (K := K) g w x)

/-- The overall AIR constraint expression evaluated from already-known witness values.

This separates the deterministic constraint evaluator from polynomial evaluation. It is the
form used when reconstructing transcript fields from an oracle of witness values on `Qbar`. -/
def overallConstraintFromWitnessValues
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (challenges : AIRChallenges K)
    (x : K)
    (witnessValues shiftedWitnessValues : WitnessValueVector K M) :
    K :=
  ∑ i : Fin C,
    challenges.lambda ^ i.1 *
      (air.constraint i).eval
        x
        (selectorEval (K := K) air i x)
        witnessValues
        shiftedWitnessValues

omit [DecidableEq K] in
/-- `overallConstraintAt` is the specialization of `overallConstraintFromWitnessValues`
to the actual witness polynomial evaluations. -/
lemma overallConstraintAt_eq_fromWitnessValues
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (w : Fin M → Polynomial (ZMod p))
    (x : K) :
    overallConstraintAt (K := K) air g challenges w x =
      overallConstraintFromWitnessValues (K := K) air challenges x
        (witnessEvalAt (K := K) w x)
        (shiftedWitnessEvalAt (K := K) g w x) := by
  rfl

/-- The trace domain embedded into the ambient field. -/
def embeddedTraceDomain (H : Finset (ZMod p)) : Finset K :=
  H.image (embedBasePoint (K := K))

/-- The paper proof's envelope polynomial

`p(X) = ∏_{w ∈ Q₁} (X^d - w^d) · ∏_{x ∈ Q₂} (X^d - x) · ∏_{x ∈ Q₃} (X - x)`.

This is the polynomial whose roots define the enlarged environment `\bar Q` in the proof of
Lemma 3 (Quotient components). The current repo does not yet construct the protocol-specific sets `Q₁`, `Q₂`, `Q₃`,
but this definition captures the exact polynomial schema the paper uses. -/
def airEnvelopePolynomial
    (d_air : ℕ)
    (Q1 : Finset K)
    (Q2 Q3 : Finset (ZMod p)) :
    Polynomial K :=
  (∏ w ∈ Q1, (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) *
    (∏ x ∈ Q2, (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := K) x))) *
    (∏ x ∈ Q3, (Polynomial.X - Polynomial.C (embedBasePoint (K := K) x)))

/-- A quotient witness for Protocol 3 (IOP for AIR using DEEP-ALI).

This packages the semantic data that the current repo still lacks:
- an overall quotient polynomial `q(X)`
- the component polynomials `q_j(X)`
- the AIR identity `overallConstraint = Z_H * q`
- the decomposition `q(X) = Σ X^(j-1) q_j(X^d)`

It deliberately stops short of proving that such data exists for valid witnesses. -/
structure AIRQuotientWitness
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K) where
  /-- The overall quotient polynomial `q(X)`. -/
  quotient : Polynomial K
  /-- The decomposition components `q_j(X)`. -/
  components : Fin air.reducedDegree → Polynomial K
  /-- Pointwise form of Equation `e:air:overall:constraint`. -/
  h_overall_constraint :
    ∀ x : K,
      overallConstraintAt (K := K) air g challenges w x =
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval x * quotient.eval x
  /-- Equation `e:quotient:decomposition` from Protocol 3 (IOP for AIR using DEEP-ALI). -/
  h_decomposition :
    quotient =
      ∑ j : Fin air.reducedDegree,
        Polynomial.X ^ j.1 * (components j).comp (Polynomial.X ^ air.reducedDegree)

lemma AIRQuotientWitness.quotient_eval_eq_sum_components
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (z : K) :
    qw.quotient.eval z =
      ∑ j : Fin air.reducedDegree,
        z ^ j.1 * (qw.components j).eval (z ^ air.reducedDegree) := by
  rw [qw.h_decomposition, Polynomial.eval_finset_sum]
  simp [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]

/-- Protocol 3 (IOP for AIR using DEEP-ALI) verifier identity at a DEEP query point.

This is the explicit identity the verifier checks at each DEEP query `z_j` in
Protocol 3 (IOP for AIR using DEEP-ALI):

`Σ λ^(i-1) P_i(s_i(z), ŵ(z), ŵ(gz)) = Z_H(z) * Σ z^(j-1) q_j(z^d)`.

It is an immediate semantic consequence of the overall quotient identity and the quotient
decomposition witness. -/
lemma AIRQuotientWitness.deep_query_verifier_identity
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (z : K) :
    overallConstraintAt (K := K) air g challenges w z =
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval z *
        (∑ j : Fin air.reducedDegree,
          z ^ j.1 * (qw.components j).eval (z ^ air.reducedDegree)) := by
  rw [qw.h_overall_constraint z, qw.quotient_eval_eq_sum_components air H g w challenges z]

/-- Transcript values returned for each DEEP query `z ∈ Q_F`. -/
structure AIRDeepQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  shifted_witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

omit [DecidableEq K] in
@[ext] theorem AIRDeepQueryValues.ext
    {M d : ℕ}
    {a b : AIRDeepQueryValues K M d}
    (h_witness : a.witness_values = b.witness_values)
    (h_shifted : a.shifted_witness_values = b.shifted_witness_values)
    (h_quotient : a.quotient_values = b.quotient_values) :
    a = b := by
  cases a
  cases b
  simp at h_witness h_shifted h_quotient ⊢
  exact ⟨h_witness, h_shifted, h_quotient⟩

/-- Transcript values returned for each in-domain / FRI query `x ∈ Q_D`. -/
structure AIRFRIQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

omit [DecidableEq K] in
@[ext] theorem AIRFRIQueryValues.ext
    {M d : ℕ}
    {a b : AIRFRIQueryValues K M d}
    (h_witness : a.witness_values = b.witness_values)
    (h_quotient : a.quotient_values = b.quotient_values) :
    a = b := by
  cases a
  cases b
  simp at h_witness h_quotient ⊢
  exact ⟨h_witness, h_quotient⟩

/-- The full Layer 2 transcript queried before the FRI proof layer. -/
structure AIRLayerTwoQueryTranscript
    (K : Type*) [Field K] (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  deep_values : Q_F → AIRDeepQueryValues K M d
  fri_values : Q_D → AIRFRIQueryValues K M d

omit [Fact (Nat.Prime p)] [DecidableEq K] [Algebra (ZMod p) K] in
@[ext] theorem AIRLayerTwoQueryTranscript.ext
    {M d : ℕ}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    {a b : AIRLayerTwoQueryTranscript K M d Q_F Q_D}
    (h_deep : a.deep_values = b.deep_values)
    (h_fri : a.fri_values = b.fri_values) :
    a = b := by
  cases a
  cases b
  simp at h_deep h_fri ⊢
  exact ⟨h_deep, h_fri⟩

/-- The deterministic Layer 2 transcript map from witnesses and quotient data. -/
def layerTwoQueryTranscriptMap
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) :
    AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D :=
  { deep_values := fun z =>
      { witness_values := witnessEvalAt (K := K) w z.1
        shifted_witness_values := shiftedWitnessEvalAt (K := K) g w z.1
        quotient_values := fun j => (qw.components j).eval (z.1 ^ air.reducedDegree) }
```

```bash
sed -n '720,1198p' ZkStarks/Lemmas/AIRSemantics.lean
```

```output
def primitiveRootSupport (d : ℕ) (ζ : K) : Finset K :=
  Finset.univ.image (fun i : Fin d => ζ ^ (i : ℕ))

/-- Every indexed power of `ζ` lies in the primitive-root support. -/
lemma primitiveRootSupport_pow_mem
    (d : ℕ)
    (ζ : K)
    (i : Fin d) :
    ζ ^ (i : ℕ) ∈ primitiveRootSupport (K := K) d ζ := by
  unfold primitiveRootSupport
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- If `ζ` is primitive, the support consists of `d`-th roots of unity. -/
lemma primitiveRootSupport_roots_of_unity
    {d : ℕ}
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) :
    ∀ u ∈ primitiveRootSupport (K := K) d ζ, u ^ d = 1 := by
  intro u hu
  unfold primitiveRootSupport at hu
  rcases Finset.mem_image.mp hu with ⟨i, _hi, rfl⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- A primitive-root support has exactly `d` distinct elements. -/
lemma primitiveRootSupport_card
    {d : ℕ}
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) :
    (primitiveRootSupport (K := K) d ζ).card = d := by
  unfold primitiveRootSupport
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij)

/-- The multiplicative coset `z · U` used by the paper's quotient-component FFT step. -/
def primitiveRootCoset (d : ℕ) (ζ z : K) : Finset K :=
  (primitiveRootSupport (K := K) d ζ).image (fun u => z * u)

/-- Values of the quotient polynomial on the concrete coset generated by `ζ`. -/
abbrev PrimitiveRootCosetValues (d : ℕ) (ζ : K) : Type _ :=
  primitiveRootSupport (K := K) d ζ → K

/-- Concrete inverse-DFT recovery formula for quotient decomposition components.

For a quotient decomposition
`q(X) = Σ_j X^j q_j(X^d)` and a primitive `d`-th root `ζ`, the values
`q(z * ζ^i)` are a Fourier transform of the tuple `z^j * q_j(z^d)`.
This formula applies the inverse transform and divides by `z^j`.

The formula is meaningful when `(d : K) ≠ 0` and `z ≠ 0`; those hypotheses are
required by the correctness theorem, not by the definition itself. -/
def primitiveRootRecoverComponents
    (d : ℕ)
    (ζ : K)
    (z : K)
    (values : PrimitiveRootCosetValues (K := K) d ζ)
    (j : Fin d) :
    K :=
  (((d : K) * z ^ j.1)⁻¹) *
    ∑ i : Fin d,
      (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) *
        values ⟨ζ ^ (i : ℕ), primitiveRootSupport_pow_mem (K := K) d ζ i⟩

/-- The exact Fourier orthogonality obligation needed for the inverse-DFT formula.

This is separated from `primitiveRootRecoverComponents` so the AIR semantics layer can
make the recovery algorithm concrete while keeping the remaining algebraic proof target
small and explicit. -/
structure PrimitiveRootFourierOrthogonality
    (d : ℕ)
    (ζ : K) : Prop where
  h_orthogonal :
    ∀ j k : Fin d,
      (∑ i : Fin d,
        (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) * ((ζ ^ (i : ℕ)) ^ k.1)) =
          if j = k then (d : K) else 0

omit [DecidableEq K] in
/-- The diagonal Fourier orthogonality identity. -/
lemma primitiveRootFourier_diagonal
    {d : ℕ}
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ d)
    (hd : d ≠ 0)
    (j : Fin d) :
    (∑ i : Fin d,
      (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) * ((ζ ^ (i : ℕ)) ^ j.1)) =
        (d : K) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hd
  simp [pow_ne_zero _ hζ0]

/-- The remaining nontrivial part of Fourier orthogonality: off-diagonal sums vanish. -/
structure PrimitiveRootFourierOffDiagonalVanishing
    (d : ℕ)
    (ζ : K) : Prop where
  h_offDiagonal :
    ∀ j k : Fin d,
      j ≠ k →
        (∑ i : Fin d,
          (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) * ((ζ ^ (i : ℕ)) ^ k.1)) = 0

omit [DecidableEq K] in
/-- Off-diagonal Fourier sums vanish for a primitive root.

The proof rewrites each summand as the geometric progression
`((ζ^k) * (ζ^j)⁻¹)^i`. For `j ≠ k`, the ratio is a nontrivial `d`-th root of
unity, so the finite geometric sum is zero. -/
lemma primitiveRootFourier_offDiagonal
    {d : ℕ}
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ d)
    (hd : d ≠ 0) :
    PrimitiveRootFourierOffDiagonalVanishing (K := K) d ζ where
  h_offDiagonal := by
    intro j k hjk
    let a : K := (ζ ^ k.1) * (ζ ^ j.1)⁻¹
    have hterm : ∀ i : Fin d,
        (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) * ((ζ ^ (i : ℕ)) ^ k.1) = a ^ (i : ℕ) := by
      intro i
      dsimp [a]
      rw [← pow_mul, ← pow_mul, mul_pow, inv_pow, ← pow_mul, ← pow_mul]
      ring_nf
    simp_rw [hterm]
    have ha_pow : a ^ d = 1 := by
      dsimp [a]
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k.1 d,
        Nat.mul_comm j.1 d, pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    have ha_ne_one : a ≠ 1 := by
      have hζ0 : ζ ≠ 0 := hζ.ne_zero hd
      intro ha
      dsimp [a] at ha
      have hzj : ζ ^ j.1 ≠ 0 := pow_ne_zero _ hζ0
      have hpow : ζ ^ k.1 = ζ ^ j.1 := by
        calc
          ζ ^ k.1 = (ζ ^ k.1 * (ζ ^ j.1)⁻¹) * (ζ ^ j.1) := by
            exact (inv_mul_cancel_right₀ hzj (ζ ^ k.1)).symm
          _ = 1 * ζ ^ j.1 := by rw [ha]
          _ = ζ ^ j.1 := one_mul _
      have hfin : k = j := Fin.ext (hζ.pow_inj k.isLt j.isLt hpow)
      exact hjk hfin.symm
    rw [← Finset.sum_range]
    rw [geom_sum_eq ha_ne_one, ha_pow, sub_self, zero_div]

omit [DecidableEq K] in
/-- Full Fourier orthogonality follows from the proved diagonal identity plus the
off-diagonal vanishing statement. -/
lemma primitiveRootFourierOrthogonality_of_offDiagonal
    {d : ℕ}
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ d)
    (hd : d ≠ 0)
    (hoff : PrimitiveRootFourierOffDiagonalVanishing (K := K) d ζ) :
    PrimitiveRootFourierOrthogonality (K := K) d ζ where
  h_orthogonal := by
    intro j k
    by_cases h : j = k
    · subst k
      simp [primitiveRootFourier_diagonal (K := K) hζ hd j]
    · simp [h, hoff.h_offDiagonal j k h]

omit [DecidableEq K] in
/-- Full Fourier orthogonality for powers of a primitive root. -/
lemma primitiveRootFourier_orthogonality
    {d : ℕ}
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ d)
    (hd : d ≠ 0) :
    PrimitiveRootFourierOrthogonality (K := K) d ζ :=
  primitiveRootFourierOrthogonality_of_offDiagonal
    (K := K) hζ hd (primitiveRootFourier_offDiagonal (K := K) hζ hd)

/-- Component recovery from coset quotient values, assuming the standard Fourier
orthogonality relation for the primitive-root support.

This proves the recovery formula itself from:
- the quotient decomposition evaluated on each coset point,
- `u^d = 1` for the primitive-root support,
- nonzero `z` and nonzero `(d : K)`,
- the explicit Fourier orthogonality identity.

The standalone theorem `primitiveRootFourier_orthogonality` proves the final input from
`IsPrimitiveRoot`. -/
lemma primitiveRootRecoverComponents_correct_of_orthogonality
    {d : ℕ}
    {ζ z : K}
    (horth : PrimitiveRootFourierOrthogonality (K := K) d ζ)
    (hz : z ≠ 0)
    (hdK : (d : K) ≠ 0)
    (components : Fin d → K)
    (values : PrimitiveRootCosetValues (K := K) d ζ)
    (hvalues :
      ∀ i : Fin d,
        values ⟨ζ ^ (i : ℕ), primitiveRootSupport_pow_mem (K := K) d ζ i⟩ =
          ∑ k : Fin d, (z * ζ ^ (i : ℕ)) ^ k.1 * components k) :
    primitiveRootRecoverComponents (K := K) d ζ z values =
      components := by
  funext j
  unfold primitiveRootRecoverComponents
  simp only [hvalues]
  calc
    (((d : K) * z ^ j.1)⁻¹) *
        (∑ i : Fin d,
          (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) *
            (∑ k : Fin d, (z * ζ ^ (i : ℕ)) ^ k.1 * components k)) =
        (((d : K) * z ^ j.1)⁻¹) *
          (∑ k : Fin d,
            (z ^ k.1 * components k) *
              ∑ i : Fin d,
                (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) * ((ζ ^ (i : ℕ)) ^ k.1)) := by
      simp_rw [mul_pow]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k _hk
      refine Finset.sum_congr rfl ?_
      intro i _hi
      ring_nf
    _ =
        (((d : K) * z ^ j.1)⁻¹) *
          (∑ k : Fin d,
            (z ^ k.1 * components k) *
              if j = k then (d : K) else 0) := by
      simp_rw [horth.h_orthogonal]
    _ =
        (((d : K) * z ^ j.1)⁻¹) *
          ((z ^ j.1 * components j) * (d : K)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _hk hkj
        have hjk : j ≠ k := fun h => hkj h.symm
        simp [hjk]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    _ = components j := by
      have hzpow : z ^ j.1 ≠ 0 := pow_ne_zero _ hz
      have hden : (d : K) * z ^ j.1 ≠ 0 := mul_ne_zero hdK hzpow
      calc
        (((d : K) * z ^ j.1)⁻¹) * ((z ^ j.1 * components j) * (d : K)) =
            (((d : K) * z ^ j.1)⁻¹) * (((d : K) * z ^ j.1) * components j) := by
          ring
        _ = components j := by
          exact inv_mul_cancel_left₀ hden (components j)

/-- Concrete FFT recovery for an AIR quotient witness.

This specializes `primitiveRootRecoverComponents_correct_of_orthogonality` to the quotient
decomposition carried by `AIRQuotientWitness`. The proof uses the primitive-root support to
rewrite `(z * ζ^i)^d` as `z^d`, then applies the inverse-DFT correctness theorem above. -/
lemma AIRQuotientWitness.primitiveRootRecoverComponents_correct
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    {ζ z : K}
    (hζ : IsPrimitiveRoot ζ air.reducedDegree)
    (horth : PrimitiveRootFourierOrthogonality (K := K) air.reducedDegree ζ)
    (hz : z ≠ 0)
    (hdK : (air.reducedDegree : K) ≠ 0) :
    primitiveRootRecoverComponents (K := K) air.reducedDegree ζ z
        (fun u => qw.quotient.eval (z * u.1)) =
      fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
  refine primitiveRootRecoverComponents_correct_of_orthogonality
    (K := K)
    (d := air.reducedDegree)
    (ζ := ζ)
    (z := z)
    horth
    hz
    hdK
    (fun j => (qw.components j).eval (z ^ air.reducedDegree))
    (fun u => qw.quotient.eval (z * u.1))
    ?_
  intro i
  have hroot : (ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 :=
    primitiveRootSupport_roots_of_unity (K := K) hζ
      (ζ ^ (i : ℕ))
      (primitiveRootSupport_pow_mem (K := K) air.reducedDegree ζ i)
  have hpow : (z * ζ ^ (i : ℕ)) ^ air.reducedDegree = z ^ air.reducedDegree := by
    rw [mul_pow, hroot, mul_one]
  change qw.quotient.eval (z * ζ ^ (i : ℕ)) =
    ∑ k : Fin air.reducedDegree,
      (z * ζ ^ (i : ℕ)) ^ k.1 * (qw.components k).eval (z ^ air.reducedDegree)
  rw [qw.quotient_eval_eq_sum_components air H g w challenges (z * ζ ^ (i : ℕ))]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  rw [hpow]

/-- Concrete primitive-root FFT data sufficient for quotient-component recovery on a query set.

Compared with the legacy abstract `FFTCosetRecoveryInterface` below, this structure fixes
the support to `U = {ζ^i}` and the recovery algorithm to `primitiveRootRecoverComponents`.
The Fourier orthogonality needed by the inverse DFT is now proved above, so the remaining
obligations are the field/protocol side conditions: nonzero `(d : K)` and nonzero query
bases. -/
structure PrimitiveRootFFTCosetRecoveryInterface
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (Q_F : Finset K) where
  /-- Primitive `d`-th root used to generate the FFT support. -/
  ζ : K
  /-- `ζ` is primitive for the AIR reduced-degree parameter. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree
  /-- The reduced degree is invertible enough for the inverse-DFT normalization. -/
  h_degree_nonzero : (air.reducedDegree : K) ≠ 0
  /-- Query bases must be nonzero; component recovery at `z = 0` is not determined
      by coset quotient values. -/
  h_query_nonzero : ∀ z ∈ Q_F, z ≠ 0

/-- The concrete primitive-root support attached to a recovery interface. -/
def PrimitiveRootFFTCosetRecoveryInterface.support
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {Q_F : Finset K}
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F) :
    Finset K :=
  primitiveRootSupport (K := K) air.reducedDegree fft.ζ

/-- The concrete support attached to a recovery interface consists of `d`-th roots. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.support_roots_of_unity
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {Q_F : Finset K}
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F) :
    ∀ u ∈ fft.support, u ^ air.reducedDegree = 1 :=
  primitiveRootSupport_roots_of_unity (K := K) fft.h_primitive

/-- The concrete support attached to a recovery interface has cardinality `d`. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.support_card
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {Q_F : Finset K}
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F) :
    fft.support.card = air.reducedDegree :=
  primitiveRootSupport_card (K := K) fft.h_primitive

/-- The concrete recovery algorithm attached to a primitive-root FFT interface. -/
def PrimitiveRootFFTCosetRecoveryInterface.recoverComponents
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {Q_F : Finset K}
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F)
    (z : K)
    (values : PrimitiveRootCosetValues (K := K) air.reducedDegree fft.ζ) :
    Fin air.reducedDegree → K :=
  primitiveRootRecoverComponents (K := K) air.reducedDegree fft.ζ z values

/-- Component recovery for every nonzero query in `Q_F` from the concrete primitive-root
FFT interface. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.recovers_components
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F)
    {z : K}
    (hzQ : z ∈ Q_F) :
    fft.recoverComponents z (fun u => qw.quotient.eval (z * u.1)) =
      fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
  have hd : air.reducedDegree ≠ 0 := by
    intro h
    exact fft.h_degree_nonzero (by simp [h])
  exact qw.primitiveRootRecoverComponents_correct
    air H g w challenges
    fft.h_primitive
    (primitiveRootFourier_orthogonality (K := K) fft.h_primitive hd)
    (fft.h_query_nonzero z hzQ)
    fft.h_degree_nonzero

/-- Component recovery at any nonzero coset base, not only at `Q_F` query bases. This is
the form needed for FRI/in-domain quotient reconstruction, where the coset base `y`
satisfies `y^d = embed(x)` for `x ∈ Q_D`. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.recovers_components_at
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F)
    {z : K}
    (hz : z ≠ 0) :
    fft.recoverComponents z (fun u => qw.quotient.eval (z * u.1)) =
      fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
  have hd : air.reducedDegree ≠ 0 := by
    intro h
    exact fft.h_degree_nonzero (by simp [h])
  exact qw.primitiveRootRecoverComponents_correct
    air H g w challenges
    fft.h_primitive
    (primitiveRootFourier_orthogonality (K := K) fft.h_primitive hd)
    hz
    fft.h_degree_nonzero

--/ **FFT/Coset Recovery Interface**: The missing paper ingredient for quotient component recovery.
--
--    The paper's Lemma 3 (Quotient components) proof requires recovering the component tuple `(q_1(z^d), ..., q_d(z^d))`
--    from the quotient polynomial `q` evaluated on a multiplicative coset `z · U`.
--
--    This structure states the needed mathematical fact in typed form:
--    - `d`: the decomposition parameter (reduced degree)
--    - `z`: the coset base point (a DEEP query point)
--    - `U`: a finite set of d-th roots of unity
--    - `q`: the overall quotient polynomial
--    - `components`: the component polynomials `q_j`
--    - `recoverComponents`: reconstruction from the evaluations of `q` on `z · U`
--    - `h_recovers_components`: correctness of that reconstruction on the true quotient
--
--    **Status**: The concrete primitive-root support, inverse-DFT recovery formula, and
--    Fourier orthogonality theorem are implemented above. Prefer
--    `PrimitiveRootFFTCosetRecoveryInterface` for new code; this legacy interface remains
--    as a protocol-shaped abstraction point.
--
--    Once this interface is implemented, `AIRTranscriptDeterminedByBarWitnessValues` becomes provable. -/
structure FFTCosetRecoveryInterface
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K) where
  /-- A finite set of d-th roots of unity in the field.
      For FFT inversion, this should be a cyclic subgroup of order d. -/
  U : Finset K
  /-- The roots of unity property: every element of U is a d-th root of unity. -/
  h_roots_of_unity : ∀ u ∈ U, u ^ air.reducedDegree = 1
  /-- A reconstruction algorithm for component values from quotient evaluations on
      the multiplicative coset `z · U`. -/
  recoverComponents : (z : K) → (U → K) → Fin air.reducedDegree → K
  /-- **Key property**: applying `recoverComponents` to the true coset evaluations of
      the overall quotient polynomial recovers the component tuple
      `(q_1(z^d), ..., q_d(z^d))`.

      Recovery is required only at the protocol query bases in `Q_F`; the concrete
      primitive-root implementation also records the necessary nonzero-query condition. -/
  h_recovers_components :
    ∀ z : K,
      z ∈ Q_F →
      recoverComponents z (fun u => qw.quotient.eval (z * u.1)) =
        fun j => (qw.components j).eval (z ^ air.reducedDegree)

/-- Component values are recovered from quotient evaluations on a coset once an
`FFTCosetRecoveryInterface` is supplied. -/
lemma fft_coset_component_recovery
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (z : K)
    (hzQ : z ∈ Q_F)
    (fft_interface : FFTCosetRecoveryInterface (K := K) air H g w challenges qw Q_F)
    (j : Fin air.reducedDegree) :
    fft_interface.recoverComponents z (fun u => qw.quotient.eval (z * u.1)) j =
      (qw.components j).eval (z ^ air.reducedDegree) := by
  exact congr_fun (fft_interface.h_recovers_components z hzQ) j

/-- The concrete primitive-root FFT interface instantiates the legacy protocol-shaped
interface for a fixed quotient witness. -/
def PrimitiveRootFFTCosetRecoveryInterface.toFFTCosetRecoveryInterface
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
```

The paper-shaped AIR setup is deliberately packaged, not concretized. `AIRPaperFieldSetup` corresponds to the finite extension field containing the needed roots/splitting data. `AIRGlobalRootProvider` chooses the primitive root and FRI root bases once such a field is available. `AIRPaperQuerySetSetup` packages the query-set side conditions rather than committing to a sampler beyond the paper.

```bash
sed -n '3853,3905p' ZkStarks/Lemmas/AIRSemantics.lean
```

```output
structure AIRVDPowerSplittingFieldSetup
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (D : Finset (ZMod p)) where
  h_vD_power_splits :
    (protocolVDPowerPolynomial (p := p) (e := e) d D).Splits
      (algebraMap (AIRProtocolField p e) Ksplit)

/-- Paper field package for Lemma 3 (Quotient components).

This is the paper-faithful abstraction for the finite extension field `K` used
in Protocol 3 (IOP for AIR using DEEP-ALI): `v_D(X^d)` splits in `K`, the
reduced degree is positive, and `K` contains the primitive `d`-th root `ζ`
used for quotient-component FFT recovery. This deliberately packages the
abstract field conditions from the paper rather than choosing concrete
production parameters. -/
structure AIRPaperFieldSetup
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (D : Finset (ZMod p)) where
  /-- The paper's polynomial `v_D(X^d)` splits in the selected finite field `K`. -/
  h_vD_power_splits :
    (protocolVDPowerPolynomial (p := p) (e := e) air.reducedDegree D).Splits
      (algebraMap (AIRProtocolField p e) Ksplit)
  /-- The reduced degree `d` is positive. -/
  h_degree_pos : 0 < air.reducedDegree
  /-- Primitive `d`-th root used to form the quotient-recovery subgroup `U = {ζ^i}`. -/
  ζ : Ksplit
  /-- The chosen `ζ` is primitive of order `d`. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree

/-- Forget the paper field package down to the `v_D(X^d)` splitting setup. -/
def AIRPaperFieldSetup.toVDPowerSplittingFieldSetup
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D) :
    AIRVDPowerSplittingFieldSetup
      (p := p) (e := e) Ksplit air.reducedDegree D where
  h_vD_power_splits := fieldSetup.h_vD_power_splits

```

```bash
sed -n '4125,4168p' ZkStarks/Lemmas/AIRSemantics.lean
```

```output
def airDthRootPreimageInProtocolField
    (d : ℕ)
    (D : Finset (ZMod p)) :
    Finset (AIRProtocolField p e) :=
  (Finset.univ : Finset (AIRProtocolField p e)).filter
    (fun z => z ^ d ∈ embeddedFRITargetSet (p := p) (e := e) D)

/-- Paper-style DEEP sampling domain.

This formalizes the paper's `F \ (\bar D ∪ H)` condition, with the additional finite
bad-base exclusion needed by the quotient-component recovery proof. -/
def airDeepQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit) :
    Finset (AIRProtocolField p e) :=
  (Finset.univ : Finset (AIRProtocolField p e)).filter
    (fun z =>
      z ≠ 0 ∧
      z ∉ embeddedTraceDomain (K := AIRProtocolField p e) H ∧
      z ∉ airDthRootPreimageInProtocolField (p := p) (e := e) d D ∧
      algebraMap (AIRProtocolField p e) Ksplit z ∉
        recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ)

/-- Paper-style FRI sampling domain with the quotient-recovery bad-base exclusion. -/
def airFRIQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    Finset (ZMod p) :=
  D.filter
    (fun x =>
```

```bash
sed -n '4342,4675p' ZkStarks/Lemmas/AIRSemantics.lean
```

```output
structure AIRQuerySamplingConditions
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) where
  h_nF : Q_F.card ≤ n_F
  h_nD : Q_D.card ≤ n_D
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0
  h_QF_zero_not_mem : (0 : AIRProtocolField p e) ∉ Q_F
  h_QD_zero_not_mem : (0 : ZMod p) ∉ Q_D
  h_deep_bad_exclusion :
    ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
      z ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots
  h_fri_bad_exclusion :
    ∀ x : Q_D,
      roots.friRootBase x ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots

def AIRQuerySamplingConditions.toProtocolSideConditions
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D}
    (sampling :
      AIRQuerySamplingConditions
        (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots) :
    AIRProtocolSideConditions (p := p) (e := e) Ksplit air Q_F Q_D where
  h_degree_base_nonzero := sampling.h_degree_base_nonzero
  h_QF_zero_not_mem := sampling.h_QF_zero_not_mem
  h_QD_zero_not_mem := sampling.h_QD_zero_not_mem

def AIRQuerySamplingConditions.toRecoveryCosetAvoidance
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D}
    (sampling :
      AIRQuerySamplingConditions
        (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots) :
    AIRRecoveryCosetAvoidance (p := p) (e := e) Ksplit air H Q_F Q_D roots :=
  AIRRecoveryCosetAvoidance.ofBadBaseExclusion
    (p := p) (e := e) (Ksplit := Ksplit) air H Q_F Q_D roots
    sampling.h_deep_bad_exclusion
    sampling.h_fri_bad_exclusion

/-- Build the concrete sampling contract from paper-style query domains.

The sampler supplies concrete `Q_F ⊆ F \ (\bar D ∪ H ∪ bad)` and
`Q_D ⊆ D \ bad`. The FRI root-base function may be global; it only has to agree with
the packaged root choices on the selected `Q_D`. -/
def AIRQuerySamplingConditions.ofPaperQueryDomains
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (rootBase : ZMod p → Ksplit)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_rootBase_eq : ∀ x : Q_D, roots.friRootBase x = rootBase x.1)
    (h_QF_subset :
      Q_F ⊆ airDeepQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D roots.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIQueryDomain
        (p := p) Ksplit air.reducedDegree H D roots.ζ rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots where
  h_nF := h_nF
  h_nD := h_nD
  h_degree_base_nonzero := h_degree_base_nonzero
  h_QF_zero_not_mem := by
    intro h_zero_mem
    have h_allowed := h_QF_subset h_zero_mem
    have h_nonzero :=
      (Finset.mem_filter.mp h_allowed).2.1
    exact h_nonzero rfl
  h_QD_zero_not_mem := by
    intro h_zero_mem
    have h_allowed := h_QD_subset h_zero_mem
    have h_nonzero :=
      (Finset.mem_filter.mp h_allowed).2.1
    exact h_nonzero rfl
  h_deep_bad_exclusion := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    have h_allowed := h_QF_subset hz0
    exact (Finset.mem_filter.mp h_allowed).2.2.2.2
  h_fri_bad_exclusion := by
    intro x
    have h_allowed := h_QD_subset x.2
    have h_root_bad :
        rootBase x.1 ∉
          recoveryCosetTraceBadBasesForRoot
            (p := p) Ksplit air.reducedDegree H roots.ζ :=
      (Finset.mem_filter.mp h_allowed).2.2
    rw [h_rootBase_eq x]
    exact h_root_bad

/-- Build the concrete sampling contract from the full paper-safe query domains.

The full domains combine the existing recovery-coset restrictions with the
envelope-safe restrictions required by the `Qbar` measure certificate. -/
def AIRQuerySamplingConditions.ofPaperFullQueryDomains
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (rootBase : ZMod p → Ksplit)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_rootBase_eq : ∀ x : Q_D, roots.friRootBase x = rootBase x.1)
    (h_QF_subset :
      Q_F ⊆ airDeepFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g roots.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g roots.ζ rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots :=
  AIRQuerySamplingConditions.ofPaperQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D Q_F Q_D n_F n_D roots rootBase
    h_nF h_nD h_degree_base_nonzero h_rootBase_eq
    (by
      intro z hz
      exact (Finset.mem_inter.mp (h_QF_subset hz)).1)
    (by
      intro x hx
      exact (Finset.mem_inter.mp (h_QD_subset hx)).1)

/-- Paper-style query-domain constructor using a global root provider.

This is the paper-facing version of `ofPaperQueryDomains`: the sampler and the
semantic reconstruction environment use the same abstractly supplied root data,
so no equality bridge to a separately chosen root package is needed. -/
def AIRQuerySamplingConditions.ofPaperQueryDomainsProvider
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_QF_subset :
      Q_F ⊆ airDeepQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D provider.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIQueryDomain
        (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D
      (provider.toSplittingRootChoices
        (p := p)
        (by
          intro x hx
          exact airFRIQueryDomain_subset_baseDomain
            (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase
            (h_QD_subset hx))) :=
  AIRQuerySamplingConditions.ofPaperQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D Q_F Q_D n_F n_D
    (provider.toSplittingRootChoices
      (p := p)
      (by
        intro x hx
        exact airFRIQueryDomain_subset_baseDomain
          (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase
          (h_QD_subset hx)))
    provider.rootBase
    h_nF h_nD h_degree_base_nonzero
    (by intro x; rfl)
    h_QF_subset h_QD_subset

/-- Full paper-safe query-domain constructor using a global root provider. -/
def AIRQuerySamplingConditions.ofPaperFullQueryDomainsProvider
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_QF_subset :
      Q_F ⊆ airDeepFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D
      (provider.toSplittingRootChoices
        (p := p)
        (by
          intro x hx
          exact airFRIFullQueryDomain_subset_baseDomain
            (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
            (h_QD_subset hx))) :=
  AIRQuerySamplingConditions.ofPaperFullQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D g Q_F Q_D n_F n_D
    (provider.toSplittingRootChoices
      (p := p)
      (by
        intro x hx
        exact airFRIFullQueryDomain_subset_baseDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
          (h_QD_subset hx)))
    provider.rootBase
    h_nF h_nD h_degree_base_nonzero
    (by intro x; rfl)
    h_QF_subset h_QD_subset

/-- Paper query-set package for Lemma 3 (Quotient components).

This is the paper-faithful abstraction for query selection in Protocol 3 (IOP for AIR using DEEP-ALI).
It does not commit to an executable sampler. Instead it records that the
abstract query sets have the requested cardinality bounds and lie in the
paper-safe domains determined by the field package `AIRPaperFieldSetup`. -/
structure AIRPaperQuerySetSetup
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  /-- DEEP query cardinality bound. -/
  h_nF : Q_F.card ≤ n_F
  /-- FRI query cardinality bound. -/
  h_nD : Q_D.card ≤ n_D
  /-- The reduced degree is nonzero in the base field; needed for inverse FFT. -/
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0
  /-- FRI query targets are selected from the paper's base domain `D`. -/
  h_QD_subset_D : Q_D ⊆ D
  /-- DEEP queries lie in the full paper-safe domain. -/
  h_QF_subset_safe :
    Q_F ⊆ airDeepFullQueryDomain
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
  /-- FRI queries lie in the full paper-safe domain. -/
  h_QD_subset_safe :
    Q_D ⊆ airFRIFullQueryDomain
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
        (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase

/-- The paper query-set package implies the existing sampling-condition
interface used by the reconstruction machinery. -/
def AIRPaperQuerySetSetup.toSamplingConditions
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (querySetup :
      AIRPaperQuerySetSetup
        (p := p) (e := e) Ksplit air H D g fieldSetup Q_F Q_D n_F n_D) :
```

```bash
sed -n '4710,5288p' ZkStarks/Lemmas/AIRSemantics.lean
```

```output
structure AIRLayerTwoSplittingFieldEnvironment
    (M C : ℕ)
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (h_d_pos : 0 < air.reducedDegree) where
  /-- The base splitting field setup with Qbar and envelope root facts.
      Note: We use Ksplit from the type parameters to ensure typeclass coherence. -/
  splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
    g air.reducedDegree Q_F Q_D n_F n_D

  /-- The primitive d-th root of unity in Ksplit powering the FFT. -/
  ζ : Ksplit

  /-- ζ is primitive for the AIR reduced degree. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree

  /-- The reduced degree is nonzero in the base field, hence in Ksplit.
      This is the characteristic-side condition needed for inverse-DFT. -/
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0

  /-- The original DEEP query set avoids zero before lifting to Ksplit.
      Lifted nonzeroness is derived from injectivity of the field embedding. -/
  h_QF_zero_not_mem : (0 : AIRProtocolField p e) ∉ Q_F

  /-- For each x ∈ Q_D, a chosen d-th root of embed(x) in Ksplit.
      These are the coset bases for FRI (in-domain) quotient reconstruction. -/
  friRootBase : Q_D → Ksplit

  /-- Each friRootBase satisfies the d-th power equation. -/
  h_friRootBase_pow :
    ∀ x : Q_D, (friRootBase x) ^ air.reducedDegree =
      algebraMap (ZMod p) Ksplit x.1

  /-- The FRI target set avoids zero before embedding into Ksplit.
      Root-base nonzeroness is derived from this and `h_friRootBase_pow`. -/
  h_QD_zero_not_mem : (0 : ZMod p) ∉ Q_D

  /-- DEEP recovery cosets avoid the embedded trace domain.
      This implies `Z_H` is nonzero where quotient values are recovered. -/
  h_deep_coset_not_mem_trace :
    ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
      ∀ (i : Fin air.reducedDegree),
      z * (ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H

  /-- FRI recovery cosets avoid the embedded trace domain.
      This implies `Z_H` is nonzero where quotient values are recovered. -/
  h_fri_coset_not_mem_trace :
    ∀ x : Q_D, ∀ (i : Fin air.reducedDegree),
      friRootBase x * (ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H

/-- Assemble the splitting-field environment from the smaller obligation packages.

This constructor assembles the quantified paper-side obligation packages:
field-independent protocol side conditions, required roots in the splitting
field, recovery-coset trace avoidance, and the envelope-root setup. -/
def AIRLayerTwoSplittingFieldEnvironment.ofComponents
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g air.reducedDegree Q_F Q_D n_F n_D)
    (side : AIRProtocolSideConditions (p := p) (e := e) Ksplit air Q_F Q_D)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (avoidance : AIRRecoveryCosetAvoidance (p := p) (e := e) Ksplit air H Q_F Q_D roots) :
    AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos where
  splitting := splitting
  ζ := roots.ζ
  h_primitive := roots.h_primitive
  h_degree_base_nonzero := side.h_degree_base_nonzero
  h_QF_zero_not_mem := side.h_QF_zero_not_mem
  friRootBase := roots.friRootBase
  h_friRootBase_pow := roots.h_friRootBase_pow
  h_QD_zero_not_mem := side.h_QD_zero_not_mem
  h_deep_coset_not_mem_trace := avoidance.h_deep_coset_not_mem_trace
  h_fri_coset_not_mem_trace := avoidance.h_fri_coset_not_mem_trace

/-- One-stop algebraic-closure constructor for the Layer 2 splitting-field environment.

This chooses the protocol algebraic closure as `Ksplit`, constructs the envelope-root
setup and algebraic root choices automatically, and leaves only the protocol-side
nonzeroness conditions plus trace-domain avoidance as inputs. -/
noncomputable def AIRLayerTwoSplittingFieldEnvironment.ofAlgebraicClosure
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolAlgebraicClosure p e) M C}
    [IsScalarTower (ZMod p) (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e)]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (side : AIRProtocolSideConditions
      (p := p) (e := e) (AIRProtocolAlgebraicClosure p e) air Q_F Q_D)
    (avoidance : AIRRecoveryCosetAvoidance
      (p := p) (e := e) (AIRProtocolAlgebraicClosure p e) air H Q_F Q_D
      (protocolAlgebraicClosureRootChoices
        (p := p) (e := e) air Q_D h_d_pos side.h_degree_base_nonzero)) :
    AIRLayerTwoSplittingFieldEnvironment M C (AIRProtocolAlgebraicClosure p e)
      air H g Q_F Q_D n_F n_D h_d_pos :=
  AIRLayerTwoSplittingFieldEnvironment.ofComponents
    (p := p) (e := e)
    (Ksplit := AIRProtocolAlgebraicClosure p e)
    (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    (n_F := n_F) (n_D := n_D) (h_d_pos := h_d_pos)
    (protocolAlgebraicClosureSplittingSetup
      (p := p) (e := e) g air.reducedDegree Q_F Q_D n_F n_D
      h_d_pos h_nF h_nD)
    side
    (protocolAlgebraicClosureRootChoices
      (p := p) (e := e) air Q_D h_d_pos side.h_degree_base_nonzero)
    avoidance

/-- Construct `AIRPrimitiveRootFFTEnvironment` from the splitting-field environment.

The primitive root comes directly from the environment. Degree nonzeroness is lifted from
the base-field condition `h_degree_base_nonzero`.
The lifted query nonzeroness is derived from `h_QF_zero_not_mem` and injectivity of the
field embedding. -/
def AIRLayerTwoSplittingFieldEnvironment.toPrimitiveRootFFTEnvironment
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRPrimitiveRootFFTEnvironment (K := Ksplit) air
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) where
  ζ := env.ζ
  h_primitive := env.h_primitive
  h_degree_nonzero := by
    intro h_zero
    have h_map_zero :
        (algebraMap (ZMod p) Ksplit) (air.reducedDegree : ZMod p) =
          (algebraMap (ZMod p) Ksplit) 0 := by
      simpa using h_zero
    exact env.h_degree_base_nonzero ((algebraMap (ZMod p) Ksplit).injective h_map_zero)
  h_query_nonzero := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    intro h_zero
    have h_map_zero :
        (algebraMap (AIRProtocolField p e) Ksplit) z0 =
          (algebraMap (AIRProtocolField p e) Ksplit) 0 := by
      simpa using h_zero
    have h_z0_zero : z0 = 0 :=
      (algebraMap (AIRProtocolField p e) Ksplit).injective h_map_zero
    exact env.h_QF_zero_not_mem (by simpa [h_z0_zero] using hz0)

/-- Construct `AIRFRIRootBaseEnvironment` from the splitting-field environment.

The root bases and power equations come from `friRootBase` and `h_friRootBase_pow`.
Root-base nonzeroness is derived from `h_QD_zero_not_mem`. -/
def AIRLayerTwoSplittingFieldEnvironment.toFRIRootBaseEnvironment
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRFRIRootBaseEnvironment (K := Ksplit) air Q_D where
  rootBase := env.friRootBase
  h_root_pow := env.h_friRootBase_pow
  h_root_nonzero := by
    intro x
    exact rootBase_nonzero_of_pow_eq_nonzero
      (K := Ksplit)
      (Nat.ne_of_gt h_d_pos)
      (env.h_friRootBase_pow x)
      (by
        intro h_zero
        have h_map_zero :
            (algebraMap (ZMod p) Ksplit) x.1 =
              (algebraMap (ZMod p) Ksplit) 0 := by
          simpa using h_zero
        have h_x_zero : x.1 = 0 := (algebraMap (ZMod p) Ksplit).injective h_map_zero
        exact env.h_QD_zero_not_mem (by simpa [h_x_zero] using x.2))

/-- Construct `AIRLayerTwoQbarCompatibility` from the splitting-field environment.

This derives all Qbar membership facts from the envelope polynomial factors in
`AIRSplittingFieldSetup`, and derives `Z_H` nonvanishing from the trace-domain avoidance
facts supplied by the splitting-field environment.

The primitive-root support for coset indexing is `U = {ζ^i | i : Fin d}`. -/
def AIRLayerTwoSplittingFieldEnvironment.toQbarCompatibility
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRLayerTwoQbarCompatibility
      (K := Ksplit)
      air H g (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D
      (AIRLayerTwoSplittingFieldEnvironment.toPrimitiveRootFFTEnvironment env).toFFTInterface
      (AIRLayerTwoSplittingFieldEnvironment.toFRIRootBaseEnvironment env) where
  Qbar := env.splitting.Qbar
  h_deep_query_mem := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_QF_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by simp)
  h_deep_shifted_query_mem := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_gz_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by
        unfold embedBasePoint
        rw [IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit g]
        simp)
  h_deep_coset_mem := by
    intro z hz u
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_QF_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by simp [mul_pow, hζ_pow])
  h_deep_shifted_coset_mem := by
    intro z hz u
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_gz_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by
        unfold embedBasePoint
        rw [IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit g]
        simp [mul_pow, hζ_pow, mul_assoc, mul_comm])
  h_deep_vanishing_ne_zero := by
    intro z hz u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    intro h_zero
    exact env.h_deep_coset_not_mem_trace z hz i
      (vanishingPoly.eval_eq_zero_iff_mem.mp h_zero)
  h_fri_query_mem := by
    intro x
    simpa [airQ3, embedBasePoint,
      ← IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit x.1] using
      env.splitting.mem_Qbar_of_airQ3_eq (x := x.1) x.2
  h_fri_coset_mem := by
    intro x u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ2_pow_eq
      (Finset.mem_union_left _ x.2)
      (by
        change (env.friRootBase x * env.ζ ^ (i : ℕ)) ^ air.reducedDegree =
          algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x.1)
        rw [mul_pow, hζ_pow, env.h_friRootBase_pow x, mul_one, embedBasePoint]
        exact IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit x.1)
  h_fri_shifted_coset_mem := by
    intro x u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hx_shift : (g ^ air.reducedDegree) * x.1 ∈ airQ2 g air.reducedDegree Q_D := by
      unfold airQ2
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.2)
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ2_pow_eq hx_shift
      (by
        change (algebraMap (ZMod p) Ksplit g * (env.friRootBase x * env.ζ ^ (i : ℕ))) ^
            air.reducedDegree =
          algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) ((g ^ air.reducedDegree) * x.1))
        calc
          (algebraMap (ZMod p) Ksplit g * (env.friRootBase x * env.ζ ^ (i : ℕ))) ^
              air.reducedDegree
              = (algebraMap (ZMod p) Ksplit g) ^ air.reducedDegree *
                  ((env.friRootBase x) ^ air.reducedDegree *
                    (env.ζ ^ (i : ℕ)) ^ air.reducedDegree) := by
                    rw [mul_pow, mul_pow]
          _ = (algebraMap (ZMod p) Ksplit g) ^ air.reducedDegree *
                ((algebraMap (ZMod p) Ksplit x.1) * 1) := by
                rw [env.h_friRootBase_pow x, hζ_pow]
          _ = algebraMap (ZMod p) Ksplit ((g ^ air.reducedDegree) * x.1) := by
                simp [map_mul, map_pow]
          _ = algebraMap (AIRProtocolField p e) Ksplit
                (embedBasePoint (K := AIRProtocolField p e) ((g ^ air.reducedDegree) * x.1)) := by
                rw [embedBasePoint]
                exact IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit
                  ((g ^ air.reducedDegree) * x.1))
  h_fri_vanishing_ne_zero := by
    intro x u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    intro h_zero
    exact env.h_fri_coset_not_mem_trace x i
      (vanishingPoly.eval_eq_zero_iff_mem.mp h_zero)

/-- Construct the full Layer 2 reconstruction datum from a splitting-field environment.

This is the direct handoff object consumed by
`airTranscriptDeterminedByCosetReconstructionData`; the three intermediate interfaces are
still available separately, but downstream users should usually consume this accessor. -/
def AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRLayerTwoCosetReconstructionData
      (K := Ksplit)
      air H g (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D :=
  AIRLayerTwoCosetReconstructionData.ofEnvironments
    (K := Ksplit)
    air H g (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D
    (AIRLayerTwoSplittingFieldEnvironment.toPrimitiveRootFFTEnvironment env)
    (AIRLayerTwoSplittingFieldEnvironment.toFRIRootBaseEnvironment env)
    (AIRLayerTwoSplittingFieldEnvironment.toQbarCompatibility env)

/-- Protocol-field specialization of `toCosetReconstructionData`.

When the splitting field is the Protocol 3 (IOP for AIR using DEEP-ALI)
ambient field itself, `liftedProtocolQueries` is definitionally transported
back to the original query set. This is the handoff shape expected by the
theorem wrappers over `GaloisField p e`. -/
def AIRLayerTwoSplittingFieldEnvironment.toProtocolFieldCosetReconstructionData
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C (AIRProtocolField p e)
      air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRLayerTwoCosetReconstructionData
      (K := AIRProtocolField p e) air H g Q_F Q_D := by
  simpa [liftedProtocolQueries_self] using
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
      (p := p) (e := e) env)

/-- The reconstruction datum produced by a splitting-field environment inherits the paper's
cardinality bound for `Qbar`. -/
lemma AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData_Qbar_card
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar.card ≤
      2 * air.reducedDegree * (e * n_F + n_D) + n_D := by
  exact env.splitting.h_Qbar_card

/-- The paper-shaped enlarged query environment associated to a splitting-field
environment.

This exposes the explicit `Q₁`, `Q₂`, `Q₃`, and `Qbar` objects with the paper's cardinality
bound, while the reconstruction-data accessor exposes the proof-relevant coset data. -/
def AIRLayerTwoSplittingFieldEnvironment.toBarQueryEnvironment
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRBarQueryEnvironment
      (K := Ksplit)
      air H g (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D e n_F n_D where
  Q1 := liftedProtocolQueries (p := p) (e := e) Ksplit
    (airQ1 (p := p) (e := e) g Q_F)
  Q2 := airQ2 g air.reducedDegree Q_D
  Q3 := airQ3 Q_D
  Qbar := env.splitting.Qbar
  h_Qbar_card := env.splitting.h_Qbar_card

/-- The main handoff theorem: from splitting-field environment to full Layer 2 determination.

This theorem constructs `AIRTranscriptDeterminedByBarWitnessValues` from an
`AIRLayerTwoSplittingFieldEnvironment`, completing the paper-side to reconstruction-side
connection for Protocol 3 (IOP for AIR using DEEP-ALI).

**Prerequisites**: This theorem requires a witness family `w` and quotient witness `qw`
satisfying the AIR constraint identity. These are semantic data that the current repo
does not yet construct, but the theorem shows exactly how the splitting-field side
conditions enable transcript determination once such witnesses exist.

**Unproved obligations**: The input `env` contains the mathematical obligations that remain
for the paper's actual splitting-field construction: primitive-root existence, root choices,
base-field reduced-degree nonzeroness, zero-avoidance for query sets, and `Z_H`
trace-domain avoidance on the recovery cosets. -/
def airTranscriptDeterminedBySplittingFieldEnvironment
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges Ksplit)
    (qw : AIRQuotientWitness (K := Ksplit) air H g w challenges) :
    AIRTranscriptDeterminedByBarWitnessValues
      (K := Ksplit)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D :=
  airTranscriptDeterminedByCosetReconstructionData
    (K := Ksplit)
    air H g w challenges qw
    (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env)

/-- Full paper-shaped query environment from a splitting-field environment.

This packages the explicit enlarged environment, the reconstructed transcript-determination
theorem, and the fact that both use the same `Qbar`. -/
def airPaperQueryEnvironmentOfSplittingField
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges Ksplit)
    (qw : AIRQuotientWitness (K := Ksplit) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := Ksplit)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D e n_F n_D where
  barEnvironment := AIRLayerTwoSplittingFieldEnvironment.toBarQueryEnvironment env
  determination :=
    airTranscriptDeterminedBySplittingFieldEnvironment
      (Ksplit := Ksplit) env w challenges qw
  h_Qbar_card := by
    rfl

/-- Full paper-shaped query environment directly from the four splitting-field components.

This is a high-level adapter below the paper-facing API: if one supplies the
envelope-root setup, protocol-side conditions, algebraic root choices, and coset
avoidance facts separately, this assembles the paper-shaped Layer 2
determination package. The paper theorem itself quantifies over the packaged
setup assumptions rather than choosing concrete field/query data. -/
def airPaperQueryEnvironmentOfComponents
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g air.reducedDegree Q_F Q_D n_F n_D)
    (side : AIRProtocolSideConditions (p := p) (e := e) Ksplit air Q_F Q_D)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
```

`Prob/AIRPaper.lean` is where the paper-shaped Protocol 3 data becomes a measure statement. The key idea is: sample Qbar witness randomizers, reconstruct the Layer 2 quotient transcript deterministically, and prove the resulting joint/quotient laws are witness-independent using the generalized Lemma 1 path.

```bash
rg -n '^(structure|def|theorem|lemma) ' ZkStarks/Prob/AIRPaper.lean | sed -n '1,220p'
```

```output
65:structure AIRLayerTwoQuotientTranscript
85:def projectAIRLayerTwoToQuotient
105:def QbarPointwiseDegreeReduction
117:def QbarWitnessCorrectionInterpolable
129:theorem qbarWitnessCorrectionInterpolable_of_pointwiseDegreeReduction
152:lemma qbar_eval₂_modByMonic_eq_of_eval₂_eq_zero
175:theorem qbarWitnessCorrectionInterpolable_of_vanishing_inverse
218:def qbarMinpolyProduct
222:lemma qbarMinpolyProduct_monic
230:lemma qbarMinpolyProduct_eval₂_eq_zero
239:lemma qbarMinpolyProduct_natDegree_le_sum
246:lemma qbar_minpoly_natDegree_sum_le_card_mul_finrank
258:lemma qbarMinpolyProduct_degree_le_of_natDegree_sum_le
265:lemma vanishingPoly_eval₂_eq_zero_iff_mem_embeddedTraceDomain
302:lemma vanishingPoly_eval₂_ne_zero_of_not_mem_embeddedTraceDomain
310:lemma minpoly_isCoprime_vanishingPoly_of_eval₂_ne_zero
324:lemma qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero
338:structure QbarVanishingInverseCertificate
357:theorem qbar_vanishing_inverse_of_isCoprime
377:def qbarVanishingInverseCertificateOfCoprime
400:def qbarMinpolyProductVanishingInverseCertificate
416:def qbarMinpolyProductVanishingInverseCertificateOfBounds
431:theorem QbarVanishingInverseCertificate.to_correctionInterpolable
440:def qbarRandomizedWitnessOracle
457:def qbarRandomizedWitnessMeasure
470:def qbarRandomizerTranslation
487:def polynomialDegreeLtTranslation
502:lemma qbarRandomizerTranslation_map_pi_uniformPolynomialMeasure
564:theorem qbarRandomizedWitnessMeasure_witness_independent
624:structure AIRQbarWitnessMeasureInterface
639:def airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
655:def airQbarWitnessMeasureInterfaceOfPointwiseDegreeReduction
678:def airQbarWitnessMeasureInterfaceOfVanishingInverse
702:def airQbarWitnessMeasureInterfaceOfCertificate
725:def airQbarWitnessMeasureInterfaceOfMinpolyBounds
751:def airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
776:lemma splittingFieldEnvironment_finrank_Qbar_budget
807:def airLayerTwoMaskingBudget
820:lemma airLayerTwoMaskingBudget_le
839:def airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
889:def airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeTraceAvoidance
936:def airQbarWitnessMeasureInterfaceOfSplittingFieldTraceExclusion
983:def airQbarWitnessMeasureInterfaceOfSplittingFieldEnvelopeQueryDomains
1033:def airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomains
1088:def airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
1147:def airPaperLayerTwoJointMeasure
1162:def airPaperLayerTwoQuotientMeasure
1177:theorem airPaperLayerTwoJointMeasure_witness_independent
1198:theorem airPaperLayerTwoQuotientMeasure_witness_independent
1218:theorem airPaperLayerTwoReconstruction_recovers_honest_transcript
1235:def AIRQuotientEvaluationSpaceOver
1254:structure AIRJointWitnessQuotientSpaceOver
1271:def projectAIRPaperLayerTwoToQuotientEvaluationSpaceOver
1279:def projectAIRPaperLayerTwoToJointWitnessQuotientSpaceOver
1292:structure AIRQuotientMeasureInterfaceOver
1316:def airPaperAIRQuotientMeasureInterfaceOver
1361:structure AIRLayerTwoImplementationOver
1370:def airPaperLayerTwoImplementationOver
1384:def airPaperLayerTwoImplementationOverOfMinpolyBounds
1405:def airPaperLayerTwoImplementationOverOfFiniteDimensionalBounds
1431:def airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
```

```bash
sed -n '65,190p' ZkStarks/Prob/AIRPaper.lean
```

```output
structure AIRLayerTwoQuotientTranscript
    (K : Type*) [Field K] (d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  /-- DEEP-query quotient component values `q_j(z^d)` for `z ∈ Q_F`. -/
  deep_quotient_values : Q_F → Fin d → K
  /-- FRI-query quotient component values `q_j(x)` for `x ∈ Q_D`. -/
  fri_quotient_values : Q_D → Fin d → K

noncomputable instance airLayerTwoQuotientTranscriptMeasurableSpace
    {d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRLayerTwoQuotientTranscript K d Q_F Q_D) :=
  ⊤

noncomputable instance airLayerTwoQuotientTranscriptDiscreteMeasurableSpace
    {d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRLayerTwoQuotientTranscript K d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Project a full semantic Layer 2 transcript to its quotient-component fields. -/
def projectAIRLayerTwoToQuotient
    {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)}
    (t : AIRLayerTwoQueryTranscript K M d Q_F Q_D) :
    AIRLayerTwoQuotientTranscript K d Q_F Q_D where
  deep_quotient_values := fun z => (t.deep_values z).quotient_values
  fri_quotient_values := fun x => (t.fri_values x).quotient_values

end MeasurableInstances

section GeneralizedLemmaOne

variable {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- A sufficient pointwise degree-reduction hypothesis over an enlarged query
environment.

This says every `K`-valued function on `Qbar` is represented by evaluations of
a base-field polynomial of degree `< h`. The paper usually proves the needed
statement through the image/range of a Reed-Solomon map; this stronger version
is useful as a direct sufficient condition. -/
def QbarPointwiseDegreeReduction
    (Qbar : Finset K) (h : ℕ) : Prop :=
  ∀ f : Qbar → K, ∃ r : PolynomialsDegreeLt p h,
    ∀ z : Qbar, r.val.eval₂ (algebraMap (ZMod p) K) z.1 = f z

/-- The exact correction-interpolation condition needed for generalized
Lemma 1 (Extension field evaluation).

For any two witness polynomials, their evaluation difference on `Qbar` can be
absorbed into the `v_H · r` mask by translating the bounded randomizer. This is
the paper's Lemma 1 (Extension field evaluation) mechanism stated at the level
needed by the measure proof. -/
def QbarWitnessCorrectionInterpolable
    (H : Finset (ZMod p)) (Qbar : Finset K) (h : ℕ) : Prop :=
  ∀ w w' : Polynomial (ZMod p),
    ∃ delta : PolynomialsDegreeLt p h,
      ∀ z : Qbar,
        (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
            delta.val.eval₂ (algebraMap (ZMod p) K) z.1 =
          w.eval₂ (algebraMap (ZMod p) K) z.1 -
            w'.eval₂ (algebraMap (ZMod p) K) z.1

/-- Pointwise degree reduction plus nonvanishing of `v_H` gives the correction
interpolation condition used by generalized Lemma 1 (Extension field evaluation). -/
theorem qbarWitnessCorrectionInterpolable_of_pointwiseDegreeReduction
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (h_reduce : QbarPointwiseDegreeReduction (p := p) Qbar h)
    (h_nonzero : ∀ z : Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 ≠ 0) :
    QbarWitnessCorrectionInterpolable (p := p) H Qbar h := by
  intro w w'
  classical
  rcases h_reduce
      (fun z : Qbar =>
        (w.eval₂ (algebraMap (ZMod p) K) z.1 -
            w'.eval₂ (algebraMap (ZMod p) K) z.1) /
          (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1) with
    ⟨delta, h_delta⟩
  refine ⟨delta, ?_⟩
  intro z
  rw [h_delta z]
  field_simp [h_nonzero z]

/-- Remainder by a monic polynomial preserves evaluation at roots of that polynomial.

This is the generic semantic-field version used by the paper-shaped `Qbar`
correction argument. -/
lemma qbar_eval₂_modByMonic_eq_of_eval₂_eq_zero
    {P f : Polynomial (ZMod p)} {x : K}
    (hP : P.Monic)
    (hx : P.eval₂ (algebraMap (ZMod p) K) x = 0) :
    (f %ₘ P).eval₂ (algebraMap (ZMod p) K) x =
      f.eval₂ (algebraMap (ZMod p) K) x := by
  have h := congrArg
    (fun poly : Polynomial (ZMod p) =>
      poly.eval₂ (algebraMap (ZMod p) K) x)
    (Polynomial.modByMonic_add_div f hP)
  change (f %ₘ P + P * (f /ₘ P)).eval₂
      (algebraMap (ZMod p) K) x =
    f.eval₂ (algebraMap (ZMod p) K) x at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hx, zero_mul, add_zero] at h
  exact h

/-- Paper-shaped correction interpolation from a base-field envelope polynomial
and a pointwise inverse to `v_H` on `Qbar`.

This is the narrow algebraic core needed after constructing the paper's enlarged
environment: if `P` vanishes on `Qbar`, has degree at most `h`, and an inverse
polynomial `vH_inv` satisfies `v_H(z) * vH_inv(z) = 1` on `Qbar`, then every
witness difference is absorbed by translating the degree-`< h` randomizer. -/
theorem qbarWitnessCorrectionInterpolable_of_vanishing_inverse
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    {P vH_inv : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_inv : ∀ z : Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
          vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1) :
    QbarWitnessCorrectionInterpolable (p := p) H Qbar h := by
  intro w w'
  let correction := (w - w') * vH_inv
  let deltaPoly := correction %ₘ P
  have h_delta_degree : deltaPoly.degree < h :=
    (Polynomial.degree_modByMonic_lt correction hP_monic).trans_le hP_degree
  let delta : PolynomialsDegreeLt p h := ⟨deltaPoly, h_delta_degree⟩
```

```bash
sed -n '338,440p' ZkStarks/Prob/AIRPaper.lean
```

```output
structure QbarVanishingInverseCertificate
    (H : Finset (ZMod p)) (Qbar : Finset K) (h : ℕ) where
  /-- Base-field envelope polynomial that vanishes on `Qbar`. -/
  P : Polynomial (ZMod p)
  /-- The envelope is monic, so remainder reduction has the expected degree bound. -/
  hP_monic : P.Monic
  /-- The envelope fits inside the randomizer degree budget. -/
  hP_degree : P.degree ≤ h
  /-- Every point of `Qbar` is a root of the envelope after base change. -/
  hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0
  /-- A base-field polynomial inverse to `v_H` on `Qbar`. -/
  vH_inv : Polynomial (ZMod p)
  /-- The inverse relation on `Qbar`. -/
  h_inv : ∀ z : Qbar,
    (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
        vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1

/-- Coprimality of the envelope with `v_H` produces the pointwise inverse needed
on `Qbar`. -/
theorem qbar_vanishing_inverse_of_isCoprime
    {H : Finset (ZMod p)} {Qbar : Finset K} {P : Polynomial (ZMod p)}
    (hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_coprime : IsCoprime P (vanishingPoly H)) :
    ∃ vH_inv : Polynomial (ZMod p),
      ∀ z : Qbar,
        (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
            vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1 := by
  rcases h_coprime with ⟨a, b, hbezout⟩
  refine ⟨b, ?_⟩
  intro z
  have h_eval := congrArg
    (fun poly : Polynomial (ZMod p) =>
      poly.eval₂ (algebraMap (ZMod p) K) z.1)
    hbezout
  simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_vanish z] at h_eval
  simpa [mul_comm] using h_eval

/-- Construct the full `Qbar` inverse certificate from an arbitrary base-field
envelope plus a coprimality proof. -/
def qbarVanishingInverseCertificateOfCoprime
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    {P : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish : ∀ z : Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_coprime : IsCoprime P (vanishingPoly H)) :
    QbarVanishingInverseCertificate (K := K) H Qbar h :=
  let inv := Classical.choose
    (qbar_vanishing_inverse_of_isCoprime (K := K)
      (H := H) (Qbar := Qbar) hP_vanish h_coprime)
  { P := P
    hP_monic := hP_monic
    hP_degree := hP_degree
    hP_vanish := hP_vanish
    vH_inv := inv
    h_inv := Classical.choose_spec
      (qbar_vanishing_inverse_of_isCoprime (K := K)
        (H := H) (Qbar := Qbar) hP_vanish h_coprime) }

/-- Construct the certificate using the canonical minimal-polynomial envelope
of `Qbar`. The remaining obligations are exactly the paper-specific degree
budget and trace-domain/coprimality proof. -/
def qbarMinpolyProductVanishingInverseCertificate
    [Algebra.IsIntegral (ZMod p) K]
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (hP_degree : (qbarMinpolyProduct (p := p) Qbar).degree ≤ h)
    (h_coprime : IsCoprime (qbarMinpolyProduct (p := p) Qbar) (vanishingPoly H)) :
    QbarVanishingInverseCertificate (K := K) H Qbar h :=
  qbarVanishingInverseCertificateOfCoprime
    (K := K) (H := H) (Qbar := Qbar) (h := h)
    (qbarMinpolyProduct_monic (p := p) Qbar)
    hP_degree
    (qbarMinpolyProduct_eval₂_eq_zero (p := p))
    h_coprime

/-- Construct the minpoly-product certificate from the exact paper obligations:
the sum of minimal-polynomial degrees fits in the masking budget, and `v_H`
does not vanish on the enlarged environment. -/
def qbarMinpolyProductVanishingInverseCertificateOfBounds
    [Algebra.IsIntegral (ZMod p) K]
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (h_sum : (∑ z ∈ Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_nonzero : ∀ z : Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 ≠ 0) :
    QbarVanishingInverseCertificate (K := K) H Qbar h :=
  qbarMinpolyProductVanishingInverseCertificate
    (K := K) (H := H) (Qbar := Qbar) (h := h)
    (qbarMinpolyProduct_degree_le_of_natDegree_sum_le (p := p) h_sum)
    (qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero
      (K := K) (H := H) (Qbar := Qbar) h_nonzero)

/-- A `Qbar` inverse certificate directly implies the correction-interpolation
condition required by generalized Lemma 1 (Extension field evaluation). -/
theorem QbarVanishingInverseCertificate.to_correctionInterpolable
    {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ}
    (cert : QbarVanishingInverseCertificate (K := K) H Qbar h) :
    QbarWitnessCorrectionInterpolable (p := p) H Qbar h :=
  qbarWitnessCorrectionInterpolable_of_vanishing_inverse
    (K := K) (H := H) (Qbar := Qbar) (h := h)
    cert.hP_monic cert.hP_degree cert.hP_vanish cert.h_inv

/-- Randomized witness evaluations on an enlarged semantic query environment. -/
def qbarRandomizedWitnessOracle
```

```bash
sed -n '624,855p' ZkStarks/Prob/AIRPaper.lean
```

```output
structure AIRQbarWitnessMeasureInterface
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)] where
  /-- Law of randomized witness values on the enlarged paper environment `Qbar`. -/
  μ_bar :
    (w : Fin M → Polynomial (ZMod p)) →
      Measure (data.Qbar → WitnessValueVector K M)
  /-- Generalized Lemma 1 (Extension field evaluation) witness-independence over `Qbar`. -/
  h_bar_witness_independent :
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
      μ_bar w = μ_bar w'

/-- Instantiate the paper-shaped `Qbar` witness law from the generalized
Lemma 1 (Extension field evaluation)
correction-interpolation hypothesis. -/
def airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_corr : QbarWitnessCorrectionInterpolable (p := p) H data.Qbar h) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data where
  μ_bar w := qbarRandomizedWitnessMeasure (M := M) (h := h) H data.Qbar w
  h_bar_witness_independent w w' :=
    qbarRandomizedWitnessMeasure_witness_independent
      (K := K) (M := M) (h := h) h_corr w w'

/-- A direct sufficient constructor using pointwise degree reduction and
nonvanishing of the trace-domain vanishing polynomial on `Qbar`. -/
def airQbarWitnessMeasureInterfaceOfPointwiseDegreeReduction
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_reduce : QbarPointwiseDegreeReduction (p := p) data.Qbar h)
    (h_nonzero : ∀ z : data.Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 ≠ 0) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    (qbarWitnessCorrectionInterpolable_of_pointwiseDegreeReduction
      (K := K) (H := H) (Qbar := data.Qbar) (h := h) h_reduce h_nonzero)

/-- Instantiate the paper-shaped `Qbar` witness law from a base-field envelope
polynomial and a pointwise inverse to `v_H` on `Qbar`.

This is the preferred algebraic handoff for the paper's enlarged environment:
the proof only needs an envelope that vanishes on `Qbar`, has degree within the
randomizer budget, and makes `v_H` invertible on those points. -/
def airQbarWitnessMeasureInterfaceOfVanishingInverse
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    {P vH_inv : Polynomial (ZMod p)}
    (hP_monic : P.Monic)
    (hP_degree : P.degree ≤ h)
    (hP_vanish : ∀ z : data.Qbar, P.eval₂ (algebraMap (ZMod p) K) z.1 = 0)
    (h_inv : ∀ z : data.Qbar,
      (vanishingPoly H).eval₂ (algebraMap (ZMod p) K) z.1 *
          vH_inv.eval₂ (algebraMap (ZMod p) K) z.1 = 1) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfCorrectionInterpolable
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    (qbarWitnessCorrectionInterpolable_of_vanishing_inverse
      (K := K) (H := H) (Qbar := data.Qbar) (h := h)
      hP_monic hP_degree hP_vanish h_inv)

/-- Instantiate the paper-shaped `Qbar` witness law from a complete envelope
inverse certificate. -/
def airQbarWitnessMeasureInterfaceOfCertificate
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (cert : QbarVanishingInverseCertificate (K := K) H data.Qbar h) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfVanishingInverse
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    cert.hP_monic cert.hP_degree cert.hP_vanish cert.h_inv

/-- Instantiate the paper-shaped `Qbar` witness law from the concrete minpoly
degree budget and a global trace-domain avoidance condition for `Qbar`.

The two hypotheses are the exact algebraic facts needed by the paper's
envelope argument:
- the sum of base-field minimal-polynomial degrees fits in the randomizer
  degree budget, and
- every enlarged query point avoids the trace domain, so `v_H` is invertible
  there. -/
def airQbarWitnessMeasureInterfaceOfMinpolyBounds
    [Algebra.IsIntegral (ZMod p) K]
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_sum : (∑ z ∈ data.Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfCertificate
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    (qbarMinpolyProductVanishingInverseCertificateOfBounds
      (K := K) (H := H) (Qbar := data.Qbar) (h := h)
      h_sum
      (fun z =>
        vanishingPoly_eval₂_ne_zero_of_not_mem_embeddedTraceDomain
          (K := K) (H := H) (q := z.1) (h_trace_avoid z)))

/-- Finite-dimensional variant of `airQbarWitnessMeasureInterfaceOfMinpolyBounds`.

For a finite extension over the base field, every minimal-polynomial degree is
bounded by the extension finrank. Thus a cardinality/finrank budget for `Qbar`
implies the minpoly-degree-sum budget. -/
def airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
    [Algebra.IsIntegral (ZMod p) K]
    [FiniteDimensional (ZMod p) K]
    {h : ℕ}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_budget : Module.finrank (ZMod p) K * data.Qbar.card ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data :=
  airQbarWitnessMeasureInterfaceOfMinpolyBounds
    (K := K) (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    data
    ((qbar_minpoly_natDegree_sum_le_card_mul_finrank
      (p := p) (K := K) data.Qbar).trans h_budget)
    h_trace_avoid

/-- The concrete masking-budget reduction for the paper splitting-field environment.

The paper environment gives `|Qbar| ≤ 2*d*(e*n_F+n_D)+n_D`. In a finite
ambient extension, multiplying by the base-field finrank turns the paper
cardinality bound into the minpoly-degree-sum budget consumed by generalized
Lemma 1 (Extension field evaluation). -/
lemma splittingFieldEnvironment_finrank_Qbar_budget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (h_budget :
      Module.finrank (ZMod p) Ksplit *
          (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤ h) :
    Module.finrank (ZMod p) Ksplit *
        (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar.card ≤ h :=
  (Nat.mul_le_mul_left (Module.finrank (ZMod p) Ksplit)
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData_Qbar_card
      (p := p) (e := e) env)).trans h_budget

/-- The paper-shaped masking degree budget for the AIR Layer 2 `Qbar` argument.

Choosing the randomizer degree to be this value discharges the numeric
finite-dimensional minpoly-degree budget for a splitting-field environment. -/
def airLayerTwoMaskingBudget
    {e : ℕ}
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (n_F n_D : ℕ) : ℕ :=
  Module.finrank (ZMod p) Ksplit *
    (2 * air.reducedDegree * (e * n_F + n_D) + n_D)

/-- The exact paper-shaped masking budget satisfies the budget inequality by
reflexivity. -/
lemma airLayerTwoMaskingBudget_le
    {e : ℕ}
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (n_F n_D : ℕ) :
    Module.finrank (ZMod p) Ksplit *
        (2 * air.reducedDegree * (e * n_F + n_D) + n_D) ≤
      airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D := by
  rfl

/-- Paper-environment constructor for the `Qbar` witness law.

The splitting-field environment supplies the paper cardinality bound for
`Qbar`. To turn that into generalized Lemma 1 (Extension field evaluation) over `Qbar`, it remains to supply
a randomizer-degree budget against the ambient finrank and a global proof that
all `Qbar` points avoid the trace domain. -/
def airQbarWitnessMeasureInterfaceOfSplittingFieldEnvironment
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D h : ℕ}
```

```bash
sed -n '1147,1438p' ZkStarks/Prob/AIRPaper.lean
```

```output
def airPaperLayerTwoJointMeasure
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D) :=
  Measure.map
    (reconstructLayerTwoTranscriptFromQbar
      (K := K) air H g challenges Q_F Q_D data)
    (bar_interface.μ_bar w)

/-- Paper-shaped quotient-component law, derived as the quotient marginal of the
full Layer 2 transcript law. -/
def airPaperLayerTwoQuotientMeasure
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w : Fin M → Polynomial (ZMod p)) :
    Measure (AIRLayerTwoQuotientTranscript K air.reducedDegree Q_F Q_D) :=
  Measure.map projectAIRLayerTwoToQuotient
    (airPaperLayerTwoJointMeasure
      (K := K) (air := air) (H := H) (g := g)
      challenges data bar_interface w)

/-- The paper pushforward step: witness-independence on `Qbar` implies
witness-independence of the full queried Layer 2 transcript. -/
theorem airPaperLayerTwoJointMeasure_witness_independent
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w w' : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoJointMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w =
      airPaperLayerTwoJointMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w' := by
  exact congrArg
    (Measure.map
      (reconstructLayerTwoTranscriptFromQbar
        (K := K) air H g challenges Q_F Q_D data))
    (bar_interface.h_bar_witness_independent w w')

/-- The quotient-component marginal is also witness-independent, because it is a
deterministic projection of the full Layer 2 transcript law. -/
theorem airPaperLayerTwoQuotientMeasure_witness_independent
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data)
    (w w' : Fin M → Polynomial (ZMod p)) :
    airPaperLayerTwoQuotientMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w =
      airPaperLayerTwoQuotientMeasure
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w' := by
  exact congrArg (Measure.map projectAIRLayerTwoToQuotient)
    (airPaperLayerTwoJointMeasure_witness_independent
      (K := K) (air := air) (H := H) (g := g)
      challenges data bar_interface w w')

/-- The reconstruction map used by the paper-shaped measure layer recovers the
semantic honest Layer 2 transcript when evaluated on the real witness oracle. -/
theorem airPaperLayerTwoReconstruction_recovers_honest_transcript
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    (w : Fin M → Polynomial (ZMod p))
    (qw : AIRQuotientWitness (K := K) air H g w challenges) :
    reconstructLayerTwoTranscriptFromQbar
        (K := K) air H g challenges Q_F Q_D data
        (fun y => witnessEvalAt (K := K) w y.1) =
      layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D :=
  reconstructLayerTwoTranscriptFromQbar_correct
    (K := K) air H g w challenges qw Q_F Q_D data

/-- Generic quotient evaluation space for Protocol 3 (IOP for AIR using DEEP-ALI).

Unlike the legacy `QuotientEvaluationSpace`, this type is generic in the
semantic field `K`. It is the natural codomain for the paper-shaped splitting
field path. -/
def AIRQuotientEvaluationSpaceOver
    (K : Type*) (d : ℕ) (Q_D : Finset (ZMod p)) : Type _ :=
  Fin d → Q_D → K

noncomputable instance airQuotientEvaluationSpaceOverMeasurableSpace
    {K : Type*} {d : ℕ} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D) :=
  ⊤

noncomputable instance airQuotientEvaluationSpaceOverDiscreteMeasurableSpace
    {K : Type*} {d : ℕ} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Generic witness-plus-quotient transcript space for Protocol 3 (IOP for AIR using DEEP-ALI).

The witness component is evaluated on the semantic DEEP query set `Q_F` over
the chosen field `K`; the quotient component is evaluated on the base-field
FRI query set `Q_D`, with values in `K`. -/
structure AIRJointWitnessQuotientSpaceOver
    (K : Type*) (M d : ℕ) (Q_F : Finset K) (Q_D : Finset (ZMod p)) where
  witness_evals : Fin M → Q_F → K
  quotient_evals : Fin d → Q_D → K

noncomputable instance airJointWitnessQuotientSpaceOverMeasurableSpace
    {K : Type*} {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D) :=
  ⊤

noncomputable instance airJointWitnessQuotientSpaceOverDiscreteMeasurableSpace
    {K : Type*} {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Project the paper-shaped semantic transcript to the generic quotient
evaluation space. -/
def projectAIRPaperLayerTwoToQuotientEvaluationSpaceOver
    (d : ℕ)
    (t : AIRLayerTwoQueryTranscript K M d Q_F Q_D) :
    AIRQuotientEvaluationSpaceOver K d Q_D :=
  fun j x => (t.fri_values x).quotient_values j

/-- Project the paper-shaped semantic transcript to the generic
witness-plus-quotient space. -/
def projectAIRPaperLayerTwoToJointWitnessQuotientSpaceOver
    (d : ℕ)
    (t : AIRLayerTwoQueryTranscript K M d Q_F Q_D) :
    AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D where
  witness_evals := fun i z => (t.deep_values z).witness_values i
  quotient_evals := fun j x => (t.fri_values x).quotient_values j

/-- Generic quotient-measure interface for the paper-shaped Protocol 3 (IOP for AIR using DEEP-ALI)
Layer 2 transcript.

This is deliberately generic in the semantic field `K`; it avoids the legacy
`QuerySet'`/`GaloisField p e` specialization and therefore does not need any
transport through `liftedProtocolQueries`. -/
structure AIRQuotientMeasureInterfaceOver
    (K : Type*) [Field K]
    (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  μ_quotient :
    ∀ [MeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D)],
      (w : Fin M → Polynomial (ZMod p)) →
        Measure (AIRQuotientEvaluationSpaceOver K d Q_D)
  h_quotient_witness_independent :
    ∀ [MeasurableSpace (AIRQuotientEvaluationSpaceOver K d Q_D)],
      ∀ (w w' : Fin M → Polynomial (ZMod p)),
        μ_quotient w = μ_quotient w'
  μ_joint :
    ∀ [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)],
      (w : Fin M → Polynomial (ZMod p)) →
        Measure (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)
  h_joint_witness_independent :
    ∀ [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)],
      ∀ (w w' : Fin M → Polynomial (ZMod p)),
        μ_joint w = μ_joint w'

/-- Instantiate the generic quotient-measure interface from the paper-shaped
`Qbar` pushforward law. -/
def airPaperAIRQuotientMeasureInterfaceOver
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data) :
    AIRQuotientMeasureInterfaceOver K M air.reducedDegree Q_F Q_D where
  μ_quotient := by
    intro _inst w
    exact
      Measure.map
        (projectAIRPaperLayerTwoToQuotientEvaluationSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree)
        (airPaperLayerTwoJointMeasure
          (K := K) (air := air) (H := H) (g := g)
          challenges data bar_interface w)
  h_quotient_witness_independent := by
    intro _inst w w'
    exact congrArg
      (Measure.map
        (projectAIRPaperLayerTwoToQuotientEvaluationSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree))
      (airPaperLayerTwoJointMeasure_witness_independent
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w w')
  μ_joint := by
    intro _inst w
    exact
      Measure.map
        (projectAIRPaperLayerTwoToJointWitnessQuotientSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree)
        (airPaperLayerTwoJointMeasure
          (K := K) (air := air) (H := H) (g := g)
          challenges data bar_interface w)
  h_joint_witness_independent := by
    intro _inst w w'
    exact congrArg
      (Measure.map
        (projectAIRPaperLayerTwoToJointWitnessQuotientSpaceOver
          (K := K) (M := M) (Q_F := Q_F) (Q_D := Q_D) air.reducedDegree))
      (airPaperLayerTwoJointMeasure_witness_independent
        (K := K) (air := air) (H := H) (g := g)
        challenges data bar_interface w w')

/-- Generic paper-shaped Layer 2 implementation bundle for Protocol 3 (IOP for AIR using DEEP-ALI). -/
structure AIRLayerTwoImplementationOver
    (K : Type*) [Field K]
    (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  h_interface : AIRQuotientMeasureInterfaceOver K M d Q_F Q_D

/-- Build a generic paper-shaped Layer 2 implementation from any generalized
Lemma 1 (Extension field evaluation) `Qbar` source law. -/
def airPaperLayerTwoImplementationOver
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (bar_interface : AIRQbarWitnessMeasureInterface (K := K) (air := air) (H := H)
      (g := g) (Q_F := Q_F) (Q_D := Q_D) data) :
    AIRLayerTwoImplementationOver K M air.reducedDegree Q_F Q_D where
  h_interface :=
    airPaperAIRQuotientMeasureInterfaceOver
      (K := K) (air := air) (H := H) (g := g)
      challenges data bar_interface

/-- Generic paper-shaped Layer 2 implementation from minpoly-degree budget and
trace-domain avoidance. -/
def airPaperLayerTwoImplementationOverOfMinpolyBounds
    [Algebra.IsIntegral (ZMod p) K]
    {h : ℕ}
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_sum : (∑ z ∈ data.Qbar, (minpoly (ZMod p) z).natDegree) ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRLayerTwoImplementationOver K M air.reducedDegree Q_F Q_D :=
  airPaperLayerTwoImplementationOver
    (K := K) (air := air) (H := H) (g := g)
    challenges data
    (airQbarWitnessMeasureInterfaceOfMinpolyBounds
      (K := K) (air := air) (H := H) (g := g)
      (Q_F := Q_F) (Q_D := Q_D) (h := h)
      data h_sum h_trace_avoid)

/-- Generic paper-shaped Layer 2 implementation from a finite-dimensional
`Qbar` cardinality budget and trace-domain avoidance. -/
def airPaperLayerTwoImplementationOverOfFiniteDimensionalBounds
    [Algebra.IsIntegral (ZMod p) K]
    [FiniteDimensional (ZMod p) K]
    {h : ℕ}
    (challenges : AIRChallenges K)
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    [MeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (Fin M → PolynomialsDegreeLt p h)]
    [MeasurableSpace (data.Qbar → WitnessValueVector K M)]
    (h_budget : Module.finrank (ZMod p) K * data.Qbar.card ≤ h)
    (h_trace_avoid : ∀ z : data.Qbar, z.1 ∉ embeddedTraceDomain (K := K) H) :
    AIRLayerTwoImplementationOver K M air.reducedDegree Q_F Q_D :=
  airPaperLayerTwoImplementationOver
    (K := K) (air := air) (H := H) (g := g)
    challenges data
    (airQbarWitnessMeasureInterfaceOfFiniteDimensionalBounds
      (K := K) (air := air) (H := H) (g := g)
      (Q_F := Q_F) (Q_D := Q_D) (h := h)
      data h_budget h_trace_avoid)

/-- Generic paper-shaped Layer 2 implementation from a splitting-field
environment plus full paper-safe query-domain membership.

This is the transport-free Protocol 3 (IOP for AIR using DEEP-ALI) path: the
semantic field stays as the arbitrary splitting field `Ksplit`, and the DEEP
query set is `liftedProtocolQueries Ksplit Q_F_base` throughout. -/
def airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
    {e : ℕ} [Fact (e > 0)]
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
```

The theorem wrapper `AIRZK.lean` exposes both the unconditional witness-only theorem and the paper-shaped Protocol 3 Layer 2 theorem. The public audit target is `theorem6_protocol3_modeled_layer_two_hvzk`; it is intentionally stated over the packaged paper inputs rather than over a concrete production sampler.

```bash
rg -n '^(structure|def|theorem) ' ZkStarks/Theorems/AIRZK.lean | sed -n '1,220p'
```

```output
59:structure Domain (p : ℕ) [Fact p.Prime] where
72:def D_bar (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
82:def MerkleRoot : Type := UInt64
85:structure VerifierChallenges (p e : ℕ) [Fact p.Prime] [Fact (e > 0)] where
130:theorem for Protocol 3 (IOP for AIR using DEEP-ALI). The lower-level
143:def airHonestTranscriptMeasure
166:def airSimulatorTranscriptMeasure
184:def airHonestTranscriptProbabilityMeasure
200:def airSimulatorTranscriptProbabilityMeasure
230:structure AIRProtocolZK
293:theorem air_protocol_zk
368:def AIRLayerTwoTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
391:def airLayerTwoHonestMeasure
424:def airLayerTwoSimulatorMeasure
470:structure AIRLayerTwoZK
508:theorem air_layer_two_zk
554:theorem air_layer_two_simulator_correct
586:theorem air_layer_two_deterministic_fri_simulator_correct
634:theorem air_paper_layer_two_joint_simulator_correct_of_minpoly_bounds
681:theorem air_paper_layer_two_quotient_simulator_correct_of_minpoly_bounds
734:theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_environment
794:theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_envelope_trace_avoidance
855:theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_trace_exclusion
915:theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_envelope_query_domains
979:theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_full_query_domains
1045:theorem air_paper_layer_two_joint_simulator_correct_of_splitting_field_full_query_domains_exact_budget
1122:structure AIRPaperLayerTwoZKOver
1143:theorem air_paper_layer_two_zk_over
1165:theorem air_paper_layer_two_zk_over_of_splitting_field_full_query_domains_exact_budget
1225:theorem air_paper_layer_two_zk_over_of_splitting_setup_full_query_domains_provider_exact_budget
1277:theorem air_paper_layer_two_zk_over_of_paper_setups_exact_budget
1313:structure AIRPaperProtocol3ProofInputs
1338:def AIRPaperProtocol3ProofInputs.implementation
1367:theorem air_paper_layer_two_zk_over_of_protocol3_inputs_exact_budget
1402:theorem theorem6_protocol3_modeled_layer_two_hvzk
1449:theorem air_layer_two_honest_projection
1485:theorem air_layer_two_simulator_projection
1566:structure AIRConservativeExtension
1657:theorem air_conservative_extension
1731:structure AIRLayerTwoImplementation
1761:structure AIRLayerTwoZKResults
1796:def air_instantiate_layer_two
```

```bash
sed -n '1122,1418p' ZkStarks/Theorems/AIRZK.lean
```

```output
structure AIRPaperLayerTwoZKOver
    {K : Type*} [Field K]
    {M d : ℕ}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (AIRQuotientEvaluationSpaceOver (p := p) K d Q_D)]
    [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)]
    (impl : AIRLayerTwoImplementationOver (p := p) K M d Q_F Q_D) where
  /-- The full modeled Layer 2 transcript law is independent of the witness. -/
  h_joint_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      impl.h_interface.μ_joint w =
        impl.h_interface.μ_joint (fun _ => 0)
  /-- The quotient-component marginal law is independent of the witness. -/
  h_quotient_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      impl.h_interface.μ_quotient w =
        impl.h_interface.μ_quotient (fun _ => 0)

/-- Any generic paper-shaped Layer 2 implementation immediately gives the
Layer 2 simulator-correctness package. -/
theorem air_paper_layer_two_zk_over
    {K : Type*} [Field K]
    {M d : ℕ}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (AIRQuotientEvaluationSpaceOver (p := p) K d Q_D)]
    [MeasurableSpace (AIRJointWitnessQuotientSpaceOver K M d Q_F Q_D)]
    (impl : AIRLayerTwoImplementationOver (p := p) K M d Q_F Q_D) :
    AIRPaperLayerTwoZKOver impl where
  h_joint_simulator_correct w :=
    impl.h_interface.h_joint_witness_independent w (fun _ => 0)
  h_quotient_simulator_correct w :=
    impl.h_interface.h_quotient_witness_independent w (fun _ => 0)

/-- Exact-budget, full-query-domain generic Layer 2 ZK theorem for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is a lower-level adapter below
`theorem6_protocol3_modeled_layer_two_hvzk`: the semantic field
is an arbitrary splitting field `Ksplit`, the query sets remain in that field
via `liftedProtocolQueries`, and the query-environment obligations are full
paper-safe query-domain membership for `Q_F` and `Q_D`. -/
theorem air_paper_layer_two_zk_over_of_splitting_field_full_query_domains_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D
      n_F n_D h_d_pos)
    (challenges : AIRChallenges Ksplit)
    [MeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D))]
    [DiscreteMeasurableSpace
      (Fin M →
        PolynomialsDegreeLt p
          (airLayerTwoMaskingBudget (p := p) (e := e) air n_F n_D))]
    [MeasurableSpace
      ((AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar →
        WitnessValueVector Ksplit M)]
    [MeasurableSpace
      (AIRQuotientEvaluationSpaceOver (p := p) Ksplit air.reducedDegree Q_D)]
    [MeasurableSpace
      (AIRJointWitnessQuotientSpaceOver Ksplit M air.reducedDegree
        (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D)]
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain (p := p) (e := e) Ksplit air.reducedDegree H D g ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase) :
    AIRPaperLayerTwoZKOver
      (airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
        (p := p) (e := e) env challenges h_QF_subset h_QD_subset) :=
  air_paper_layer_two_zk_over
    (airPaperLayerTwoImplementationOverOfSplittingFieldFullQueryDomainsExactBudget
      (p := p) (e := e) env challenges h_QF_subset h_QD_subset)

/-- Sampler-facing exact-budget generic Layer 2 ZK theorem for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is an adapter below the paper-package API. Given a finite splitting setup,
a root provider, cardinality bookkeeping for `n_F`/`n_D`, and sampled query
sets contained in the full safe domains, the theorem assembles the sampling
contract, recovery-coset avoidance, envelope trace avoidance, and paper-shaped
Layer 2 implementation internally. -/
theorem air_paper_layer_two_zk_over_of_splitting_setup_full_query_domains_provider_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {h_d_pos : 0 < air.reducedDegree}
    (splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g air.reducedDegree Q_F_base Q_D n_F n_D)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_nF : Q_F_base.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (challenges : AIRChallenges Ksplit)
    (h_QF_subset :
      Q_F_base ⊆
        airDeepFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ)
    (h_QD_subset :
      Q_D ⊆
        airFRIFullQueryDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
          provider.rootBase) :
    AIRPaperLayerTwoZKOver
      (airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget
        (p := p) (e := e) (h_d_pos := h_d_pos)
        splitting provider h_nF h_nD h_degree_base_nonzero challenges
        h_QF_subset h_QD_subset) :=
  air_paper_layer_two_zk_over
    (airPaperLayerTwoImplementationOverOfSplittingSetupFullQueryDomainsProviderExactBudget
      (p := p) (e := e) (h_d_pos := h_d_pos)
      splitting provider h_nF h_nD h_degree_base_nonzero challenges
      h_QF_subset h_QD_subset)

/-- Paper-package exact-budget generic Layer 2 ZK theorem for
Protocol 3 (IOP for AIR using DEEP-ALI).

This is the theorem-level handoff used by the public paper-numbered alias
`theorem6_protocol3_modeled_layer_two_hvzk`: the field and query assumptions are
supplied through the paper-facing packages `AIRPaperFieldSetup` and
`AIRPaperQuerySetSetup`. Rejection sampling remains an optional way to build the
query package, but it is no longer part of the primary statement. -/
theorem air_paper_layer_two_zk_over_of_paper_setups_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (querySetup :
      AIRPaperQuerySetSetup
        (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D)
    (challenges : AIRChallenges Ksplit) :
    AIRPaperLayerTwoZKOver
      (airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
        fieldSetup querySetup challenges) :=
  air_paper_layer_two_zk_over
    (airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
      fieldSetup querySetup challenges)

/-- One-bundle paper inputs for Theorem 6 (The IOP from Protocol 3 (IOP for AIR
using DEEP-ALI) is perfect honest-verifier zero-knowledge), at the modeled
Layer 2 level.

This is a convenience package over the already paper-faithful
`AIRPaperFieldSetup` and `AIRPaperQuerySetSetup` surfaces. It does not add
mathematical assumptions; it just bundles the paper's quantified field and
query hypotheses into a single object to pass to the theorem layer. -/
structure AIRPaperProtocol3ProofInputs
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F_base : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The paper's finite field package: `v_D(X^d)` splits and `ζ` is primitive. -/
  fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D
  /-- The paper-safe query-set/cardinality package. -/
  querySetup :
    AIRPaperQuerySetSetup
      (p := p) (e := e) Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D
  /-- Verifier challenges for Protocol 3 (IOP for AIR using DEEP-ALI). -/
  challenges : AIRChallenges Ksplit

/-- The concrete Layer 2 implementation induced by bundled Protocol 3 proof
inputs. -/
def AIRPaperProtocol3ProofInputs.implementation
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (inputs :
      AIRPaperProtocol3ProofInputs
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D) :
    AIRLayerTwoImplementationOver
      (p := p) Ksplit M air.reducedDegree
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F_base) Q_D :=
  airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
    inputs.fieldSetup inputs.querySetup inputs.challenges

/-- One-call paper-input theorem for the modeled Layer 2 part of Theorem 6
(The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect
honest-verifier zero-knowledge). -/
theorem air_paper_layer_two_zk_over_of_protocol3_inputs_exact_budget
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (inputs :
      AIRPaperProtocol3ProofInputs
        (p := p) (e := e) (n_F := n_F) (n_D := n_D)
        air H D g Q_F_base Q_D) :
    AIRPaperLayerTwoZKOver
      (AIRPaperProtocol3ProofInputs.implementation
        (p := p) (e := e) inputs) :=
  air_paper_layer_two_zk_over
    (AIRPaperProtocol3ProofInputs.implementation
      (p := p) (e := e) inputs)

/-- Public paper-numbered alias for Theorem 6 (The IOP from Protocol 3 (IOP for
AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge), at the modeled
Layer 2 transcript level.

The paper quantifies over the field and query-set setup assumptions. In Lean
those assumptions are bundled by `AIRPaperProtocol3ProofInputs`; this theorem is
therefore the short, paper-facing name for
`air_paper_layer_two_zk_over_of_protocol3_inputs_exact_budget`. -/
theorem theorem6_protocol3_modeled_layer_two_hvzk
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra.IsIntegral (ZMod p) Ksplit]
    [FiniteDimensional (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {M C n_F n_D : ℕ}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F_base : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (inputs :
```

## 6. Canonical decomposition path
The canonical path mirrors the AIR quotient-measure architecture but uses a normalized independent randomizer construction in `Prob/Canonical.lean`. It is useful for audit because it shows the witness+quotient measure interface instantiated concretely, including marginal compatibility for conservative extension back to the witness-only theorem.

```bash
for f in ZkStarks/Lemmas/Canonical.lean ZkStarks/Theorems/CanonicalZK.lean ZkStarks/Prob/Canonical.lean; do rg --with-filename -n '^(structure|def|theorem|lemma) ' "$f"; done | sed -n '1,260p'
```

```output
ZkStarks/Lemmas/Canonical.lean:60:structure CanonicalDecomposition where
ZkStarks/Lemmas/Canonical.lean:128:def CanonicalQuotientSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
ZkStarks/Lemmas/Canonical.lean:137:structure JointCanonicalSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
ZkStarks/Lemmas/Canonical.lean:173:structure CanonicalQuotientMeasureInterface
ZkStarks/Lemmas/Canonical.lean:243:def projectCanonicalToWitness {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
ZkStarks/Lemmas/Canonical.lean:257:structure CanonicalMarginalCompatibility
ZkStarks/Lemmas/Canonical.lean:300:structure CanonicalWitnessQuotientZK
ZkStarks/Lemmas/Canonical.lean:347:theorem canonical_witness_quotient_zk
ZkStarks/Lemmas/Canonical.lean:386:structure CanonicalJointDistributionIndependent
ZkStarks/Lemmas/Canonical.lean:426:theorem canonical_decomposition_lemma
ZkStarks/Lemmas/Canonical.lean:480:theorem canonical_proof_by_reference
ZkStarks/Theorems/CanonicalZK.lean:51:structure CanonicalChallenges
ZkStarks/Theorems/CanonicalZK.lean:65:structure CanonicalEvaluationResponses
ZkStarks/Theorems/CanonicalZK.lean:76:structure CanonicalFRITranscript
ZkStarks/Theorems/CanonicalZK.lean:94:structure CanonicalProtocolTranscript
ZkStarks/Theorems/CanonicalZK.lean:113:def embedFinsetToExtension {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
ZkStarks/Theorems/CanonicalZK.lean:167:def canonicalHonestWitnessMeasure
ZkStarks/Theorems/CanonicalZK.lean:188:def canonicalSimulatorWitnessMeasure
ZkStarks/Theorems/CanonicalZK.lean:203:def canonicalHonestWitnessProbabilityMeasure
ZkStarks/Theorems/CanonicalZK.lean:219:def canonicalSimulatorWitnessProbabilityMeasure
ZkStarks/Theorems/CanonicalZK.lean:247:structure CanonicalProtocolZK
ZkStarks/Theorems/CanonicalZK.lean:310:theorem canonical_protocol_zk
ZkStarks/Theorems/CanonicalZK.lean:378:def CanonicalLayerTwoTranscript (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
ZkStarks/Theorems/CanonicalZK.lean:401:def canonicalLayerTwoHonestMeasure
ZkStarks/Theorems/CanonicalZK.lean:434:def canonicalLayerTwoSimulatorMeasure
ZkStarks/Theorems/CanonicalZK.lean:480:structure CanonicalLayerTwoZK
ZkStarks/Theorems/CanonicalZK.lean:517:theorem canonical_layer_two_zk
ZkStarks/Theorems/CanonicalZK.lean:562:theorem canonical_layer_two_simulator_correct
ZkStarks/Theorems/CanonicalZK.lean:591:theorem canonical_randomizer_layer_two_zk
ZkStarks/Theorems/CanonicalZK.lean:622:theorem canonical_randomizer_layer_two_simulator_correct
ZkStarks/Theorems/CanonicalZK.lean:659:theorem canonical_layer_two_deterministic_fri_simulator_correct
ZkStarks/Theorems/CanonicalZK.lean:708:theorem canonical_layer_two_honest_projection
ZkStarks/Theorems/CanonicalZK.lean:744:theorem canonical_layer_two_simulator_projection
ZkStarks/Theorems/CanonicalZK.lean:814:structure CanonicalConservativeExtension
ZkStarks/Theorems/CanonicalZK.lean:876:theorem canonical_conservative_extension
ZkStarks/Theorems/CanonicalZK.lean:976:structure CanonicalLayerTwoImplementation
ZkStarks/Theorems/CanonicalZK.lean:1015:structure CanonicalLayerTwoZKResults
ZkStarks/Theorems/CanonicalZK.lean:1099:def canonical_instantiate_layer_two
ZkStarks/Theorems/CanonicalZK.lean:1162:def canonical_normalized_randomizer_layer_two_implementation
ZkStarks/Theorems/CanonicalZK.lean:1196:def canonical_instantiate_normalized_randomizer_layer_two
ZkStarks/Prob/Canonical.lean:32:def CanonicalQuotientRandomizerSpace
ZkStarks/Prob/Canonical.lean:90:def canonicalEmbedBaseToExtension (z : ZMod p) : GaloisField p e :=
ZkStarks/Prob/Canonical.lean:94:def canonicalQuotientRandomizerEvaluationMap
ZkStarks/Prob/Canonical.lean:103:def canonicalQuotientRandomizerMeasure
ZkStarks/Prob/Canonical.lean:109:def canonicalQuotientRandomizerProbabilityMeasure
ZkStarks/Prob/Canonical.lean:115:lemma canonicalQuotientRandomizerProbabilityMeasure_isProbabilityMeasure
ZkStarks/Prob/Canonical.lean:133:lemma canonicalQuotientRandomizerProbabilityMeasure_univ
ZkStarks/Prob/Canonical.lean:145:def canonicalQuotientRandomizerEvaluationMeasure
ZkStarks/Prob/Canonical.lean:157:def canonicalQuotientRandomizerEvaluationProbabilityMeasure
ZkStarks/Prob/Canonical.lean:167:lemma canonicalQuotientRandomizerEvaluationProbabilityMeasure_isProbabilityMeasure
ZkStarks/Prob/Canonical.lean:181:lemma canonicalQuotientRandomizerEvaluationProbabilityMeasure_univ
ZkStarks/Prob/Canonical.lean:196:def canonicalPairToJoint
ZkStarks/Prob/Canonical.lean:207:def canonicalIndependentRandomizerJointMeasure
ZkStarks/Prob/Canonical.lean:230:def canonicalNormalizedQuotientJointMeasure
ZkStarks/Prob/Canonical.lean:250:lemma projectCanonicalToWitness_comp_canonicalPairToJoint
ZkStarks/Prob/Canonical.lean:266:theorem map_projectCanonicalToWitness_canonicalIndependentRandomizerJointMeasure
ZkStarks/Prob/Canonical.lean:310:theorem map_projectCanonicalToWitness_canonicalNormalizedQuotientJointMeasure
ZkStarks/Prob/Canonical.lean:354:theorem canonicalQuotientRandomizerEvaluationMeasure_witness_independent
ZkStarks/Prob/Canonical.lean:367:theorem canonicalIndependentRandomizerJointMeasure_witness_independent
ZkStarks/Prob/Canonical.lean:395:theorem canonicalNormalizedQuotientJointMeasure_witness_independent
ZkStarks/Prob/Canonical.lean:424:def canonicalRandomizerQuotientMeasureInterface
ZkStarks/Prob/Canonical.lean:460:def canonicalNormalizedRandomizerQuotientMeasureInterface
ZkStarks/Prob/Canonical.lean:494:lemma canonicalNormalizedRandomizerQuotientMeasureInterface_quotient_univ
ZkStarks/Prob/Canonical.lean:515:def canonicalNormalizedRandomizerMarginalCompatibility
```

```bash
sed -n '109,210p' ZkStarks/Lemmas/Canonical.lean
```

```output
-- 4. MEASURE: Joint canonical measure
--    Implemented by `Prob/Canonical.lean` as
--    `canonicalIndependentRandomizerJointMeasure`.
--    Represents: combined distribution of witness and canonical quotient evaluations
--    Construction: should combine witness randomizers and quotient randomizers as in
--    the paper, then push forward through the canonical transcript map.
--
-- 5. THEOREM: Canonical quotient evaluations are witness-independent
--    Implemented in `Prob/Canonical.lean`, which also provides a concrete
--    `CanonicalQuotientMeasureInterface` value.

-- TYPED INTERFACE: Canonical Quotient Evaluation Layer (Implementation Target)
--
-- These are actual Lean types that define the exact interface needed for canonical
-- quotient evaluation measures. They replace the prose comments above with typed signatures.

/-- Canonical quotient evaluation space: evaluations (q_i(z^{|H|})) for i ∈ [d-1], z ∈ Q_D.
    Q_D is in the base field ZMod p (as per QuerySet'), but evaluations are in extension field.
    This is the type that a future `canonicalQuotientMeasure` would be defined on. -/
def CanonicalQuotientSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d : ℕ) (Q_D : Finset (ZMod p)) : Type :=
  Fin (d - 1) → Q_D → GaloisField p e

/-- Joint canonical witness+quotient evaluation space.
    Q_F is in extension field, Q_D is in base field (as per QuerySet').
    This is the type that a future `jointCanonicalMeasure` would be defined on.
    NOTE: Not declared as a product measure - the joint structure is intentionally
    left open for proper implementation via pushforward of underlying randomizers. -/
structure JointCanonicalSpace (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ) (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) where
  /-- Witness evaluations on Q_F (extension field).
      This uses `JointEvaluationSpace` to match the existing witness-only transcript model.
      Note: EvaluationSpace is defined on `galoisClosure Q_F`, not `Q_F` directly. -/
  witness_evals : JointEvaluationSpace p e Q_F M
  /-- Canonical quotient evaluations (at |H|-powers) on Q_D (base field, embedded).
      Each quotient component is evaluated at points in Q_D. -/
  quotient_evals : Fin (d - 1) → Q_D → GaloisField p e

-- Establish MeasurableSpace for the structure via discrete measurable space
-- Since this is a finite type (structure of finite function types), all sets are measurable

noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (JointCanonicalSpace p e M d Q_F Q_D) :=
  ⊤  -- The top (discrete) measurable space where all sets are measurable

noncomputable instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {M d : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (JointCanonicalSpace p e M d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- ADAPTER INTERFACE: Canonical Quotient Evaluation Measure (Non-Tautological Version)
    This is the typed interface satisfied by the concrete paper-shaped
    implementation in `Prob/Canonical.lean`.

    The fields specify exactly what properties a canonical quotient measure must have
    to honestly model the canonical decomposition quotient evaluations.

    CRITICAL FIX (from previous tautological version):
    - Old: μ_quotient didn't depend on w, so μ_quotient = μ_quotient was tautological
    - New: μ_quotient depends on witness family w, independence compares μ_quotient w vs μ_quotient w'
    -/
structure CanonicalQuotientMeasureInterface
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) where
  /-- The witness-parameterized canonical quotient measure.
      Paper-shaped construction: pushforward of independent canonical quotient
      randomizers for the first `d - 1` components, with the final component
      determined by the quotient identity and randomized witness values.

      Type signature: `(w : Fin M → Polynomial (ZMod p)) -> Measure (...)`
      OLD (tautological): didn't depend on w
      NEW (repaired): explicitly takes w as parameter -/
  μ_quotient :
    ∀ [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)],
    (w : Fin M → Polynomial (ZMod p)) →
    Measure (CanonicalQuotientSpace p e d_air qs.Q_D)
  /-- Witness-independence of canonical quotient evaluations (NON-TAUTOLOGICAL).
      States that any two witness families produce the same quotient measure.
      This is the key zero-knowledge property.

      OLD (tautological): μ_quotient = μ_quotient (no w binders did any work)
      NEW (repaired): μ_quotient w = μ_quotient w' (compares different witness inputs) -/
  h_quotient_witness_independent :
    ∀ [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)],
    ∀ (w w' : Fin M → Polynomial (ZMod p)),
    μ_quotient w = μ_quotient w'
  /-- The witness-parameterized joint canonical measure.
      This combines witness and canonical quotient evaluations honestly.
      NOTE: Not declared as an arbitrary product measure. The paper-shaped source is
      the product of witness randomizers and the explicit canonical quotient
      randomizers, followed by deterministic reconstruction.

      Type signature: `(w : Fin M → Polynomial (ZMod p)) -> Measure (...)`
```

```bash
sed -n '70,245p' ZkStarks/Prob/Canonical.lean
```

```output
    Inhabited (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
  ⟨fun _ => 0⟩

instance canonicalQuotientRandomizerSpaceFintype
    {d_air H_card : ℕ} :
    Fintype (CanonicalQuotientRandomizerSpace p e d_air H_card) := by
  unfold CanonicalQuotientRandomizerSpace
  infer_instance

instance canonicalQuotientSpaceMeasurableSpace
    {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D) :=
  ⊤

instance canonicalQuotientSpaceDiscrete
    {d_air : ℕ} {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (CanonicalQuotientSpace p e d_air Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Embed a base-field query into the canonical extension field. -/
def canonicalEmbedBaseToExtension (z : ZMod p) : GaloisField p e :=
  algebraMap (ZMod p) (GaloisField p e) z

/-- Evaluate canonical quotient randomizer components at the paper's base-domain queries. -/
def canonicalQuotientRandomizerEvaluationMap
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)} :
    CanonicalQuotientRandomizerSpace p e d_air H_card →
      CanonicalQuotientSpace p e d_air Q_D :=
  fun t i z =>
    let t_i : Polynomial (GaloisField p e) := (t i).1
    t_i.eval (canonicalEmbedBaseToExtension z.1)

/-- Counting law on the independent canonical quotient randomizers. -/
def canonicalQuotientRandomizerMeasure
    {d_air H_card : ℕ} :
    Measure (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
  Measure.count

/-- Normalized counting law on the independent canonical quotient randomizers. -/
def canonicalQuotientRandomizerProbabilityMeasure
    {d_air H_card : ℕ} :
    Measure (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
  let card := Fintype.card (CanonicalQuotientRandomizerSpace p e d_air H_card)
  (card : ENNReal)⁻¹ • Measure.count

lemma canonicalQuotientRandomizerProbabilityMeasure_isProbabilityMeasure
    {d_air H_card : ℕ} :
    IsProbabilityMeasure
      (canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card)) := by
  constructor
  rw [canonicalQuotientRandomizerProbabilityMeasure, Measure.smul_apply]
  have h_card_pos :
      0 < Fintype.card (CanonicalQuotientRandomizerSpace p e d_air H_card) :=
    Fintype.card_pos_iff.mpr inferInstance
  have h_card_ne_top :
      ((Fintype.card (CanonicalQuotientRandomizerSpace p e d_air H_card) : ℕ) :
          ENNReal) ≠ ⊤ := by
    simp
  simpa using ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.ne_of_gt h_card_pos) h_card_ne_top

/-- The normalized canonical quotient-randomizer law has total mass one. -/
lemma canonicalQuotientRandomizerProbabilityMeasure_univ
    {d_air H_card : ℕ} :
    canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) Set.univ = 1 := by
  haveI : IsProbabilityMeasure
      (canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card)) :=
    canonicalQuotientRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H_card)
  exact measure_univ

/-- Canonical quotient-evaluation law induced by the independent quotient randomizers. -/
def canonicalQuotientRandomizerEvaluationMeasure
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    Measure (CanonicalQuotientSpace p e d_air Q_D) :=
  Measure.map
    (canonicalQuotientRandomizerEvaluationMap
      (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D))
    (canonicalQuotientRandomizerMeasure (p := p) (e := e)
      (d_air := d_air) (H_card := H_card))

/-- Normalized canonical quotient-evaluation law induced by independent quotient
randomizers. -/
def canonicalQuotientRandomizerEvaluationProbabilityMeasure
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    Measure (CanonicalQuotientSpace p e d_air Q_D) :=
  Measure.map
    (canonicalQuotientRandomizerEvaluationMap
      (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D))
    (canonicalQuotientRandomizerProbabilityMeasure (p := p) (e := e)
      (d_air := d_air) (H_card := H_card))

lemma canonicalQuotientRandomizerEvaluationProbabilityMeasure_isProbabilityMeasure
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    IsProbabilityMeasure
      (canonicalQuotientRandomizerEvaluationProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)) := by
  haveI : IsProbabilityMeasure
      (canonicalQuotientRandomizerProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card)) :=
    canonicalQuotientRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H_card)
  exact Measure.isProbabilityMeasure_map AEMeasurable.of_discrete

/-- The normalized canonical quotient-evaluation law has total mass one. -/
lemma canonicalQuotientRandomizerEvaluationProbabilityMeasure_univ
    {d_air H_card : ℕ} {Q_D : Finset (ZMod p)}
    [MeasurableSpace (CanonicalQuotientSpace p e d_air Q_D)] :
    canonicalQuotientRandomizerEvaluationProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)
        Set.univ = 1 := by
  haveI : IsProbabilityMeasure
      (canonicalQuotientRandomizerEvaluationProbabilityMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)) :=
    canonicalQuotientRandomizerEvaluationProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H_card) (Q_D := Q_D)
  exact measure_univ

/-- Pair witness evaluations with canonical quotient evaluations into the enriched
canonical Layer 2 transcript type. -/
def canonicalPairToJoint
    {M d_air : ℕ} {Q_F : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)} :
    JointEvaluationSpace p e Q_F M × CanonicalQuotientSpace p e d_air Q_D →
      JointCanonicalSpace p e M d_air Q_F Q_D :=
  fun x =>
    { witness_evals := x.1
      quotient_evals := x.2 }

/-- Concrete paper-shaped canonical joint measure: witness randomizers and
canonical quotient randomizers are sampled independently, then paired into the
Layer 2 transcript. -/
def canonicalIndependentRandomizerJointMeasure
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)] :
    Measure (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D) :=
  Measure.map
    (canonicalPairToJoint (p := p) (e := e)
      (M := M) (d_air := d_air) (Q_F := qs.Q_F) (Q_D := qs.Q_D))
    ((jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg).prod
      (canonicalQuotientRandomizerEvaluationMeasure
        (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D)))

/-- Canonical joint measure with the quotient-randomizer side normalized.

The witness side intentionally remains the existing unnormalized
`jointRandomizedWitnessEvaluationMeasure`, so projection to the witness component
is exact rather than scaled. -/
def canonicalNormalizedQuotientJointMeasure
    {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)] :
    Measure (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D) :=
  Measure.map
    (canonicalPairToJoint (p := p) (e := e)
      (M := M) (d_air := d_air) (Q_F := qs.Q_F) (Q_D := qs.Q_D))
    ((jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg).prod
      (canonicalQuotientRandomizerEvaluationProbabilityMeasure
```

```bash
sed -n '401,681p' ZkStarks/Theorems/CanonicalZK.lean
```

```output
def canonicalLayerTwoHonestMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    Measure (CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D) :=
  -- The honest measure is given by the interface's joint measure with the actual witness
  q_interface.μ_joint w

/-- Conditional enriched simulator transcript measure (Layer 1+2).

    This measure represents the distribution of the full enriched Canonical transcript
    under simulator execution (using zero witnesses).

    **Construction:** Uses the interface-provided `μ_joint` field with zero witnesses.
    By witness-independence of the interface, this equals the honest measure.

    **Parameters:**
    - `q_interface`: The canonical quotient-measure interface providing `μ_joint`

    **Type:** `Measure (CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D)` -/
def canonicalLayerTwoSimulatorMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    Measure (CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D) :=
  -- The simulator uses zero witnesses; by witness-independence of the interface,
  -- this produces the same distribution as any other witness
  q_interface.μ_joint (fun _ => 0)

/-- Conditional strengthened Canonical ZK: Layer 1+2 if quotient interface is supplied.

    This structure packages the full zero-knowledge guarantee that would hold
    if a canonical quotient-measure implementation satisfying `CanonicalQuotientMeasureInterface`
    were available.

    **Fields:**
    - `h_witness_quotient_zk`: The lemma-layer result providing Layer 1+2 ZK
      (witness + canonical quotient evaluations are witness-independent)

    **Assumptions:**
    - `q_interface`: An implementation of `CanonicalQuotientMeasureInterface`
      providing `μ_quotient` and `μ_joint` with witness-independence proofs

    **What this proves:**
    Given a canonical quotient-measure implementation, the protocol transcript
    (witness evaluations + canonical quotient evaluations) reveals nothing about the
    underlying witness polynomials beyond what is already public.

    **Current status:**
    - Layer 1 (witness): PROVED via Lemma 1 (Extension field evaluation)
    - Layer 2 (canonical quotient): Depends on `q_interface` parameter
    - Layer 3 (FRI): deterministic maps from this Layer 1+2 transcript are
      handled by pushforward theorems below
    -/
structure CanonicalLayerTwoZK
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    -- Layer 2 interface: the conditional dependency
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] where
  /-- The full Layer 1+2 ZK result, obtained by applying the lemma-layer theorem
      with the supplied interface. This provides witness+canonical quotient ZK. -/
  h_witness_quotient_zk :
    CanonicalWitnessQuotientZK H hdeg M d_air n_F n_D qs h_bound q_interface

/-- Conditional strengthened theorem: Canonical with Layer 1+2 ZK (witness + quotient).

    This theorem shows exactly what the Canonical ZK guarantee strengthens to if a
    canonical quotient-measure implementation is supplied:
    - Base: witness evaluations are witness-independent (Layer 1, proved)
    - Strengthened: witness + canonical quotient evaluations both witness-independent (Layer 1+2)

    **Parameters:** Same as `canonical_protocol_zk`, plus:
    - `q_interface`: The canonical quotient-measure interface implementation (conditional dependency)

    **Returns:** `CanonicalLayerTwoZK` packaging the full Layer 1+2 ZK guarantee.

    **Usage:**
    Once `μ_quotient` and `μ_joint` are implemented in `Prob/`, construct a
    `CanonicalQuotientMeasureInterface` and apply this theorem to obtain the
    strengthened ZK guarantee.

    **Note:** This theorem does not weaken or fake the dependency. Layer 2
    properties genuinely require the interface implementation. -/
theorem canonical_layer_two_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    -- The conditional dependency: Layer 2 interface implementation
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound q_interface := by
  -- Proof: Apply the lemma-layer theorem with the supplied interface.
  -- The lemma-layer `canonical_witness_quotient_zk` proves Layer 1+2 ZK given the interface.
  constructor
  exact canonical_witness_quotient_zk p e H hdeg M d_air n_F n_D qs h_bound
    h_H_nonempty h_h_pos q_interface

/-- Conditional simulator correctness for enriched Layer 1+2 transcript.

    This theorem states that the conditional enriched honest and simulator measures
    are equal: `canonicalLayerTwoHonestMeasure qs w q_interface = canonicalLayerTwoSimulatorMeasure qs q_interface`.

    This is the explicit measure-equality form of zero-knowledge for the enriched
    witness+canonical quotient transcript model. It says the simulator (using zero witnesses)
    produces exactly the same enriched transcript distribution as honest execution.

    **Proof:** By witness-independence of the interface (`h_joint_witness_independent`):
    - Honest measure: `q_interface.μ_joint w` (witness family `w`)
    - Simulator measure: `q_interface.μ_joint (fun _ => 0)` (zero witnesses)
    - Interface guarantees: `μ_joint w = μ_joint w'` for any `w, w'`
    - Therefore: `μ_joint w = μ_joint (fun _ => 0)`

    **Parameters:**
    - `w`: The honest witness family
    - `q_interface`: The canonical quotient-measure interface (conditional dependency)

    **Statement:** Equality of explicit enriched measures on `CanonicalLayerTwoTranscript`.

    **Status:** PROVED from interface properties, contingent on interface implementation. -/
theorem canonical_layer_two_simulator_correct
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    -- The conditional dependency: Layer 2 interface implementation
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound) :
    -- Explicit simulator-correctness: enriched honest and simulator measures are equal
    canonicalLayerTwoHonestMeasure qs w h_bound q_interface = canonicalLayerTwoSimulatorMeasure qs h_bound q_interface := by
  -- Proof: By witness-independence of the interface's joint measure.
  -- The interface provides `h_joint_witness_independent`: ∀ w w', μ_joint w = μ_joint w'
  -- Apply with w and (fun _ => 0) to get μ_joint w = μ_joint (fun _ => 0)
  unfold canonicalLayerTwoHonestMeasure canonicalLayerTwoSimulatorMeasure
  -- Use the interface's joint witness-independence property
  exact q_interface.h_joint_witness_independent w (fun _ => 0)

/-- Canonical Layer 1+2 ZK instantiated with the concrete paper-shaped
independent quotient-randomizer law from `Prob/Canonical.lean`. -/
theorem canonical_randomizer_layer_two_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound
      (canonicalRandomizerQuotientMeasureInterface
        (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
        qs h_bound) :=
  canonical_layer_two_zk p e H hdeg M d_air (fun _ => 0) n_F n_D qs h_bound
    h_H_nonempty h_h_pos
    (canonicalRandomizerQuotientMeasureInterface
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound)

/-- Concrete simulator correctness for the canonical Layer 1+2 transcript
using the independent quotient-randomizer law from `Prob/Canonical.lean`. -/
theorem canonical_randomizer_layer_two_simulator_correct
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
    canonicalLayerTwoHonestMeasure qs w h_bound
        (canonicalRandomizerQuotientMeasureInterface
          (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
          qs h_bound) =
      canonicalLayerTwoSimulatorMeasure qs h_bound
        (canonicalRandomizerQuotientMeasureInterface
          (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
          qs h_bound) :=
  canonical_layer_two_simulator_correct p e H hdeg M d_air w n_F n_D qs h_bound
    (canonicalRandomizerQuotientMeasureInterface
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound)

/-- Deterministic FRI/batching maps preserve the modeled Layer 1+2 canonical ZK
distribution.

    This is the canonical counterpart of the paper's pushforward step: once the
    witness+quotient pre-FRI transcript has equal honest and simulator laws, any
    deterministic FRI transcript computed from it has equal honest and simulator laws. -/
theorem canonical_layer_two_deterministic_fri_simulator_correct
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    (q_interface : @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound)
    (FRITranscript : Type)
    [MeasurableSpace FRITranscript]
    (friMap : CanonicalLayerTwoTranscript p e M d_air qs.Q_F qs.Q_D → FRITranscript) :
    deterministicHonestTranscriptMeasure friMap
        (canonicalLayerTwoHonestMeasure qs w h_bound q_interface) =
      deterministicSimulatorTranscriptMeasure friMap
```

```bash
sed -n '976,1218p' ZkStarks/Theorems/CanonicalZK.lean | sed 's/```/~~~/g'
```

```output
structure CanonicalLayerTwoImplementation
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] where
  /-- The quotient interface implementation.
      Provides concrete `μ_quotient` and `μ_joint` with witness-independence proofs. -/
  h_interface :
    @CanonicalQuotientMeasureInterface p _ e _ H hdeg M d_air n_F n_D qs h_bound
  /-- The marginal compatibility proof.
      Shows that the joint measure projects correctly to the witness-only measure. -/
  h_marginal_compat :
    @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _ _ _ _ _ _ h_interface

/-- Structure: Complete ZK Results from Layer 2 Instantiation (Canonical).

    This structure packages **all theorem-layer ZK guarantees** that follow from
    supplying a complete Layer 2 implementation.

    **Fields:**
    - `h_layer_two_zk`: The enriched Layer 1+2 ZK structure
    - `h_conservative_ext`: The witness-only simulator-correctness theorem recovered
      from the enriched model by projection
    - `h_deterministic_layer_three_available`: documentation marker that
      deterministic Layer 3 maps are already handled by pushforward.

    **Note:** The `h_deterministic_layer_three_available` field is not a proof
    obligation. -/
structure CanonicalLayerTwoZKResults
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    -- Layer 1: Already proved
    (witness_only : CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound)
    -- Layer 2: Implementation supplied
    (layer_two_impl : CanonicalLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound) where
  /-- The enriched Layer 1+2 ZK result.
      Witness + canonical quotient evaluations are witness-independent. -/
  h_layer_two_zk :
    CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound layer_two_impl.h_interface
  /-- The conservative extension result.
      This is the witness-only simulator-correctness theorem recovered from the
      enriched model by projection. -/
  h_conservative_ext :
    ∀ (w : Fin M → Polynomial (ZMod p)),
      canonicalHonestWitnessMeasure qs w = canonicalSimulatorWitnessMeasure qs
  /-- **Deterministic Layer 3 Route (FRI / Batching)**

      The current formalization handles:
      - Layer 1 (witness evaluations): PROVED via corrected range-valued
        Lemma 1 (Extension field evaluation)
      - Layer 2 (canonical quotient evaluations): PROVED via the supplied implementation

      Deterministic transcript maps out of this Layer 1+2 law are handled by
      pushforward. This field is a documentation marker, not an extra proof
      obligation. -/
  h_deterministic_layer_three_available : Unit

/-- Theorem: Instantiate all Layer 1+2 ZK results from a complete implementation.

    This is the **canonical theorem-layer entry point** for `Prob/`
    canonical quotient-measure implementations.

    **Input:** A complete `CanonicalLayerTwoImplementation` providing:
    - Concrete `μ_quotient` and `μ_joint` measures
    - Proofs of `CanonicalQuotientMeasureInterface` obligations
    - Proofs of `CanonicalMarginalCompatibility`

    **Output:** A `CanonicalLayerTwoZKResults` structure containing:
    - Enriched Layer 1+2 ZK (`h_layer_two_zk`)
    - Conservative extension to witness-only (`h_conservative_ext`)
    - Explicit documentation that deterministic Layer 3 maps are available

    **Usage Pattern (Prob/ Code):**
    ~~~lean
    -- 1. Define concrete measures
    def my_μ_quotient := ...
    def my_μ_joint := ...

    -- 2. Prove interface obligations
    instance : CanonicalQuotientMeasureInterface ... where
      μ_quotient := my_μ_quotient
      μ_joint := my_μ_joint
      ...

    -- 3. Prove marginal compatibility
    instance : CanonicalMarginalCompatibility ... where
      h_marginal_compatible := ...

    -- 4. Construct implementation bundle
    def my_impl := CanonicalLayerTwoImplementation.mk (by infer_instance) (by infer_instance)

    -- 5. Get all theorem-layer results
    def my_zk := canonical_instantiate_layer_two (canonical_protocol_zk ...) my_impl
    ~~~

    **What is achieved:** Full Layer 1+2 ZK for witness + canonical quotient evaluations.

    **Layer 3 status:** deterministic FRI maps are handled by pushforward. -/
def canonical_instantiate_layer_two
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    -- Layer 1: Already proved witness-only ZK
    (witness_only : CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound)
    -- Layer 2: Implementation supplied
    (layer_two_impl : CanonicalLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound) :
    @CanonicalLayerTwoZKResults p _ e _ H hdeg M d_air n_F n_D qs h_bound
      _h_H_nonempty _h_h_pos
      _ _ _ _ _ _ witness_only layer_two_impl := by
  -- Construct Layer 2 ZK result from the interface
  have h_layer_two : CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound layer_two_impl.h_interface :=
    canonical_layer_two_zk p e H hdeg M d_air (fun _ => 0) n_F n_D qs h_bound
      _h_H_nonempty _h_h_pos layer_two_impl.h_interface
  have h_marginal :
      @CanonicalMarginalCompatibility p _ e _ H hdeg M d_air n_F n_D qs h_bound
        _ _ _ _ _ _ layer_two_impl.h_interface :=
    layer_two_impl.h_marginal_compat
  have h_conservative :
      ∀ (w : Fin M → Polynomial (ZMod p)),
        canonicalHonestWitnessMeasure qs w = canonicalSimulatorWitnessMeasure qs := by
    intro w
    calc
      canonicalHonestWitnessMeasure qs w
          = Measure.map projectCanonicalToWitness
              (canonicalLayerTwoHonestMeasure qs w h_bound layer_two_impl.h_interface) := by
              symm
              exact canonical_layer_two_honest_projection
                (w := w) (q_interface := layer_two_impl.h_interface) h_marginal
      _ = Measure.map projectCanonicalToWitness
            (canonicalLayerTwoSimulatorMeasure qs h_bound layer_two_impl.h_interface) := by
              rw [canonical_layer_two_simulator_correct p e H hdeg M d_air w n_F n_D qs h_bound
                layer_two_impl.h_interface]
      _ = canonicalSimulatorWitnessMeasure qs := by
              exact canonical_layer_two_simulator_projection
                (q_interface := layer_two_impl.h_interface) h_marginal
  -- Package all results
  exact {
    h_layer_two_zk := h_layer_two,
    h_conservative_ext := h_conservative,
    h_deterministic_layer_three_available := ()
  }

/-- Concrete canonical Layer 2 implementation using the normalized quotient-randomizer
law from `Prob/Canonical.lean`.

This is the conservative-extension-ready variant: the quotient side has total
mass `1`, so the witness marginal of the joint Layer 1+2 law is exactly the
existing witness-only law. -/
def canonical_normalized_randomizer_layer_two_implementation
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace
      (JointEvaluationSpace p e qs.Q_F M × CanonicalQuotientSpace p e d_air qs.Q_D)]
    [SFinite (canonicalQuotientRandomizerEvaluationProbabilityMeasure
      (p := p) (e := e) (d_air := d_air) (H_card := H.card) (Q_D := qs.Q_D))] :
    CanonicalLayerTwoImplementation H hdeg M d_air n_F n_D qs h_bound where
  h_interface :=
    canonicalNormalizedRandomizerQuotientMeasureInterface
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound
  h_marginal_compat :=
    canonicalNormalizedRandomizerMarginalCompatibility
      (p := p) (e := e) (H := H) (hdeg := hdeg) (M := M) (d_air := d_air)
      qs h_bound

/-- Instantiate all canonical Layer 1+2 theorem-layer results using the concrete
normalized quotient-randomizer implementation. -/
def canonical_instantiate_normalized_randomizer_layer_two
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {H : Finset (ZMod p)}
    {hdeg : ℕ}
    {M : ℕ}
    {d_air : ℕ}
    {n_F n_D : ℕ}
    {qs : QuerySet' p e H hdeg n_F n_D}
    {h_bound : e * n_F + n_D ≤ hdeg}
    {_h_H_nonempty : H.Nonempty}
    {_h_h_pos : hdeg > 0}
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [MeasurableSpace (CanonicalQuotientSpace p e d_air qs.Q_D)]
    [MeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace (JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
    [DiscreteMeasurableSpace
      (JointEvaluationSpace p e qs.Q_F M × CanonicalQuotientSpace p e d_air qs.Q_D)]
    [SFinite (canonicalQuotientRandomizerEvaluationProbabilityMeasure
```

## 7. Lagrange path: Lemma 5 and Theorem 8
The Lagrange module is large because it contains both selector algebra and the full Layer 1+2 transcript packaging. The important audit path is: selector/coset data, randomized quotient-component measures, source-translation/correction structures, full witness+quotient transcript projections, then `theorem8_lagrange_modeled_hvzk`.

```bash
rg -n '^(structure|def|theorem|lemma) ' ZkStarks/Lemmas/Lagrange.lean | sed -n '1,260p'
```

```output
58:structure LagrangeDecomposition
83:def vanishingPolynomial
89:lemma vanishingPolynomial_monic
98:lemma vanishingPolynomial_ne_zero
104:lemma vanishingPolynomial_eval_eq_zero_of_mem
112:lemma vanishingPolynomial_eval_ne_zero_of_not_mem
127:def selectorPolynomial
138:def lagrangeBasePaperSelectorFromCosets
151:lemma lagrangeBasePaperSelectorFromCosets_eval_eq_zero_of_mem_other
173:lemma lagrangeBasePaperSelectorFromCosets_eval_ne_zero_of_mem_self
198:def lagrangeBaseSelectorNormalizationDenominator
209:def lagrangeBaseSelectorNormalizationConstantAt
218:lemma lagrangeBaseSelectorNormalizationDenominator_ne_zero_of_mem
238:lemma lagrangeBasePaperSelectorFromCosets_eval_eq_one_at_normalization_point
263:lemma lagrangeBasePaperSelectorFromCosets_eval_eq_one_of_constant_eq_normalization
291:lemma lagrangeBasePaperSelectorFromCosets_eval_eq_one_of_denominator_constant
320:lemma lagrangeBasePaperSelectorFromCosets_normalized_of_denominator_constant
350:structure LagrangePaperSelectorNormalizationData
375:lemma LagrangePaperSelectorNormalizationData.selector_normalized
398:structure LagrangePaperCosetSelectorData
417:def LagrangePaperCosetSelectorData.ofNormalizationData
440:def LagrangeDecomposition.ofBaseProductSelectors
477:lemma lagrangeBaseSelectorDecomposition_eval_of_mem_coset
520:lemma lagrangeBaseProductSelectorDecomposition_eval_of_mem_coset
547:def lagrangeCosetUnion
553:def lagrangeCosetUnionImage
562:lemma mem_lagrangeCosetUnion.mp
575:lemma mem_lagrangeCosetUnion.mpr
594:lemma lagrangeBaseProductSelectorDecomposition_eq_of_degrees_lt
647:structure RandomizedLagrangeComponents
696:def lagrangeRandomizedComponentFormula
723:def randomizedLagrangeComponentsOfFormula
754:def paperRandomizedLagrangeComponents
769:def LagrangeQuotientEvaluationSpace
789:def lagrangeSelectorRandomizedQuotientEvaluationMap
816:def lagrangeSelectorRandomizedQuotientEvaluationMeasure
837:def lagrangeSelectorRandomizerProbabilityMeasure
844:lemma lagrangeSelectorRandomizerProbabilityMeasure_isProbabilityMeasure
862:lemma lagrangeSelectorRandomizerProbabilityMeasure_univ
877:def lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
894:lemma lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_isProbabilityMeasure
915:lemma lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_univ
943:def polynomialsDegreeLtTranslation
958:def lagrangeSelectorRandomizerSourceTranslation
976:lemma lagrangeSelectorRandomizerProbabilityMeasure_map_equiv
997:theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_source_equiv
1070:structure LagrangeSelectorSourceTranslation
1097:structure LagrangeSelectorSourceShift
1120:lemma sum_ite_add_dependent
1151:structure LagrangeSelectorComponentAbsorption
1196:structure LagrangeSelectorPolynomialCorrections
1233:def lagrangeLiftedVanishing
1241:lemma lagrangeLiftedVanishing_ne_zero_of_ne_zero
1252:def lagrangeSelectorWeightedCorrectionSum
1267:def lagrangeLiftedCorrection
1277:def lagrangeFinalIndex
1283:lemma lagrangeFinalIndex_not_lt_pred
1292:lemma fin_eq_of_not_lt_pred
1305:lemma fin_lt_pred_of_ne_final
1314:lemma sum_fin_eq_final_add_guarded
1343:def lagrangeSelectorDecompositionPolynomial
1358:structure LagrangeSelectorCancellationCorrections
1399:structure LagrangePaperSelectorIdentities
1420:def lagrangePaperSelectorFromVanishing
1432:def lagrangePaperSelectorFromCosets
1444:lemma lagrangeBasePaperSelectorFromCosets_map
1464:lemma lagrangePaperSelectorFromVanishing_ne_zero
1489:lemma lagrangePaperSelectorConstant_ne_zero_of_normalized_at
1515:theorem lagrangePaperSelectorIdentities_of_product_formula
1611:theorem lagrangePaperSelectorIdentities_of_product_formula_factorwise
1641:theorem lagrangePaperSelectorIdentities_of_coset_vanishing
1671:theorem lagrangePaperSelectorIdentities_of_components_coset_vanishing
1697:theorem lagrangePaperSelectorIdentities_of_components_coset_vanishing_normalized
1739:structure LagrangePaperDecompositionData
1769:def LagrangePaperDecompositionData.selectors
1778:def LagrangePaperDecompositionData.toRandomizedComponents
1789:theorem LagrangePaperDecompositionData.selectorIdentities
1811:def LagrangePaperDecompositionData.ofLagrangeDecomposition
1864:def LagrangePaperDecompositionData.ofLagrangeDecompositionBaseSelectors
1897:def LagrangePaperDecompositionData.ofBaseProductSelectors
1958:def LagrangePaperDecompositionData.ofBaseProductSelectorsOfDegrees
2004:structure LagrangePaperCosetDecompositionFacts
2038:def LagrangePaperCosetDecompositionFacts.toDecompositionData
2058:def LagrangePaperCosetDecompositionFacts.ofNormalizationData
2096:def LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
2133:structure LagrangePaperQuotientDecompositionFacts
2159:lemma LagrangePaperQuotientDecompositionFacts.component_agree
2188:def LagrangePaperQuotientDecompositionFacts.toCosetDecompositionFacts
2209:def LagrangePaperQuotientDecompositionFacts.toDecompositionData
2232:structure LagrangeSelectorFirstCorrections
2253:def RandomizedLagrangeComponents.toFirstCorrections
2269:lemma RandomizedLagrangeComponents.h_final_poly_weighted
2294:lemma LagrangeSelectorFirstCorrections.h_first_poly
2317:structure LagrangeSelectorFinalIsolation
2346:def LagrangeSelectorFirstCorrections.toFinalIsolation
2380:def LagrangeSelectorFirstCorrections.toFinalIsolationOfDecomposition
2455:lemma lagrange_selector_isolated_sum_eq_weighted_sum
2517:theorem RandomizedLagrangeComponents.decomposition_preserved
2586:def LagrangeSelectorFinalIsolation.toCancellationCorrections
2623:def LagrangeSelectorCancellationCorrections.toPolynomialCorrections
2652:def LagrangeSelectorFirstCorrections.toPolynomialCorrections
2686:def LagrangeSelectorFirstCorrections.toPolynomialCorrectionsOfDecomposition
2716:def RandomizedLagrangeComponents.toPolynomialCorrectionsOfDecomposition
2737:def LagrangeSelectorPolynomialCorrections.toComponentAbsorption
2786:def LagrangeSelectorComponentAbsorption.toSourceShift
2817:def LagrangeSelectorSourceShift.toTranslation
2836:theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_translation
2864:theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_shift
2896:theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_component_absorption
2923:theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_polynomial_corrections
2959:def lagrangeHonestWitnessMeasure
2973:def lagrangeSimulatorWitnessMeasure
2984:def lagrangeHonestWitnessProbabilityMeasure
2996:def lagrangeSimulatorWitnessProbabilityMeasure
3017:def lagrangeLayerTwoProbabilityMeasure
3045:theorem lagrangeLayerTwoProbabilityMeasure_eq_of_selector_translation
3100:theorem lagrangeLayerTwoProbabilityMeasure_eq_of_component_absorption
3140:theorem lagrangeLayerTwoProbabilityMeasure_eq_of_polynomial_corrections
3182:theorem lagrangeLayerTwoProbabilityMeasure_eq_of_first_corrections
3239:theorem lagrangeLayerTwoProbabilityMeasure_eq_of_decomposition
3291:theorem lagrangeLayerTwoProbabilityMeasure_eq_of_randomized_components
3344:structure LagrangeFullLayerTwoTranscript
3383:structure LagrangeFullLayerTwoPolynomialSource
3402:def lagrangeBaseQueryPoint
3408:def lagrangeFullWitnessQuerySet
3418:def lagrangeFullQuotientQuerySet
3428:lemma lagrangeFullWitnessQuerySet_card_le
3459:lemma lagrangeFullQuotientQuerySet_card_le
3477:lemma lagrangeFullWitnessQuerySet_card_le_counts
3493:lemma lagrangeFullWitnessQuerySet_masking_budget_of_counts
3510:lemma lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
3542:lemma lagrangeBaseQueryPoint_disjoint_from_trace_image
3560:lemma lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
3578:lemma lagrange_mem_galoisClosure_of_mem
3587:lemma lagrange_mem_galoisClosure_of_subset
3602:structure LagrangeFullWitnessTranscript
3634:structure LagrangeFullWitnessQueryEmbedding
3649:def lagrangeFullWitnessQueryEmbeddingOfQuerySet
3679:def projectJointEvaluationToLagrangeFullWitness
3695:def lagrangeFullWitnessPolynomialSourceMap
3705:def projectLagrangeFullTranscriptToWitness
3717:structure LagrangeFullQuotientTranscript
3746:structure LagrangeFullQuotientQueryEmbedding
3758:def lagrangeFullQuotientQueryEmbeddingOfQuerySet
3773:def projectLagrangeQuotientEvaluationToFullQuotient
3785:def lagrangeFullQuotientPolynomialSourceMap
3793:def projectLagrangeFullTranscriptToQuotient
3806:def assembleLagrangeFullLayerTwoTranscript
3829:def lagrangeFullLayerTwoTranscriptMap
3855:theorem project_lagrangeFullLayerTwoTranscriptMap_toWitness
3877:theorem project_lagrangeFullLayerTwoTranscriptMap_toQuotient
3899:theorem lagrangeFullWitnessProjectionMeasure_eq_of_joint_eq
3918:theorem lagrangeFullWitnessProjectionProbabilityMeasure_witness_independent_of_card_mul_le
3949:theorem lagrangeFullQuotientProjectionMeasure_eq_of_quotient_eq
3968:theorem lagrangeFullQuotientProjectionProbabilityMeasure_eq_of_randomized_components
4018:theorem lagrangeFullLayerTwoProjectedProbabilityMeasure_eq_of_randomized_components
4095:def lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure
4127:def lagrangeFullLayerTwoHonestProjectedProbabilityMeasure
4158:theorem lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct
4199:def lagrangeFullLayerTwoTranscriptMeasure
4213:theorem lagrangeFullLayerTwoTranscriptMeasure_eq_of_source_eq
4232:def lagrangeDeepLayerTwoPolynomialTranscriptMap
4244:def projectLagrangeFullTranscriptToDeepLayerTwo
4254:theorem project_lagrangeFullLayerTwoTranscriptMap
4273:theorem map_project_lagrangeFullLayerTwoTranscriptMeasure
4298:theorem lagrangeFullTranscriptMeasure_eq_of_source_eq
4313:theorem lagrangeDeepLayerTwoProjectionMeasure_eq_of_full_eq
4333:structure LagrangeEvaluationIndependent
4366:theorem lagrange_evaluation_independent
4431:structure LagrangeProtocolZK
4481:structure LagrangeFullProtocolZK
4541:theorem lagrange_protocol_zk
4585:theorem lagrange_full_protocol_zk
4637:theorem lagrange_full_protocol_zk_of_query_sets
4687:theorem lagrange_full_protocol_zk_of_query_count_budget
4740:theorem lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts
4799:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace
4855:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_cosets
4918:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula
4985:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula_normalized
5066:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
5113:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_facts
5170:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_selector_data
5253:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts
5309:theorem is the short, paper-facing name for
5311:theorem theorem8_lagrange_modeled_hvzk
5369:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_lagrange_decomposition
5443:theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_base_lagrange_decomposition
```

```bash
sed -n '50,225p' ZkStarks/Lemmas/Lagrange.lean
```

```output

    The decomposition is unique and satisfies:
    - Selector L_{H_i}(X) = 1 on coset H_i
    - Selector L_{H_i}(X) = 0 on all other cosets H_j (j ≠ i)
    - q(X) = Σ_i L_{H_i}(X) · q_i(X)

    This is more flexible than FFT or canonical decomposition because
    the evaluation domain H̄ need not be a group coset. -/
structure LagrangeDecomposition
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (d : ℕ)
    (q : Polynomial (GaloisField p e)) where
  /-- Number of components equals number of cosets -/
  component_count : ℕ
  /-- The disjoint cosets H_i forming the evaluation domain H̄ -/
  cosets : Fin d → Finset (ZMod p)
  /-- Selector polynomials L_{H_i}(X) -/
  selectors : Fin d → Polynomial (ZMod p)
  /-- Component polynomials q_i(X) -/
  components : Fin d → Polynomial (GaloisField p e)
  /-- Decomposition formula: q(X) = Σ_i L_{H_i}(X) · q_i(X) -/
  h_decomposition : q = ∑ i : Fin d, (selectors i).map (algebraMap (ZMod p) (GaloisField p e)) * (components i)
  /-- Selector normalization: L_{H_i}(x) = 1 for x ∈ H_i -/
  h_selector_normalized : ∀ i : Fin d, ∀ x ∈ cosets i, (selectors i).eval x = 1
  /-- Selector vanishing: L_{H_i}(x) = 0 for x ∈ H_j, j ≠ i -/
  h_selector_vanishing : ∀ i : Fin d, ∀ j : Fin d, j ≠ i → ∀ x ∈ cosets j, (selectors i).eval x = 0
  /-- Cosets are disjoint: H_i ∩ H_j = ∅ for i ≠ j -/
  h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j)

end LagrangeDecompositionDef

/-- Vanishing polynomial for a coset: v_H(X) = ∏_{h ∈ H} (X - h) -/
def vanishingPolynomial
    (p : ℕ) [Fact p.Prime]
    (H : Finset (ZMod p)) : Polynomial (ZMod p) :=
  Finset.prod H (fun h => Polynomial.X - Polynomial.C h)

/-- The coset vanishing polynomial used in Lemma 5 / Theorem 8 is monic. -/
lemma vanishingPolynomial_monic
    (H : Finset (ZMod p)) :
    (vanishingPolynomial p H).Monic := by
  rw [vanishingPolynomial]
  exact Polynomial.monic_prod_of_monic H
    (fun h => Polynomial.X - Polynomial.C h)
    (fun h _ => Polynomial.monic_X_sub_C h)

/-- The coset vanishing polynomial used in Lemma 5 / Theorem 8 is nonzero. -/
lemma vanishingPolynomial_ne_zero
    (H : Finset (ZMod p)) :
    vanishingPolynomial p H ≠ 0 :=
  (vanishingPolynomial_monic (p := p) H).ne_zero

/-- The coset vanishing polynomial vanishes at every point of its coset. -/
lemma vanishingPolynomial_eval_eq_zero_of_mem
    (H : Finset (ZMod p)) {x : ZMod p}
    (hx : x ∈ H) :
    (vanishingPolynomial p H).eval x = 0 := by
  rw [vanishingPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

/-- The coset vanishing polynomial is nonzero away from its coset. -/
lemma vanishingPolynomial_eval_ne_zero_of_not_mem
    (H : Finset (ZMod p)) {x : ZMod p}
    (hx : x ∉ H) :
    (vanishingPolynomial p H).eval x ≠ 0 := by
  rw [vanishingPolynomial, Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun y hy => by
    have hxy : x ≠ y := by
      intro hxy
      exact hx (by simpa [hxy] using hy)
    simpa using sub_ne_zero.mpr hxy)

/-- Selector polynomial construction: L_{H_i}(X) = c_i · ∏_{j≠i} v_{H_j}(X)
    where v_{H_j} is the vanishing polynomial of coset H_j.

    The constant c_i is chosen so that L_{H_i}(X) = 1 for X ∈ H_i. -/
def selectorPolynomial
    (p : ℕ) [Fact p.Prime]
    (d : ℕ)
    (cosets : Fin d → Finset (ZMod p))
    (i : Fin d) : Polynomial (ZMod p) :=
  -- Product of vanishing polynomials for all cosets except H_i
  Finset.prod ((Finset.univ : Finset (Fin d)).erase i)
    (fun j => vanishingPolynomial p (cosets j))

/-- Base-field product-form Lagrange selectors from Lemma 5 / Theorem 8:
`L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
def lagrangeBasePaperSelectorFromCosets
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d) : Polynomial (ZMod p) :=
  Polynomial.C (selector_constants i) *
    ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
      vanishingPolynomial p (cosets j)

/-- Paper product-form selectors vanish on every other coset.

This discharges the selector-vanishing part of `LagrangeDecomposition` directly
from the formula `L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
lemma lagrangeBasePaperSelectorFromCosets_eval_eq_zero_of_mem_other
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i j : Fin d)
    (hji : j ≠ i)
    {x : ZMod p}
    (hx : x ∈ cosets j) :
    (lagrangeBasePaperSelectorFromCosets
      (p := p) cosets selector_constants i).eval x = 0 := by
  have hj_mem : j ∈ (Finset.univ : Finset (Fin d)).erase i := by
    simp [hji]
  have h_factor :
      (vanishingPolynomial p (cosets j)).eval x = 0 :=
    vanishingPolynomial_eval_eq_zero_of_mem (p := p) (cosets j) hx
  rw [lagrangeBasePaperSelectorFromCosets, Polynomial.eval_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hj_mem h_factor

/-- For disjoint cosets, a product-form selector with nonzero constant is
nonzero at every point of its own coset. -/
lemma lagrangeBasePaperSelectorFromCosets_eval_ne_zero_of_mem_self
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (i : Fin d)
    (h_constant_ne_zero : selector_constants i ≠ 0)
    {x : ZMod p}
    (hx : x ∈ cosets i) :
    (lagrangeBasePaperSelectorFromCosets
      (p := p) cosets selector_constants i).eval x ≠ 0 := by
  rw [lagrangeBasePaperSelectorFromCosets, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod]
  refine mul_ne_zero h_constant_ne_zero ?_
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hx_not_mem : x ∉ cosets j := by
      intro hxj
      exact (Finset.disjoint_left.mp
        (h_cosets_disjoint i j hji.symm)) hx hxj
    exact vanishingPolynomial_eval_ne_zero_of_not_mem
      (p := p) (cosets j) hx_not_mem)

/-- The paper's normalization denominator for the selector of coset `H_i` at a
chosen representative `x ∈ H_i`. -/
def lagrangeBaseSelectorNormalizationDenominator
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (i : Fin d)
    (x : ZMod p) : ZMod p :=
  ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
    (vanishingPolynomial p (cosets j)).eval x

/-- The paper normalization constant `c_i`, chosen as the inverse of the
product of the other coset vanishing polynomials at a representative of
`H_i`. -/
def lagrangeBaseSelectorNormalizationConstantAt
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (i : Fin d)
    (x : ZMod p) : ZMod p :=
  (lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x)⁻¹

/-- The normalization denominator is nonzero at an own-coset point when the
cosets are pairwise disjoint. -/
lemma lagrangeBaseSelectorNormalizationDenominator_ne_zero_of_mem
    {d : ℕ}
    (cosets : Fin d → Finset (ZMod p))
    (h_cosets_disjoint : ∀ i j : Fin d, i ≠ j → Disjoint (cosets i) (cosets j))
    (i : Fin d)
    {x : ZMod p}
    (hx : x ∈ cosets i) :
    lagrangeBaseSelectorNormalizationDenominator (p := p) cosets i x ≠ 0 := by
```

```bash
sed -n '647,1030p' ZkStarks/Lemmas/Lagrange.lean
```

```output
structure RandomizedLagrangeComponents
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (d : ℕ) where
  /-- Original Lagrange components q_i(X) -/
  original_components : Fin d → Polynomial (GaloisField p e)
  /-- Randomizers t_i(X) for i = 1,...,d-1 (uniform polynomials of degree < hdeg) -/
  randomizers : Fin (d - 1) → Polynomial (ZMod p)
  /-- Randomized components hat_q_i(X) -/
  randomized_components : Fin d → Polynomial (GaloisField p e)
  /-- Vanishing polynomials v_{H_i}(X) for each coset -/
  vanishing_polys : Fin d → Polynomial (ZMod p)
  /-- Constants c_i for the selector polynomials -/
  selector_constants : Fin d → ZMod p
  /-- First d-1 components: hat_q_i = q_i + v_{H_i} · t_i
      For i < d-1, the component is randomized with t_i -/
  h_randomization_first : ∀ i : Fin d, (h_i : i.val < d - 1) →
    randomized_components i =
      original_components i +
      (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
      (randomizers ⟨i.val, h_i⟩).map
        (algebraMap (ZMod p) (GaloisField p e))
  /-- Last component: hat_q_d = q_d - v_{H_d} · Σ c_d^{-1}·c_i·t_i
      The last component absorbs all randomization to preserve the sum.
      The randomizers are polynomials in (ZMod p)[X] and the selector constants
      are scaled via the algebra map to match the polynomial structure. -/
  h_randomization_last :
    ∀ (last_idx : Fin d), last_idx.val = d - 1 →
    randomized_components last_idx =
      original_components last_idx -
      (vanishing_polys last_idx).map (algebraMap (ZMod p) (GaloisField p e)) *
      (∑ i : Fin d, if h : i.val < d - 1 then
        ((selector_constants last_idx)⁻¹ * selector_constants i) •
          ((randomizers ⟨i.val, h⟩).map
            (algebraMap (ZMod p) (GaloisField p e)))
      else 0)
  /-- Degree bound for randomizers: deg(t_i) < hdeg -/
  h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg

/-- The randomized Lagrange component formula from Lemma 5 / Theorem 8.

This is Equation `e:zk:quotients:lagrange` as a function:
- for `i < d - 1`, `q̂_i = q_i + v_{H_i} · t_i`;
- for the absorbing final component, `q̂_i = q_i - v_{H_i} · Σ_j c_i⁻¹ c_j t_j`.

The definition is intentionally generic in the vanishing polynomials and
normalization constants; paper-shaped wrappers below specialize
`vanishing_polys` to actual coset vanishing polynomials. -/
def lagrangeRandomizedComponentFormula
    {d : ℕ}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (i : Fin d) : Polynomial (GaloisField p e) :=
  if h_i : i.val < d - 1 then
    original_components i +
      (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
        (randomizers ⟨i.val, h_i⟩).map
          (algebraMap (ZMod p) (GaloisField p e))
  else
    original_components i -
      (vanishing_polys i).map (algebraMap (ZMod p) (GaloisField p e)) *
        (∑ j : Fin d, if h_j : j.val < d - 1 then
          ((selector_constants i)⁻¹ * selector_constants j) •
            ((randomizers ⟨j.val, h_j⟩).map
              (algebraMap (ZMod p) (GaloisField p e)))
        else 0)

/-- Build `RandomizedLagrangeComponents` from the paper randomization formula.

This removes a manual packaging obligation from Theorem 8 callers: they supply
the original components, first `d - 1` randomizers, vanishing polynomials,
normalization constants, and randomizer degree bounds; the randomized component
family and both formula proofs are generated definitionally. -/
def randomizedLagrangeComponentsOfFormula
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg) :
    RandomizedLagrangeComponents p e H hdeg d where
  original_components := original_components
  randomizers := randomizers
  randomized_components :=
    lagrangeRandomizedComponentFormula
      (p := p) (e := e)
      original_components randomizers vanishing_polys selector_constants
  vanishing_polys := vanishing_polys
  selector_constants := selector_constants
  h_randomization_first := by
    intro i h_i
    simp [lagrangeRandomizedComponentFormula, h_i]
  h_randomization_last := by
    intro last_idx h_last
    have h_not_first : ¬ last_idx.val < d - 1 := by
      omega
    simp [lagrangeRandomizedComponentFormula, h_not_first]
  h_randomizer_degree := h_randomizer_degree

/-- Paper-shaped `RandomizedLagrangeComponents` built from actual coset
vanishing polynomials.

This specializes `randomizedLagrangeComponentsOfFormula` to
`v_{H_i}(X) = ∏_{h ∈ H_i} (X - h)`, matching Lemma 5 / Theorem 8. -/
def paperRandomizedLagrangeComponents
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg) :
    RandomizedLagrangeComponents p e H hdeg d :=
  randomizedLagrangeComponentsOfFormula
    (p := p) (e := e) (H := H) (hdeg := hdeg)
    original_components randomizers
    (fun i => vanishingPolynomial p (cosets i))
    selector_constants h_randomizer_degree

/-- Evaluation-space type for randomized Lagrange quotient components on a query set. -/
def LagrangeQuotientEvaluationSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d : ℕ) (Q : Finset (GaloisField p e)) : Type :=
  Fin d → Q → GaloisField p e

noncomputable instance lagrangeQuotientEvaluationSpaceMeasurableSpace
    {d : ℕ} {Q : Finset (GaloisField p e)} :
    MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q) :=
  ⊤

noncomputable instance lagrangeQuotientEvaluationSpaceDiscreteMeasurableSpace
    {d : ℕ} {Q : Finset (GaloisField p e)} :
    DiscreteMeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Evaluate the paper's Lagrange selector-randomized quotient components.

For `i < d - 1`, the component is `q_i + v_{H_i} t_i`; the last component
absorbs the selector-weighted sum of the same randomizers. This is the concrete
map whose pushforward should become the Lagrange quotient transcript law. -/
def lagrangeSelectorRandomizedQuotientEvaluationMap
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (randomizers : Fin (d - 1) → PolynomialsDegreeLt p hdeg) :
    LagrangeQuotientEvaluationSpace p e d Q :=
  fun i z =>
    let v_i := (vanishing_polys i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) z.1
    if h : i.val < d - 1 then
      (original_components i).eval z.1 + v_i *
        (randomizers ⟨i.val, h⟩).val.eval₂
          (algebraMap (ZMod p) (GaloisField p e)) z.1
    else
      (original_components i).eval z.1 - v_i *
        (∑ j : Fin d, if h : j.val < d - 1 then
          algebraMap (ZMod p) (GaloisField p e)
            ((selector_constants i)⁻¹ * selector_constants j) *
            (randomizers ⟨j.val, h⟩).val.eval₂
              (algebraMap (ZMod p) (GaloisField p e)) z.1
        else 0)

/-- Counting pushforward law for the selector-randomized Lagrange quotient
evaluations. This is a concrete transcript measure; proving it independent of
the original components requires the paper's selector-randomization uniformity
argument. -/
def lagrangeSelectorRandomizedQuotientEvaluationMeasure
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    Measure (LagrangeQuotientEvaluationSpace p e d Q) :=
  Measure.map
    (lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants)
    (Measure.pi (fun _ : Fin (d - 1) => uniformPolynomialMeasure p hdeg))

/-- Normalized source law for the Lagrange selector randomizers.

This is the probability version of sampling all selector randomizer polynomials
uniformly from `(F_p[X]^{< hdeg})^(d-1)`, matching the paper's convention
that the final component absorbs the selector-weighted sum. -/
def lagrangeSelectorRandomizerProbabilityMeasure
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)] :
    Measure (Fin (d - 1) → PolynomialsDegreeLt p hdeg) :=
  let card := Fintype.card (Fin (d - 1) → PolynomialsDegreeLt p hdeg)
  (card : ENNReal)⁻¹ • Measure.count

lemma lagrangeSelectorRandomizerProbabilityMeasure_isProbabilityMeasure
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)] :
    IsProbabilityMeasure
      (lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (hdeg := hdeg) (d := d)) := by
  constructor
  rw [lagrangeSelectorRandomizerProbabilityMeasure, Measure.smul_apply]
  have h_card_pos :
      0 < Fintype.card (Fin (d - 1) → PolynomialsDegreeLt p hdeg) :=
    Fintype.card_pos_iff.mpr inferInstance
  have h_card_ne_top :
      ((Fintype.card (Fin (d - 1) → PolynomialsDegreeLt p hdeg) : ℕ) : ENNReal) ≠ ⊤ := by
    simp
  simpa using ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.ne_of_gt h_card_pos) h_card_ne_top

/-- The normalized source law for Lagrange selector randomizers has total mass one. -/
lemma lagrangeSelectorRandomizerProbabilityMeasure_univ
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)] :
    lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (hdeg := hdeg) (d := d) Set.univ = 1 := by
  haveI : IsProbabilityMeasure
      (lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (hdeg := hdeg) (d := d)) :=
    lagrangeSelectorRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (hdeg := hdeg) (d := d)
  exact measure_univ

/-- Probability pushforward law for selector-randomized Lagrange quotient
evaluations. This normalizes the randomizer source while preserving the same
deterministic selector-randomization map. -/
def lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    Measure (LagrangeQuotientEvaluationSpace p e d Q) :=
  Measure.map
    (lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants)
    (lagrangeSelectorRandomizerProbabilityMeasure
      (p := p) (hdeg := hdeg) (d := d))

lemma lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_isProbabilityMeasure
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    IsProbabilityMeasure
      (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants) := by
  haveI : IsProbabilityMeasure
      (lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (hdeg := hdeg) (d := d)) :=
    lagrangeSelectorRandomizerProbabilityMeasure_isProbabilityMeasure
      (p := p) (hdeg := hdeg) (d := d)
  exact Measure.isProbabilityMeasure_map AEMeasurable.of_discrete

/-- The normalized Lagrange quotient-evaluation law has total mass one. -/
lemma lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_univ
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components : Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)] :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants Set.univ = 1 := by
  haveI : IsProbabilityMeasure
      (lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants) :=
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_isProbabilityMeasure
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants
  exact measure_univ

/-- Translation equivalence on bounded-degree polynomials.

This is the local algebraic primitive needed for the selector-randomization
part of Lemma 5 / Theorem 8: once a component difference is represented by a
bounded-degree correction polynomial, the selector randomizer source can be
translated by that correction without changing the normalized uniform source
law. -/
def polynomialsDegreeLtTranslation
    {hdeg : ℕ}
    (delta : PolynomialsDegreeLt p hdeg) :
    PolynomialsDegreeLt p hdeg ≃ PolynomialsDegreeLt p hdeg where
  toFun r := PolynomialsDegreeLt.add r delta
  invFun r := PolynomialsDegreeLt.sub r delta
  left_inv r := by
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]
  right_inv r := by
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]

/-- Pointwise translation equivalence on the paper's `d - 1`
selector-randomizer source. -/
def lagrangeSelectorRandomizerSourceTranslation
    {hdeg d : ℕ}
    (delta : Fin (d - 1) → PolynomialsDegreeLt p hdeg) :
    (Fin (d - 1) → PolynomialsDegreeLt p hdeg) ≃
      (Fin (d - 1) → PolynomialsDegreeLt p hdeg) where
  toFun r := fun i => PolynomialsDegreeLt.add (r i) (delta i)
  invFun r := fun i => PolynomialsDegreeLt.sub (r i) (delta i)
  left_inv r := by
    funext i
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]
  right_inv r := by
    funext i
    apply Subtype.ext
    simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]

/-- The normalized selector-randomizer source law is invariant under any
equivalence of the finite randomizer space. -/
lemma lagrangeSelectorRandomizerProbabilityMeasure_map_equiv
    {hdeg d : ℕ}
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    (T : (Fin (d - 1) → PolynomialsDegreeLt p hdeg) ≃
      (Fin (d - 1) → PolynomialsDegreeLt p hdeg)) :
    Measure.map T
        (lagrangeSelectorRandomizerProbabilityMeasure
          (p := p) (hdeg := hdeg) (d := d)) =
      lagrangeSelectorRandomizerProbabilityMeasure
        (p := p) (hdeg := hdeg) (d := d) := by
  rw [lagrangeSelectorRandomizerProbabilityMeasure, Measure.map_smul]
  rw [map_count_eq_of_equiv T]

/-- Measure-level selector-randomization criterion.

If changing the original Lagrange quotient components can be absorbed by a
bijection of the selector-randomizer source, then the normalized quotient
evaluation transcript law is unchanged. The remaining paper-specific selector
uniformity proof must construct such a source translation from the selector
polynomial identities and the query/degree bounds. -/
theorem lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure_eq_of_source_equiv
    {hdeg d : ℕ}
    {Q : Finset (GaloisField p e)}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (selector_constants : Fin d → ZMod p)
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q)]
    (T : (Fin (d - 1) → PolynomialsDegreeLt p hdeg) ≃
      (Fin (d - 1) → PolynomialsDegreeLt p hdeg))
    (hT : ∀ r,
      lagrangeSelectorRandomizedQuotientEvaluationMap
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
          original_components vanishing_polys selector_constants r =
        lagrangeSelectorRandomizedQuotientEvaluationMap
          (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
          original_components' vanishing_polys selector_constants (T r)) :
    lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components vanishing_polys selector_constants =
      lagrangeSelectorRandomizedQuotientEvaluationProbabilityMeasure
        (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
        original_components' vanishing_polys selector_constants := by
  let f :=
    lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components vanishing_polys selector_constants
  let g :=
    lagrangeSelectorRandomizedQuotientEvaluationMap
      (p := p) (e := e) (hdeg := hdeg) (d := d) (Q := Q)
      original_components' vanishing_polys selector_constants
  have hf : f = fun r => g (T r) := by
```

```bash
sed -n '2133,2425p' ZkStarks/Lemmas/Lagrange.lean
```

```output
structure LagrangePaperQuotientDecompositionFacts
    {d : ℕ}
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p) where
  /-- The paper-level coset/selector assumptions. -/
  selectorData :
    LagrangePaperCosetSelectorData
      (p := p) cosets selector_constants
  /-- The paper's Lagrange decomposition identity
  `q = Σᵢ (cᵢ · ∏_{j≠i} v_{Hⱼ}) · qᵢ`. -/
  h_decomposition :
    q = ∑ i : Fin d,
      (lagrangeBasePaperSelectorFromCosets
        (p := p) cosets selector_constants i).map
          (algebraMap (ZMod p) (GaloisField p e)) *
        components i
  /-- The quotient polynomial has degree below the embedded coset-union size,
  so equality on that finite environment determines it. -/
  h_q_degree :
    q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card

omit [Fact (e > 0)] in
/-- The paper decomposition identity implies each component agrees with `q` on
its own coset. -/
lemma LagrangePaperQuotientDecompositionFacts.component_agree
    {d : ℕ}
    {q : Polynomial (GaloisField p e)}
    {components : Fin d → Polynomial (GaloisField p e)}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants) :
    ∀ i : Fin d, ∀ x ∈ cosets i,
      q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
        (components i).eval (algebraMap (ZMod p) (GaloisField p e) x) := by
  intro i x hx
  calc
    q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
        (∑ k : Fin d,
          (lagrangeBasePaperSelectorFromCosets
            (p := p) cosets selector_constants k).map
              (algebraMap (ZMod p) (GaloisField p e)) *
            components k).eval
          (algebraMap (ZMod p) (GaloisField p e) x) := by
          rw [facts.h_decomposition]
    _ = (components i).eval (algebraMap (ZMod p) (GaloisField p e) x) :=
          lagrangeBaseProductSelectorDecomposition_eval_of_mem_coset
            (p := p) (e := e) cosets selector_constants components
            facts.selectorData.h_selector_normalized i hx

/-- Convert the paper decomposition identity package into the lower-level
coset/decomposition facts used by the theorem wrappers. -/
def LagrangePaperQuotientDecompositionFacts.toCosetDecompositionFacts
    {d : ℕ}
    {q : Polynomial (GaloisField p e)}
    {components : Fin d → Polynomial (GaloisField p e)}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants) :
    LagrangePaperCosetDecompositionFacts
      (p := p) (e := e) q components cosets selector_constants where
  h_selector_normalized := facts.selectorData.h_selector_normalized
  h_q_degree := facts.h_q_degree
  h_decomp_degree := by
    rw [← facts.h_decomposition]
    exact facts.h_q_degree
  h_component_agree := facts.component_agree
  h_final_coset_nonempty := facts.selectorData.h_final_coset_nonempty

/-- Build paper-shaped decomposition data directly from the paper quotient
decomposition package. -/
def LagrangePaperQuotientDecompositionFacts.toDecompositionData
    {hdeg d : ℕ}
    {q : Polynomial (GaloisField p e)}
    {components : Fin d → Polynomial (GaloisField p e)}
    {cosets : Fin d → Finset (ZMod p)}
    {selector_constants : Fin d → ZMod p}
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg) :
    LagrangePaperDecompositionData (p := p) (e := e) hdeg d :=
  facts.toCosetDecompositionFacts.toDecompositionData
    randomizers h_randomizer_degree

/-- Bounded first-component selector corrections for Lemma 5 / Theorem 8.

This is the paper's divisibility/interpolation obligation for the first
`d - 1` quotient components: each component difference is divisible by its
vanishing polynomial, and the quotient is a base-field polynomial of degree
`< hdeg`. It deliberately does not include the final absorbing component; that
part follows from the selector-weighted decomposition equality plus the paper's
selector product identities. -/
structure LagrangeSelectorFirstCorrections
    {hdeg d : ℕ}
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p)) where
  /-- Base-field correction polynomial for each non-final component. -/
  correction : Fin (d - 1) → Polynomial (ZMod p)
  /-- Each correction is a valid selector randomizer of degree `< hdeg`. -/
  h_degree : ∀ i : Fin (d - 1), (correction i).degree < hdeg
  /-- Difference divisibility by the relevant vanishing polynomial. -/
  h_first_difference :
    ∀ (i : Fin d) (h_i : i.val < d - 1),
      original_components i - original_components' i =
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) correction i h_i

/-- The paper's randomized Lagrange components supply the bounded first
corrections used by Lemma 5 / Theorem 8.

For the first `d - 1` quotient components, the correction is exactly the
selector randomizer `t_i` from Equation `e:zk:quotients:lagrange`. -/
def RandomizedLagrangeComponents.toFirstCorrections
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (components : RandomizedLagrangeComponents p e H hdeg d) :
    LagrangeSelectorFirstCorrections
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      components.randomized_components components.original_components
      components.vanishing_polys where
  correction := components.randomizers
  h_degree := components.h_randomizer_degree
  h_first_difference := by
    intro i h_i
    rw [components.h_randomization_first i h_i]
    simp [lagrangeLiftedVanishing, lagrangeLiftedCorrection]

/-- Final-component randomization from Equation `e:zk:quotients:lagrange`,
rewritten using the common weighted-correction notation. -/
lemma RandomizedLagrangeComponents.h_final_poly_weighted
    {H : Finset (ZMod p)} {hdeg d : ℕ}
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (final : Fin d)
    (h_final : ¬ final.val < d - 1) :
    components.randomized_components final =
      components.original_components final -
        lagrangeLiftedVanishing (p := p) (e := e) components.vanishing_polys final *
          lagrangeSelectorWeightedCorrectionSum
            (p := p) (e := e) components.selector_constants
            components.randomizers final := by
  have h_final_eq : final.val = d - 1 := by
    cases d with
    | zero =>
        exact Fin.elim0 final
    | succ d =>
        simp at h_final
        omega
  have h_last := components.h_randomization_last final h_final_eq
  simpa [lagrangeLiftedVanishing, lagrangeSelectorWeightedCorrectionSum,
    Polynomial.smul_eq_C_mul, Algebra.smul_def, mul_assoc] using h_last

omit [Fact (e > 0)] in
/-- First-component divisibility data gives the first-component polynomial
absorption equations used by the selector-cancellation path. -/
lemma LagrangeSelectorFirstCorrections.h_first_poly
    {hdeg d : ℕ}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (i : Fin d) (h_i : i.val < d - 1) :
    original_components i =
      original_components' i +
        lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) first.correction i h_i := by
  rw [← first.h_first_difference i h_i]
  ring

/-- Final-component isolation after applying the first `d - 1` corrections to
the decomposed quotient equality `Σ_i L_i q_i`.

This is the finite-sum bookkeeping part of the paper argument: after the first
components absorb their differences, preservation of the decomposed quotient
forces the final component to absorb the negative selector-weighted sum. -/
structure LagrangeSelectorFinalIsolation
    {hdeg d : ℕ}
    (selectors : Fin d → Polynomial (GaloisField p e))
    (original_components original_components' :
      Fin d → Polynomial (GaloisField p e))
    (vanishing_polys : Fin d → Polynomial (ZMod p))
    (correction : Fin (d - 1) → Polynomial (ZMod p)) where
  /-- Base-field corrections have the required degree bound. -/
  h_degree : ∀ i : Fin (d - 1), (correction i).degree < hdeg
  /-- First-component polynomial absorption. -/
  h_first_poly :
    ∀ (i : Fin d) (h_i : i.val < d - 1),
      original_components i =
        original_components' i +
          lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) correction i h_i
  /-- Final isolation before rewriting with selector product identities. -/
  h_final_isolated :
    ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
      selectors final * original_components final =
        selectors final * original_components' final -
          (∑ j : Fin d, if h_j : j.val < d - 1 then
            selectors j *
              lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
              lagrangeLiftedCorrection (p := p) (e := e) correction j h_j
          else 0)

/-- First-component correction data plus final isolation gives the full
`LagrangeSelectorFinalIsolation` package. -/
def LagrangeSelectorFirstCorrections.toFinalIsolation
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (h_final_isolated :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selectors final * original_components final =
          selectors final * original_components' final -
            (∑ j : Fin d, if h_j : j.val < d - 1 then
              selectors j *
                lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys j *
                lagrangeLiftedCorrection (p := p) (e := e) first.correction j h_j
            else 0)) :
    LagrangeSelectorFinalIsolation
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      selectors original_components original_components' vanishing_polys
      first.correction where
  h_degree := first.h_degree
  h_first_poly := first.h_first_poly
  h_final_isolated := h_final_isolated

/-- First-component corrections plus equality of the selector decomposition sums
derive the final-component isolation used in the paper.

This is the algebraic heart of Lemma 5 / Theorem 8: the paper keeps
`Σ_i L_i q_i` fixed while translating the first `d - 1` components by
`v_{H_i} · t_i`; since there is a unique final component, it must absorb the
negative selector-weighted sum of those same corrections. -/
def LagrangeSelectorFirstCorrections.toFinalIsolationOfDecomposition
    {hdeg d : ℕ}
    {selectors : Fin d → Polynomial (GaloisField p e)}
    {original_components original_components' :
      Fin d → Polynomial (GaloisField p e)}
    {vanishing_polys : Fin d → Polynomial (ZMod p)}
    (first :
      LagrangeSelectorFirstCorrections
        (p := p) (e := e) (hdeg := hdeg) (d := d)
        original_components original_components' vanishing_polys)
    (h_decomposition :
      lagrangeSelectorDecompositionPolynomial selectors original_components =
        lagrangeSelectorDecompositionPolynomial selectors original_components') :
    LagrangeSelectorFinalIsolation
      (p := p) (e := e) (hdeg := hdeg) (d := d)
      selectors original_components original_components' vanishing_polys
      first.correction where
  h_degree := first.h_degree
  h_first_poly := first.h_first_poly
  h_final_isolated := by
    intro final h_final
    let firstOriginalSum :=
      ∑ i : Fin d, if _h_i : i.val < d - 1 then
        selectors i * original_components i
      else 0
    let firstTargetSum :=
      ∑ i : Fin d, if _h_i : i.val < d - 1 then
        selectors i * original_components' i
      else 0
    let correctionSum :=
      ∑ i : Fin d, if h_i : i.val < d - 1 then
        selectors i *
          lagrangeLiftedVanishing (p := p) (e := e) vanishing_polys i *
          lagrangeLiftedCorrection (p := p) (e := e) first.correction i h_i
      else 0
    have h_left_split :
        (∑ i : Fin d, selectors i * original_components i) =
          selectors final * original_components final + firstOriginalSum := by
      simpa [firstOriginalSum] using
        sum_fin_eq_final_add_guarded
          (fun i : Fin d => selectors i * original_components i)
          final h_final
    have h_right_split :
        (∑ i : Fin d, selectors i * original_components' i) =
          selectors final * original_components' final + firstTargetSum := by
      simpa [firstTargetSum] using
```

```bash
sed -n '3344,3868p' ZkStarks/Lemmas/Lagrange.lean
```

```output
structure LagrangeFullLayerTwoTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP witness values `ŵ_i(z)` over the Galois closure of `Q_F`, matching
  the Lemma 1 (Extension field evaluation) codomain used by the existing
  witness layer. -/
  deep_witness_values : JointEvaluationSpace p e Q_F M
  /-- Shifted DEEP witness values `ŵ_i(g·z)` for `z ∈ Q_F`. -/
  deep_shifted_witness_values : Fin M → Q_F → GaloisField p e
  /-- DEEP quotient component values `q̂_j(z)` for `z ∈ Q_F`. -/
  deep_quotient_values : Fin d → Q_F → GaloisField p e
  /-- FRI/base-domain witness values at `Q_D`. -/
  fri_witness_values : Fin M → Q_D → GaloisField p e
  /-- FRI/base-domain quotient component values at `Q_D`. -/
  fri_quotient_values : Fin d → Q_D → GaloisField p e

noncomputable instance lagrangeFullLayerTwoTranscriptMeasurableSpace
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :=
  ⊤

noncomputable instance lagrangeFullLayerTwoTranscriptDiscreteMeasurableSpace
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Polynomial source for the full queried Lagrange transcript in Lemma 5 /
Theorem 8.

This stays at the paper's level of abstraction: a source sample consists of the
already-randomized witness polynomials and Lagrange quotient component
polynomials. The transcript map below deterministically evaluates these
polynomials at the DEEP, shifted DEEP, and base-domain FRI query points. -/
structure LagrangeFullLayerTwoPolynomialSource
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M d : ℕ) where
  /-- Randomized witness polynomials `ŵ_i(X)` over the base field. -/
  witness_polys : Fin M → Polynomial (ZMod p)
  /-- Lagrange quotient component polynomials `q̂_j(X)` over the protocol field. -/
  quotient_components : Fin d → Polynomial (GaloisField p e)

noncomputable instance lagrangeFullLayerTwoPolynomialSourceMeasurableSpace
    {M d : ℕ} :
    MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d) :=
  ⊤

noncomputable instance lagrangeFullLayerTwoPolynomialSourceDiscreteMeasurableSpace
    {M d : ℕ} :
    DiscreteMeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Embed a base-field FRI query point into the protocol extension field. -/
def lagrangeBaseQueryPoint
    (x : ZMod p) : GaloisField p e :=
  algebraMap (ZMod p) (GaloisField p e) x

/-- The paper-shaped enlarged witness query set for Lemma 5 / Theorem 8:
DEEP points, shifted DEEP points, and embedded base-domain FRI points. -/
def lagrangeFullWitnessQuerySet
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    Finset (GaloisField p e) :=
  Q_F ∪ Q_F.image (fun z => g * z) ∪
    Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)

/-- The paper-shaped enlarged quotient query set for Lemma 5 / Theorem 8:
DEEP points and embedded base-domain FRI points. -/
def lagrangeFullQuotientQuerySet
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    Finset (GaloisField p e) :=
  Q_F ∪ Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)

omit [Fact (e > 0)] in
/-- Cardinality bound for the canonical full witness query set of Lemma 5 /
Theorem 8. This is the paper's `Q_F`, shifted `g·Q_F`, and base-domain `Q_D`
counting budget, with no disjointness assumptions. -/
lemma lagrangeFullWitnessQuerySet_card_le
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D).card ≤
      2 * Q_F.card + Q_D.card := by
  have h_outer :
      (Q_F ∪ (Q_F.image (fun z => g * z) ∪
        Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x))).card ≤
        Q_F.card +
          (Q_F.image (fun z => g * z) ∪
            Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card :=
    Finset.card_union_le _ _
  have h_tail :
      (Q_F.image (fun z => g * z) ∪
        Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        (Q_F.image (fun z => g * z)).card +
          (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card :=
    Finset.card_union_le _ _
  have h_shift :
      (Q_F.image (fun z => g * z)).card ≤ Q_F.card :=
    Finset.card_image_le
  have h_base :
      (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        Q_D.card :=
    Finset.card_image_le
  simpa [lagrangeFullWitnessQuerySet, two_mul] using (by nlinarith)

omit [Fact (e > 0)] in
/-- Cardinality bound for the canonical full quotient query set of Lemma 5 /
Theorem 8. -/
lemma lagrangeFullQuotientQuerySet_card_le
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullQuotientQuerySet (p := p) (e := e) Q_F Q_D).card ≤
      Q_F.card + Q_D.card := by
  have h_union :
      (Q_F ∪ Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        Q_F.card +
          (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card :=
    Finset.card_union_le _ _
  have h_base :
      (Q_D.image (fun x => lagrangeBaseQueryPoint (p := p) (e := e) x)).card ≤
        Q_D.card :=
    Finset.card_image_le
  simpa [lagrangeFullQuotientQuerySet] using (by nlinarith)

omit [Fact (e > 0)] in
/-- Query-count version of `lagrangeFullWitnessQuerySet_card_le`. -/
lemma lagrangeFullWitnessQuerySet_card_le_counts
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    {n_F n_D : ℕ}
    (h_Q_F_card : Q_F.card ≤ n_F)
    (h_Q_D_card : Q_D.card ≤ n_D) :
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D).card ≤
      2 * n_F + n_D := by
  have h_set := lagrangeFullWitnessQuerySet_card_le
    (p := p) (e := e) g Q_F Q_D
  nlinarith

omit [Fact (e > 0)] in
/-- Paper-shaped masking-budget helper for the canonical full Lagrange witness
query set. -/
lemma lagrangeFullWitnessQuerySet_masking_budget_of_counts
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    {n_F n_D hdeg : ℕ}
    (h_Q_F_card : Q_F.card ≤ n_F)
    (h_Q_D_card : Q_D.card ≤ n_D)
    (h_budget : e * (2 * n_F + n_D) ≤ hdeg) :
    e * (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D).card ≤ hdeg := by
  have h_set := lagrangeFullWitnessQuerySet_card_le_counts
    (p := p) (e := e) g Q_F Q_D h_Q_F_card h_Q_D_card
  exact (Nat.mul_le_mul_left e h_set).trans h_budget

omit [Fact (e > 0)] in
/-- Trace-domain avoidance for the canonical full Lagrange witness query set
from the three paper-side avoidance obligations:
DEEP queries, shifted DEEP queries, and embedded base-domain FRI queries. -/
lemma lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
    (H : Finset (ZMod p))
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (h_Q_F_disjoint : ∀ q ∈ Q_F,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_shifted_disjoint : ∀ q ∈ Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_Q_D_embedded_disjoint : ∀ x ∈ Q_D,
      lagrangeBaseQueryPoint (p := p) (e := e) x ∉
        H.image (algebraMap (ZMod p) (GaloisField p e))) :
    ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  intro q hq
  have h_outer := Finset.mem_union.mp hq
  cases h_outer with
  | inl h_deep_or_shifted =>
      have h_inner := Finset.mem_union.mp h_deep_or_shifted
      cases h_inner with
      | inl h_deep =>
          exact h_Q_F_disjoint q h_deep
      | inr h_shifted =>
          rcases Finset.mem_image.mp h_shifted with ⟨z, hz, rfl⟩
          exact h_shifted_disjoint z hz
  | inr h_base =>
      rcases Finset.mem_image.mp h_base with ⟨x, hx, rfl⟩
      exact h_Q_D_embedded_disjoint x hx

omit [Fact (e > 0)] in
/-- Embedded base-domain FRI queries avoid the extension-field trace image when
the original base-field query set avoids `H`. -/
lemma lagrangeBaseQueryPoint_disjoint_from_trace_image
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (h_Q_D_disjoint : ∀ x ∈ Q_D, x ∉ H) :
    ∀ x ∈ Q_D,
      lagrangeBaseQueryPoint (p := p) (e := e) x ∉
        H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  intro x hx h_trace
  rcases Finset.mem_image.mp h_trace with ⟨y, hyH, hyx⟩
  have hinj : Function.Injective (algebraMap (ZMod p) (GaloisField p e)) :=
    RingHom.injective (algebraMap (ZMod p) (GaloisField p e))
  have hxy : x = y := hinj (by simpa [lagrangeBaseQueryPoint] using hyx.symm)
  exact h_Q_D_disjoint x hx (by simpa [hxy] using hyH)

omit [Fact (e > 0)] in
/-- Trace-domain avoidance for the canonical full Lagrange witness query set,
using only the existing `Q_F`/`Q_D` query-set avoidance plus the shifted-DEEP
avoidance obligation. -/
lemma lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
    (H : Finset (ZMod p))
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (h_Q_F_disjoint : ∀ q ∈ Q_F,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_Q_D_disjoint : ∀ x ∈ Q_D, x ∉ H)
    (h_shifted_disjoint : ∀ q ∈ Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) :=
  lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
    (p := p) (e := e) H g Q_F Q_D
    h_Q_F_disjoint h_shifted_disjoint
    (lagrangeBaseQueryPoint_disjoint_from_trace_image
      (p := p) (e := e) H Q_D h_Q_D_disjoint)

lemma lagrange_mem_galoisClosure_of_mem
    {Q : Finset (GaloisField p e)}
    {x : GaloisField p e}
    (hx : x ∈ Q) :
    x ∈ Prob.galoisClosure Q := by
  simp only [Prob.galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  exact ⟨x, hx, 0, Fact.out, by simp⟩

lemma lagrange_mem_galoisClosure_of_subset
    {Q R : Finset (GaloisField p e)}
    (hQR : ∀ x ∈ Q, x ∈ R)
    {x : GaloisField p e}
    (hx : x ∈ Prob.galoisClosure Q) :
    x ∈ Prob.galoisClosure R := by
  simp only [Prob.galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range] at hx ⊢
  rcases hx with ⟨y, hyQ, i, hi, rfl⟩
  exact ⟨y, hQR y hyQ, i, hi, rfl⟩

/-- Witness-only projection of the full queried transcript in Lemma 5 / Theorem
8. It contains the witness fields that Lemma 1 (Extension field evaluation)
controls once all queried witness points are included in one
enlarged query environment. -/
structure LagrangeFullWitnessTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (M : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP witness values over the Galois closure of `Q_F`. -/
  deep_witness_values : JointEvaluationSpace p e Q_F M
  /-- Shifted DEEP witness values `ŵ_i(g·z)` for `z ∈ Q_F`. -/
  deep_shifted_witness_values : Fin M → Q_F → GaloisField p e
  /-- FRI/base-domain witness values at `Q_D`. -/
  fri_witness_values : Fin M → Q_D → GaloisField p e

noncomputable instance lagrangeFullWitnessTranscriptMeasurableSpace
    {M : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeFullWitnessTranscript p e M Q_F Q_D) :=
  ⊤

noncomputable instance lagrangeFullWitnessTranscriptDiscreteMeasurableSpace
    {M : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (LagrangeFullWitnessTranscript p e M Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Paper-faithful query-environment bridge for Lemma 5 / Theorem 8.

The paper works over an enlarged set containing all witness points queried by
the transcript: DEEP points, shifted DEEP points, and base-domain FRI points.
This structure records only that inclusion data; it does not choose a concrete
finite field or sampler beyond what the paper specifies abstractly. -/
structure LagrangeFullWitnessQueryEmbedding
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (g : GaloisField p e)
    (Q_F Q_all : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The DEEP Galois closure embeds into the enlarged witness query closure. -/
  deep_mem : ∀ z : Prob.galoisClosure Q_F, z.1 ∈ Prob.galoisClosure Q_all
  /-- Shifted DEEP points are present in the enlarged witness query closure. -/
  shifted_mem : ∀ z : Q_F, g * z.1 ∈ Prob.galoisClosure Q_all
  /-- Base-domain FRI query points are present after embedding in the protocol field. -/
  fri_mem : ∀ x : Q_D,
    lagrangeBaseQueryPoint (p := p) (e := e) x.1 ∈ Prob.galoisClosure Q_all

/-- Canonical paper-shaped witness query embedding for Lemma 5 / Theorem 8,
using `Q_F ∪ g·Q_F ∪ embedded(Q_D)` as the enlarged query set. -/
def lagrangeFullWitnessQueryEmbeddingOfQuerySet
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    LagrangeFullWitnessQueryEmbedding p e g Q_F
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D) Q_D where
  deep_mem := by
    intro z
    exact lagrange_mem_galoisClosure_of_subset
      (Q := Q_F)
      (R := lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D)
      (by
        intro x hx
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inl hx))))
      z.property
  shifted_mem := by
    intro z
    apply lagrange_mem_galoisClosure_of_mem
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨z.1, z.property, rfl⟩))))
  fri_mem := by
    intro x
    apply lagrange_mem_galoisClosure_of_mem
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨x.1, x.property, rfl⟩))

/-- Projection from one enlarged joint witness-evaluation vector to all witness
fields of the full Lemma 5 / Theorem 8 transcript. -/
def projectJointEvaluationToLagrangeFullWitness
    {M : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (x : JointEvaluationSpace p e Q_all M) :
    LagrangeFullWitnessTranscript p e M Q_F Q_D where
  deep_witness_values := fun i z => x i ⟨z.1, embed.deep_mem z⟩
  deep_shifted_witness_values := fun i z => x i ⟨g * z.1, embed.shifted_mem z⟩
  fri_witness_values := fun i z =>
    x i ⟨lagrangeBaseQueryPoint (p := p) (e := e) z.1, embed.fri_mem z⟩

/-- Witness polynomial evaluation map into the enlarged joint evaluation space.
This is the source-side factor through which all witness fields of the full
Lagrange transcript pass. -/
def lagrangeFullWitnessPolynomialSourceMap
    {M d : ℕ}
    {Q_all : Finset (GaloisField p e)}
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    JointEvaluationSpace p e Q_all M :=
  fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) z.1

/-- Project the full Lemma 5 / Theorem 8 transcript to its witness-only fields. -/
def projectLagrangeFullTranscriptToWitness
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (t : LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :
    LagrangeFullWitnessTranscript p e M Q_F Q_D where
  deep_witness_values := t.deep_witness_values
  deep_shifted_witness_values := t.deep_shifted_witness_values
  fri_witness_values := t.fri_witness_values

/-- Quotient-only projection of the full queried transcript in Lemma 5 /
Theorem 8. -/
structure LagrangeFullQuotientTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (d : ℕ)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP quotient component values `q̂_j(z)` for `z ∈ Q_F`. -/
  deep_quotient_values : Fin d → Q_F → GaloisField p e
  /-- FRI/base-domain quotient component values at `Q_D`. -/
  fri_quotient_values : Fin d → Q_D → GaloisField p e

noncomputable instance lagrangeFullQuotientTranscriptMeasurableSpace
    {d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (LagrangeFullQuotientTranscript p e d Q_F Q_D) :=
  ⊤

noncomputable instance lagrangeFullQuotientTranscriptDiscreteMeasurableSpace
    {d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (LagrangeFullQuotientTranscript p e d Q_F Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- Query-environment bridge for quotient fields in Lemma 5 / Theorem 8.

Unlike witness values, quotient components are already polynomials over the
protocol field, so the projection only needs the queried DEEP points and
embedded base-domain FRI points to lie in a single quotient query set. -/
structure LagrangeFullQuotientQueryEmbedding
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_F Q_quot : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) where
  /-- DEEP quotient query points are included in the enlarged quotient query set. -/
  deep_mem : ∀ z : Q_F, z.1 ∈ Q_quot
  /-- Base-domain FRI query points are included after embedding in the protocol field. -/
  fri_mem : ∀ x : Q_D,
    lagrangeBaseQueryPoint (p := p) (e := e) x.1 ∈ Q_quot

/-- Canonical paper-shaped quotient query embedding for Lemma 5 / Theorem 8,
using `Q_F ∪ embedded(Q_D)` as the quotient query set. -/
def lagrangeFullQuotientQueryEmbeddingOfQuerySet
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    LagrangeFullQuotientQueryEmbedding p e Q_F
      (lagrangeFullQuotientQuerySet (p := p) (e := e) Q_F Q_D) Q_D where
  deep_mem := by
    intro z
    exact Finset.mem_union.mpr (Or.inl z.property)
  fri_mem := by
    intro x
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨x.1, x.property, rfl⟩))

/-- Projection from one enlarged quotient-evaluation vector to all quotient
fields of the full Lemma 5 / Theorem 8 transcript. -/
def projectLagrangeQuotientEvaluationToFullQuotient
    {d : ℕ}
    {Q_F Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (x : LagrangeQuotientEvaluationSpace p e d Q_quot) :
    LagrangeFullQuotientTranscript p e d Q_F Q_D where
  deep_quotient_values := fun j z => x j ⟨z.1, embed.deep_mem z⟩
  fri_quotient_values := fun j z =>
    x j ⟨lagrangeBaseQueryPoint (p := p) (e := e) z.1, embed.fri_mem z⟩

/-- Quotient polynomial evaluation map into the enlarged quotient query space. -/
def lagrangeFullQuotientPolynomialSourceMap
    {M d : ℕ}
    {Q_quot : Finset (GaloisField p e)}
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    LagrangeQuotientEvaluationSpace p e d Q_quot :=
  fun j z => (source.quotient_components j).eval z.1

/-- Project the full Lemma 5 / Theorem 8 transcript to its quotient-only fields. -/
def projectLagrangeFullTranscriptToQuotient
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (t : LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :
    LagrangeFullQuotientTranscript p e d Q_F Q_D where
  deep_quotient_values := t.deep_quotient_values
  fri_quotient_values := t.fri_quotient_values

/-- Assemble the full queried Lemma 5 / Theorem 8 transcript from independent
enlarged witness and quotient evaluation vectors. This is the deterministic
map used after Lemma 1 (Extension field evaluation) handles witness values and
selector randomization handles quotient components. -/
def assembleLagrangeFullLayerTwoTranscript
    {M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (x : JointEvaluationSpace p e Q_all M ×
      LagrangeQuotientEvaluationSpace p e d Q_quot) :
    LagrangeFullLayerTwoTranscript p e M d Q_F Q_D :=
  let witness :=
    projectJointEvaluationToLagrangeFullWitness
      (p := p) (e := e) (M := M) witnessEmbed x.1
  let quotient :=
    projectLagrangeQuotientEvaluationToFullQuotient
      (p := p) (e := e) (d := d) quotientEmbed x.2
  { deep_witness_values := witness.deep_witness_values
    deep_shifted_witness_values := witness.deep_shifted_witness_values
    deep_quotient_values := quotient.deep_quotient_values
    fri_witness_values := witness.fri_witness_values
    fri_quotient_values := quotient.fri_quotient_values }

/-- Deterministic full queried transcript map for Lemma 5 / Theorem 8. -/
def lagrangeFullLayerTwoTranscriptMap
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    LagrangeFullLayerTwoTranscript p e M d Q_F Q_D where
  deep_witness_values := fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) z.1
  deep_shifted_witness_values := fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) (g * z.1)
  deep_quotient_values := fun j z =>
    (source.quotient_components j).eval z.1
  fri_witness_values := fun i x =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e))
      (lagrangeBaseQueryPoint (p := p) (e := e) x.1)
  fri_quotient_values := fun j x =>
    (source.quotient_components j).eval
      (lagrangeBaseQueryPoint (p := p) (e := e) x.1)

/-- The full polynomial transcript's witness projection factors through one
enlarged joint witness-evaluation map. This is the paper's Lemma 1 (Extension field evaluation)
hook for shifted DEEP and base-domain FRI witness values. -/
theorem project_lagrangeFullLayerTwoTranscriptMap_toWitness
    {M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (embed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    projectLagrangeFullTranscriptToWitness
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D)
        (lagrangeFullLayerTwoTranscriptMap
          (p := p) (e := e) (M := M) (d := d)
          (Q_F := Q_F) (Q_D := Q_D) g source) =
      projectJointEvaluationToLagrangeFullWitness
```

```bash
sed -n '4158,4318p' ZkStarks/Lemmas/Lagrange.lean
```

```output
theorem lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct
    {H : Finset (ZMod p)}
    {hdeg M d : ℕ}
    {g : GaloisField p e}
    {Q_F Q_all Q_quot : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (witnessEmbed : LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
    (quotientEmbed : LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D)
    (w : Fin M → Polynomial (ZMod p))
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all hdeg)]
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    (h_card : e * Q_all.card ≤ hdeg)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (final : Fin d)
    (h_final : ¬ final.val < d - 1)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure
        (p := p) (e := e) (M := M)
        witnessEmbed quotientEmbed components =
      lagrangeFullLayerTwoHonestProjectedProbabilityMeasure
        (p := p) (e := e) (M := M)
        witnessEmbed quotientEmbed w components := by
  exact lagrangeFullLayerTwoProjectedProbabilityMeasure_eq_of_randomized_components
    (p := p) (e := e) witnessEmbed quotientEmbed w selectors components
    h_card h_disjoint final h_final identities

/-- Source-law pushforward for the full queried Lagrange transcript. -/
def lagrangeFullLayerTwoTranscriptMeasure
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    [MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    (μ_source : Measure (LagrangeFullLayerTwoPolynomialSource p e M d)) :
    Measure (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :=
  Measure.map (lagrangeFullLayerTwoTranscriptMap (p := p) (e := e)
    (M := M) (d := d) (Q_F := Q_F) (Q_D := Q_D) g) μ_source

/-- Equality of polynomial source laws gives equality of full queried Lagrange
transcript laws. -/
theorem lagrangeFullLayerTwoTranscriptMeasure_eq_of_source_eq
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    [MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    {μ_sim μ_honest : Measure (LagrangeFullLayerTwoPolynomialSource p e M d)}
    (h_source : μ_sim = μ_honest) :
    lagrangeFullLayerTwoTranscriptMeasure
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D) g μ_sim =
      lagrangeFullLayerTwoTranscriptMeasure
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D) g μ_honest := by
  rw [h_source]

/-- Projection of the polynomial full-transcript map to the currently modeled
DEEP Layer 1+2 transcript. -/
def lagrangeDeepLayerTwoPolynomialTranscriptMap
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    LagrangeLayerTwoTranscript p e M d Q_F Q_F :=
  (fun i z =>
    (source.witness_polys i).eval₂
      (algebraMap (ZMod p) (GaloisField p e)) z.1,
   fun j z => (source.quotient_components j).eval z.1)

/-- Project the full Lagrange transcript to the currently modeled DEEP witness
and DEEP quotient component transcript. -/
def projectLagrangeFullTranscriptToDeepLayerTwo
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (t : LagrangeFullLayerTwoTranscript p e M d Q_F Q_D) :
    LagrangeLayerTwoTranscript p e M d Q_F Q_F :=
  (t.deep_witness_values, t.deep_quotient_values)

/-- The full queried transcript map projects to the existing DEEP Layer 1+2
polynomial transcript map. -/
theorem project_lagrangeFullLayerTwoTranscriptMap
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    (source : LagrangeFullLayerTwoPolynomialSource p e M d) :
    projectLagrangeFullTranscriptToDeepLayerTwo
        (p := p) (e := e) (M := M) (d := d)
        (Q_F := Q_F) (Q_D := Q_D)
        (lagrangeFullLayerTwoTranscriptMap
          (p := p) (e := e) (M := M) (d := d)
          (Q_F := Q_F) (Q_D := Q_D) g source) =
      lagrangeDeepLayerTwoPolynomialTranscriptMap
        (p := p) (e := e) (M := M) (d := d) (Q_F := Q_F) source :=
  rfl

/-- Projecting the full queried polynomial transcript law recovers the
pushforward law of the currently modeled DEEP Layer 1+2 polynomial transcript
map. -/
theorem map_project_lagrangeFullLayerTwoTranscriptMeasure
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    (g : GaloisField p e)
    [MeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [DiscreteMeasurableSpace (LagrangeFullLayerTwoPolynomialSource p e M d)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    [DiscreteMeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    [MeasurableSpace (LagrangeLayerTwoTranscript p e M d Q_F Q_F)]
    (μ_source : Measure (LagrangeFullLayerTwoPolynomialSource p e M d)) :
    Measure.map projectLagrangeFullTranscriptToDeepLayerTwo
        (lagrangeFullLayerTwoTranscriptMeasure
          (p := p) (e := e) (M := M) (d := d)
          (Q_F := Q_F) (Q_D := Q_D) g μ_source) =
      Measure.map
        (lagrangeDeepLayerTwoPolynomialTranscriptMap
          (p := p) (e := e) (M := M) (d := d) (Q_F := Q_F))
        μ_source := by
  rw [lagrangeFullLayerTwoTranscriptMeasure]
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Deterministic pushforward preserves equality of source laws for the full
Lagrange transcript. -/
theorem lagrangeFullTranscriptMeasure_eq_of_source_eq
    {Ω : Type*}
    [MeasurableSpace Ω]
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    (transcriptMap : Ω → LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)
    {μ_sim μ_honest : Measure Ω}
    (h_source : μ_sim = μ_honest) :
    Measure.map transcriptMap μ_sim = Measure.map transcriptMap μ_honest := by
  rw [h_source]

/-- Projection from the full transcript recovers equality of the currently
modeled DEEP Layer 1+2 transcript. -/
theorem lagrangeDeepLayerTwoProjectionMeasure_eq_of_full_eq
    {M d : ℕ}
    {Q_F : Finset (GaloisField p e)}
    {Q_D : Finset (ZMod p)}
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)]
    [MeasurableSpace (LagrangeLayerTwoTranscript p e M d Q_F Q_F)]
```

```bash
sed -n '4431,5338p' ZkStarks/Lemmas/Lagrange.lean
```

```output
structure LagrangeProtocolZK
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg) where
  /-- Witness evaluation uniformity (from Lemma 1 (Extension field evaluation)).
      Uses Lemma 1 (Extension field evaluation) to prove uniformity. -/
  h_simulator_uniform :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ (i : Fin M),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsUniform H (w i) qs.Q_F hdeg
  /-- Simulator correctness on the modeled witness transcript. -/
  h_simulator_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)],
    lagrangeSimulatorWitnessMeasure (M := M) qs =
      lagrangeHonestWitnessMeasure (M := M) qs w
  /-- Normalized probability-level simulator correctness on the modeled witness transcript. -/
  h_simulator_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)]
    [MeasurableSpace (EvaluationRange qs.Q_F hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange qs.Q_F hdeg)],
    lagrangeSimulatorWitnessProbabilityMeasure (M := M) qs =
      lagrangeHonestWitnessProbabilityMeasure (M := M) qs w

/-- Strengthened public Theorem 8 package for the modeled full queried
Lagrange transcript.

This packages the lemma-level projected theorem. It keeps the witness-layer
`LagrangeProtocolZK` result and additionally exposes simulator correctness for
the modeled DEEP, shifted-DEEP, and base-domain FRI query fields. The public
paper-facing constructor is `theorem8_lagrange_modeled_hvzk`; the more generic
constructors below remain adapters for custom query environments. -/
structure LagrangeFullProtocolZK
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (g : GaloisField p e)
    (Q_all Q_quot : Finset (GaloisField p e))
    (witnessEmbed :
      LagrangeFullWitnessQueryEmbedding p e g qs.Q_F Q_all qs.Q_D)
    (quotientEmbed :
      LagrangeFullQuotientQueryEmbedding p e qs.Q_F Q_quot qs.Q_D)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_card : e * Q_all.card ≤ hdeg)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) where
  /-- The existing witness-layer Theorem 8 package. -/
  h_witness_layer :
    LagrangeProtocolZK p e H hdeg M d n_F n_D qs h_bound
  /-- Simulator correctness for the modeled full queried Lagrange transcript. -/
  h_full_projected_probability_correct :
    ∀ (w : Fin M → Polynomial (ZMod p)),
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace Q_all)]
    [DiscreteMeasurableSpace (EvaluationSpace Q_all)]
    [MeasurableSpace (EvaluationRange Q_all hdeg)]
    [DiscreteMeasurableSpace (EvaluationRange Q_all hdeg)]
    [MeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (Fin (d - 1) → PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (LagrangeQuotientEvaluationSpace p e d Q_quot)]
    [MeasurableSpace (LagrangeFullLayerTwoTranscript p e M d qs.Q_F qs.Q_D)],
    lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure
        (p := p) (e := e) (M := M)
        witnessEmbed quotientEmbed components =
      lagrangeFullLayerTwoHonestProjectedProbabilityMeasure
        (p := p) (e := e) (M := M)
        witnessEmbed quotientEmbed w components

/-- Theorem 8 witness-layer result for the Lagrange decomposition.

This theorem follows from Lemma 5 in the same way that:
- Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge)
  follows from Lemma 3 (Quotient components) (AIR)
- Theorem 7 follows from Lemma 4 (Canonical)

The bound e * n_F + n_D ≤ hdeg is the standard bound used across all
decomposition methods (FFT, Canonical, and Lagrange).

The Lagrange decomposition's advantages (efficiency, flexibility) are
documented separately as remarks, not as changes to the randomization-degree bound.
-/
theorem lagrange_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (d_air : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    @LagrangeProtocolZK p _ e _ H hdeg M d_air n_F n_D qs h_bound := by
  -- Proof: Apply Lemma 1 (Extension field evaluation) for witness uniformity.
  --
  -- Theorem 8 follows from Lemma 5 (Lagrange evaluation independent),
  -- which in turn follows from Lemma 1 (Extension field evaluation).
  -- The key property is that witness evaluations are uniform.
  constructor
  · -- Witness evaluation uniformity (from Lemma 1 (Extension field evaluation))
    intro w i _ms1 _ms2 _ms3 _ms4
    -- Apply Lemma 1 (Extension field evaluation): witness evaluations are uniform and independent
    obtain ⟨h_unif, _⟩ := lemma1_extension_field_evaluation p e H hdeg M w n_F n_D qs
      (by linarith) h_H_nonempty h_h_pos i
    exact h_unif
  · -- Finite-measure simulator correctness on the modeled witness transcript.
    intro w _ms1 _ms2 _ms3 _ms4 _ms5 _ms6
    exact (jointRandomizedWitnessEvaluationMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint).symm
  · -- Probability-measure simulator correctness on the modeled witness transcript.
    intro w _ms1 _ms2 _ms3 _ms4 _ms5 _ms6
    exact (jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
      H w (fun _ => 0) qs.Q_F hdeg
      (qF_card_mul_le_h qs h_bound) qs.h_Q_F_disjoint).symm

/-- Theorem 8 full projected result for the Lagrange decomposition.

This is the most generic adapter for the modeled Lemma 5 / Theorem 8 transcript
that contains DEEP witness values, shifted DEEP witness values, DEEP quotient
component values, and base-domain FRI witness/quotient values. It assumes
enlarged witness and quotient query environments directly. The preferred
paper-facing entry point is
`theorem8_lagrange_modeled_hvzk`. -/
theorem lagrange_full_protocol_zk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (Q_all Q_quot : Finset (GaloisField p e))
    (witnessEmbed :
      LagrangeFullWitnessQueryEmbedding p e g qs.Q_F Q_all qs.Q_D)
    (quotientEmbed :
      LagrangeFullQuotientQueryEmbedding p e qs.Q_F Q_quot qs.Q_D)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_card : e * Q_all.card ≤ hdeg)
    (h_disjoint : ∀ q ∈ Q_all,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g Q_all Q_quot
      witnessEmbed quotientEmbed selectors components h_card h_disjoint
      h_d_pos identities where
  h_witness_layer :=
    lagrange_protocol_zk p e H hdeg M d _w n_F n_D qs
      h_bound h_H_nonempty h_h_pos
  h_full_projected_probability_correct := by
    intro w _ms_poly _dms_poly _ms_eval _dms_eval _ms_range _dms_range
      _ms_selector _dms_selector _ms_quot _ms_full
    exact lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct
      (p := p) (e := e) witnessEmbed quotientEmbed w selectors components
      h_card h_disjoint
      (lagrangeFinalIndex d h_d_pos) (lagrangeFinalIndex_not_lt_pred h_d_pos)
      identities

/-- Theorem 8 full projected result with the canonical paper-shaped Lagrange
query environments.

This intermediate adapter removes the manual embedding arguments from
`lagrange_full_protocol_zk` by
choosing the enlarged witness query set `Q_F ∪ g·Q_F ∪ embedded(Q_D)` and the
enlarged quotient query set `Q_F ∪ embedded(Q_D)`. The remaining assumptions are
exactly the paper-style masking budget and trace-domain avoidance for the
enlarged witness query set. -/
theorem lagrange_full_protocol_zk_of_query_sets
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_card :
      e * (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D).card ≤ hdeg)
    (h_disjoint : ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors components h_card h_disjoint h_d_pos identities :=
  lagrange_full_protocol_zk p e H hdeg M d _w n_F n_D qs
    h_bound h_H_nonempty h_h_pos g
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
    (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
    (lagrangeFullWitnessQueryEmbeddingOfQuerySet
      (p := p) (e := e) g qs.Q_F qs.Q_D)
    (lagrangeFullQuotientQueryEmbeddingOfQuerySet
      (p := p) (e := e) qs.Q_F qs.Q_D)
    selectors components h_card h_disjoint h_d_pos identities

/-- Theorem 8 full projected result from the paper-shaped Lagrange masking
budget `e * (2*n_F + n_D) ≤ hdeg`.

This intermediate adapter adds the paper-shaped masking budget
`e * (2*n_F + n_D) ≤ hdeg`: the canonical full witness query set has
cardinality at most `2*|Q_F| + |Q_D|`, so the query-count budget discharges the
enlarged Lemma 1 (Extension field evaluation) masking budget. Trace-domain
avoidance for the enlarged query set remains an explicit paper-side condition. -/
theorem lagrange_full_protocol_zk_of_query_count_budget
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_disjoint : ∀ q ∈ lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D,
      q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors components
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      h_disjoint h_d_pos identities :=
  lagrange_full_protocol_zk_of_query_sets p e H hdeg M d _w n_F n_D qs
    h_bound h_H_nonempty h_h_pos g selectors components
    (lagrangeFullWitnessQuerySet_masking_budget_of_counts
      (p := p) (e := e) g qs.Q_F qs.Q_D
      qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
    h_disjoint h_d_pos identities

/-- Theorem 8 full projected result from separated paper-side query assumptions.

This entry point discharges both packaging obligations for the canonical
Lagrange full query set:
- masking budget from `e * (2*n_F + n_D) ≤ hdeg`;
- trace-domain avoidance from separate assumptions for `Q_F`, `g·Q_F`, and
  embedded `Q_D`.

This is an intermediate adapter below the preferred public wrapper. It is useful
when embedded `Q_D` trace avoidance is proved independently rather than derived
from `Q_D ∩ H = ∅`. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_Q_D_embedded_disjoint : ∀ x ∈ qs.Q_D,
      lagrangeBaseQueryPoint (p := p) (e := e) x ∉
        H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors components
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint h_shifted_disjoint h_Q_D_embedded_disjoint)
      h_d_pos identities :=
  lagrange_full_protocol_zk_of_query_count_budget p e H hdeg M d _w n_F n_D qs
    h_bound h_full_bound h_H_nonempty h_h_pos g selectors components
    (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_parts
      (p := p) (e := e) H g qs.Q_F qs.Q_D
      qs.h_Q_F_disjoint h_shifted_disjoint h_Q_D_embedded_disjoint)
    h_d_pos identities

/-- Theorem 8 full projected result from the paper-shaped Lagrange masking
budget and shifted-DEEP trace avoidance.

Compared to `lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts`,
this derives embedded `Q_D` trace avoidance automatically from the existing
`QuerySet'` assumption `Q_D ∩ H = ∅`.

This is an intermediate paper-shaped adapter below `theorem8_lagrange_modeled_hvzk`:
it uses the paper-shaped enlarged query sets, the paper masking budget
`e * (2*n_F + n_D) ≤ hdeg`, and the minimal remaining trace-avoidance input for
shifted DEEP queries. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (selectors : Fin d → Polynomial (GaloisField p e))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d)
    (identities :
      LagrangePaperSelectorIdentities
        (p := p) (e := e) (d := d)
        selectors components.vanishing_polys components.selector_constants) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      selectors components
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos identities :=
  lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound
    h_H_nonempty h_h_pos g selectors components h_shifted_disjoint
    (lagrangeBaseQueryPoint_disjoint_from_trace_image
      (p := p) (e := e) H qs.Q_D qs.h_Q_D_disjoint)
    h_d_pos identities

/-- Theorem 8 full projected result with product-form Lagrange selectors from
actual coset vanishing polynomials.

This is the most paper-shaped public wrapper currently exposed for
Lemma 5 / Theorem 8. Compared to
`lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace`, callers no
longer provide `LagrangePaperSelectorIdentities`; those identities are derived
from the paper formula `L_i = c_i · ∏_{j≠i} v_{H_j}` once
`components.vanishing_polys` are identified with the coset vanishing
polynomials. The remaining selector-side input is nonzeroness of the
normalization constants for the absorbing component. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_cosets
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (cosets : Fin d → Finset (ZMod p))
    (components : RandomizedLagrangeComponents p e H hdeg d)
    (h_vanishing :
      components.vanishing_polys = fun i => vanishingPolynomial p (cosets i))
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        components.selector_constants final ≠ 0)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangePaperSelectorFromVanishing
        (p := p) (e := e)
        components.vanishing_polys components.selector_constants)
      components
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (lagrangePaperSelectorIdentities_of_components_coset_vanishing
        (p := p) (e := e) components cosets h_vanishing
        h_constant_ne_zero) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound
    h_H_nonempty h_h_pos g
    (lagrangePaperSelectorFromVanishing
      (p := p) (e := e)
      components.vanishing_polys components.selector_constants)
    components h_shifted_disjoint h_d_pos
    (lagrangePaperSelectorIdentities_of_components_coset_vanishing
      (p := p) (e := e) components cosets h_vanishing h_constant_ne_zero)

/-- Theorem 8 full projected result from the paper randomization formula.

This is the current most paper-shaped wrapper for Lemma 5 / Theorem 8. It does
not ask callers to construct `RandomizedLagrangeComponents`; instead it builds
the randomized quotient components from the paper formula
`q̂_i = q_i + v_{H_i} t_i` for the first `d - 1` components and the absorbing
final-component formula. Selector identities are derived from the product-form
coset selectors. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_constant_ne_zero :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        selector_constants final ≠ 0)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangePaperSelectorFromCosets
        (p := p) (e := e) cosets selector_constants)
      (paperRandomizedLagrangeComponents
        (p := p) (e := e) (H := H) (hdeg := hdeg)
        original_components randomizers cosets selector_constants
        h_randomizer_degree)
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (lagrangePaperSelectorIdentities_of_components_coset_vanishing
        (p := p) (e := e)
        (paperRandomizedLagrangeComponents
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          original_components randomizers cosets selector_constants
          h_randomizer_degree)
        cosets rfl h_constant_ne_zero) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_cosets
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound h_H_nonempty
    h_h_pos g cosets
    (paperRandomizedLagrangeComponents
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      original_components randomizers cosets selector_constants
      h_randomizer_degree)
    rfl h_constant_ne_zero h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the paper randomization formula and
selector normalization.

This variant replaces explicit nonzero normalization constants by the more
paper-native condition that each absorbing selector is normalized at some point
of its coset. The nonzero-constant obligation is derived internally. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula_normalized
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (original_components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_selector_normalized :
      ∀ (final : Fin d) (_h_final : ¬ final.val < d - 1),
        ∃ x : GaloisField p e,
          (lagrangePaperSelectorFromCosets
            (p := p) (e := e) cosets selector_constants final).eval x = 1)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangePaperSelectorFromCosets
        (p := p) (e := e) cosets selector_constants)
      (paperRandomizedLagrangeComponents
        (p := p) (e := e) (H := H) (hdeg := hdeg)
        original_components randomizers cosets selector_constants
        h_randomizer_degree)
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (lagrangePaperSelectorIdentities_of_components_coset_vanishing
        (p := p) (e := e)
        (paperRandomizedLagrangeComponents
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          original_components randomizers cosets selector_constants
          h_randomizer_degree)
        cosets rfl
        (fun final h_final =>
          let ⟨x, h_eval_one⟩ := h_selector_normalized final h_final
          lagrangePaperSelectorConstant_ne_zero_of_normalized_at
            (p := p) (e := e)
            (fun i => vanishingPolynomial p (cosets i))
            selector_constants final x h_eval_one)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound h_H_nonempty
    h_h_pos g original_components randomizers cosets selector_constants
    h_randomizer_degree
    (fun final h_final =>
      let ⟨x, h_eval_one⟩ := h_selector_normalized final h_final
      lagrangePaperSelectorConstant_ne_zero_of_normalized_at
        (p := p) (e := e)
        (fun i => vanishingPolynomial p (cosets i))
        selector_constants final x h_eval_one)
    h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from packaged paper Lagrange decomposition
data.

This is the highest-level paper-facing wrapper in this module. It consumes a
single `LagrangePaperDecompositionData` object containing the quotient
decomposition, cosets, selector constants, selector normalization, and
randomizers. The theorem then derives the randomized component package,
selector identities, first-correction data, and full projected transcript
distribution equality internally. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (data : LagrangePaperDecompositionData (p := p) (e := e) hdeg d)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      data.selectors
      (data.toRandomizedComponents (H := H))
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (data.selectorIdentities (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula_normalized
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound h_H_nonempty
    h_h_pos g data.original_components data.randomizers data.cosets
    data.selector_constants data.h_randomizer_degree data.h_selector_normalized
    h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the packaged paper coset facts.

This is a lower-level paper-facing entry point quantified over coset facts:
`facts` supplies global selector normalization, coset-wise quotient/component
agreement, and degree bounds; this theorem derives the decomposition package and
then applies the full distribution theorem. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_facts
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts :
      LagrangePaperCosetDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (facts.toDecompositionData randomizers h_randomizer_degree).selectors
      ((facts.toDecompositionData randomizers h_randomizer_degree).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((facts.toDecompositionData randomizers h_randomizer_degree).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound
    h_H_nonempty h_h_pos g
    (facts.toDecompositionData randomizers h_randomizer_degree)
    h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the paper-level coset selector package.

This wrapper matches the level of specificity in the paper's Lagrange
subsection: callers provide disjoint cosets, normalized product-form selectors,
coset-wise quotient/component agreement, and degree bounds. It does not require
a concrete subgroup model for the cosets. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_selector_data
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (selectorData :
      LagrangePaperCosetSelectorData
        (p := p) cosets selector_constants)
    (h_q_degree :
      q.degree < (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_decomp_degree :
      (∑ i : Fin d,
        (lagrangeBasePaperSelectorFromCosets
          (p := p) cosets selector_constants i).map
            (algebraMap (ZMod p) (GaloisField p e)) *
          components i).degree <
        (lagrangeCosetUnionImage (p := p) (e := e) cosets).card)
    (h_component_agree :
      ∀ i : Fin d, ∀ x ∈ cosets i,
        q.eval (algebraMap (ZMod p) (GaloisField p e) x) =
          (components i).eval (algebraMap (ZMod p) (GaloisField p e) x))
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      ((LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
        (p := p) (e := e) q components cosets selector_constants
        selectorData h_q_degree h_decomp_degree h_component_agree).toDecompositionData
          randomizers h_randomizer_degree).selectors
      (((LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
        (p := p) (e := e) q components cosets selector_constants
        selectorData h_q_degree h_decomp_degree h_component_agree).toDecompositionData
          randomizers h_randomizer_degree).toRandomizedComponents
            (H := H))
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      (((LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
        (p := p) (e := e) q components cosets selector_constants
        selectorData h_q_degree h_decomp_degree h_component_agree).toDecompositionData
          randomizers h_randomizer_degree).selectorIdentities
            (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_facts
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound h_H_nonempty
    h_h_pos g q components randomizers cosets selector_constants
    (LagrangePaperCosetDecompositionFacts.ofCosetSelectorData
      (p := p) (e := e) q components cosets selector_constants
      selectorData h_q_degree h_decomp_degree h_component_agree)
    h_randomizer_degree h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from the paper quotient decomposition
identity.

This is the long-form theorem behind the public paper-numbered alias
`theorem8_lagrange_modeled_hvzk`: callers provide the normalized product-form
selector data, the identity `q = Σᵢ L_{Hᵢ} · qᵢ`, and the quotient degree
bound. Coset-wise component agreement and the degree bound for the right-hand
side are derived from those inputs. -/
theorem lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (facts.toDecompositionData randomizers h_randomizer_degree).selectors
      ((facts.toDecompositionData randomizers h_randomizer_degree).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((facts.toDecompositionData randomizers h_randomizer_degree).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound
    h_H_nonempty h_h_pos g
    (facts.toDecompositionData randomizers h_randomizer_degree)
    h_shifted_disjoint h_d_pos

/-- Public paper-numbered alias for Lemma 5 / Theorem 8, at the modeled full
queried transcript level.

The paper keeps the Lagrange coset/decomposition data abstract. In Lean those
assumptions are bundled by `LagrangePaperQuotientDecompositionFacts`; this
theorem is the short, paper-facing name for
`lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts`. -/
theorem theorem8_lagrange_modeled_hvzk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
```

The previous long theorem-surface snippet reaches the public Theorem 8 alias. The smaller snippet below is the complete alias body, which is the declaration auditors should use as the top of the Lagrange path.

```bash
sed -n '5309,5368p' ZkStarks/Lemmas/Lagrange.lean
```

```output
theorem is the short, paper-facing name for
`lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts`. -/
theorem theorem8_lagrange_modeled_hvzk
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M d : ℕ)
    (_w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0)
    (g : GaloisField p e)
    (q : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e))
    (randomizers : Fin (d - 1) → Polynomial (ZMod p))
    (cosets : Fin d → Finset (ZMod p))
    (selector_constants : Fin d → ZMod p)
    (facts :
      LagrangePaperQuotientDecompositionFacts
        (p := p) (e := e) q components cosets selector_constants)
    (h_randomizer_degree : ∀ i : Fin (d - 1), (randomizers i).degree < hdeg)
    (h_shifted_disjoint : ∀ q ∈ qs.Q_F,
      g * q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_d_pos : 0 < d) :
    LagrangeFullProtocolZK
      p e H hdeg M d n_F n_D qs h_bound g
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQuerySet (p := p) (e := e) qs.Q_F qs.Q_D)
      (lagrangeFullWitnessQueryEmbeddingOfQuerySet
        (p := p) (e := e) g qs.Q_F qs.Q_D)
      (lagrangeFullQuotientQueryEmbeddingOfQuerySet
        (p := p) (e := e) qs.Q_F qs.Q_D)
      (facts.toDecompositionData randomizers h_randomizer_degree).selectors
      ((facts.toDecompositionData randomizers h_randomizer_degree).toRandomizedComponents
        (H := H))
      (lagrangeFullWitnessQuerySet_masking_budget_of_counts
        (p := p) (e := e) g qs.Q_F qs.Q_D
        qs.h_Q_F_card qs.h_Q_D_card h_full_bound)
      (lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
        (p := p) (e := e) H g qs.Q_F qs.Q_D
        qs.h_Q_F_disjoint qs.h_Q_D_disjoint h_shifted_disjoint)
      h_d_pos
      ((facts.toDecompositionData randomizers h_randomizer_degree).selectorIdentities
        (H := H)) :=
  lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_quotient_decomposition_facts
    p e H hdeg M d _w n_F n_D qs h_bound h_full_bound
    h_H_nonempty h_h_pos g q components randomizers cosets
    selector_constants facts h_randomizer_degree h_shifted_disjoint h_d_pos

/-- Theorem 8 full projected result from an existing Lagrange decomposition
record.

This adapter is useful when callers have already built a
`LagrangeDecomposition`: it converts the base-field selector normalization and
decomposition equality into `LagrangePaperDecompositionData`, provided the
selectors are identified with the paper product-form selectors
`L_i = c_i · ∏_{j≠i} v_{H_j}`. -/
```

## 8. Audit Checklist and Build Status
A quick audit checklist follows from the walkthrough:
- Start from `ZkStarks.paperFacingEntryPoints` and resolve each theorem alias.
- For Lemma 1 (Extension field evaluation), inspect `Prob/Uniform.lean` and `Lemmas/Evaluation.lean` first.
- For Protocol 1 (Toy IOP using FRI) / Theorem 4, inspect `Theorems/ToyZK.lean` and confirm the full witness-query theorem includes both `Q_F` and embedded `Q_D`.
- For Lemma 2 (Decoupling Lemma) / Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]), inspect the source-translation theorems and deterministic pushforward theorem in `Lemmas/Decoupling.lean`.
- For Protocol 3 (IOP for AIR using DEEP-ALI), inspect the packaged paper hypotheses `AIRPaperFieldSetup`, `AIRPaperQuerySetSetup`, and the public Theorem 6 alias.
- For Lemma 3 (Quotient components), inspect the quotient decomposition/recovery objects in `Lemmas/AIR.lean`, `Lemmas/AIRSemantics.lean`, and `Prob/AIRPaper.lean`.
- For Theorem 8, inspect `LagrangePaperQuotientDecompositionFacts` and `theorem8_lagrange_modeled_hvzk`.

```bash
lake build
```

```output
Build completed successfully (3142 jobs).
```
