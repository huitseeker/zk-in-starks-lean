module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public section
@[expose] section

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