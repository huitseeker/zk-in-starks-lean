module
public import ZkStarks.ExtensionField
public import ZkStarks.Lemmas.CanonicalMasking
public import Mathlib.Algebra.Order.Floor.Div
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal
open Polynomial

namespace ZkStarks

/-! # Canonical quotient decomposition

The polynomial identity and adjacent masks here follow the paper's canonical
quotient decomposition. `CanonicalMasking` proves cross-family opening
indistinguishability, and `CanonicalAIRIntegration` connects those openings to
an honest AIR prover.
-/

/-- The paper's block size, using ceiling division for the quotient freedom. -/
def canonicalBlockSize (N h n : ℕ) : ℕ := N + ((n + 2) * h) ⌈/⌉ (n + 1)

lemma canonicalBlockSize_covers_quotient (N h n : ℕ) :
    (n + 1) * N + (n + 2) * h ≤ canonicalBlockSize N h n * (n + 1) := by
  have hb : (n + 2) * h ≤ (n + 1) * (((n + 2) * h) ⌈/⌉ (n + 1)) := by
    simpa only [smul_eq_mul] using
      (le_smul_ceilDiv (a := n + 1) (b := (n + 2) * h) (by omega))
  unfold canonicalBlockSize
  nlinarith

lemma canonicalBlockSize_covers_witness (N h n : ℕ) : N + h ≤ canonicalBlockSize N h n := by
  have hb : (n + 2) * h ≤ (n + 1) * (((n + 2) * h) ⌈/⌉ (n + 1)) := by
    simpa only [smul_eq_mul] using
      (le_smul_ceilDiv (a := n + 1) (b := (n + 2) * h) (by omega))
  have hc : h ≤ ((n + 2) * h) ⌈/⌉ (n + 1) := by
    by_contra! hc
    have hlt := Nat.mul_lt_mul_of_pos_left hc (by omega : 0 < n + 1)
    have hle : (n + 1) * h ≤ (n + 2) * h := Nat.mul_le_mul_right h (by omega)
    exact not_lt_of_ge hb (hlt.trans_le hle)
  exact Nat.add_le_add_left hc N

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]

section CanonicalSetup

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {d : ℕ}              -- Reduced degree

/-- The right-hand side of Equation (8),
`Σᵢ X^(k̂ * i) * qᵢ(X)`. -/
-- span: paper=e:quotient:canonical
def canonicalDecompositionPolynomial
    (blockSize : ℕ)
    (components : Fin d → Polynomial (GaloisField p e)) :
    Polynomial (GaloisField p e) :=
  ∑ i : Fin d, Polynomial.X ^ (blockSize * i.1) * components i

/-- The paper's canonical decomposition with `d` consecutive coefficient
blocks of size `blockSize`. -/
structure CanonicalDecomposition (blockSize : ℕ) where
  /-- The quotient polynomial `q(X)`. -/
  q : Polynomial (GaloisField p e)
  /-- The `d` consecutive canonical components. -/
  components : Fin d → Polynomial (GaloisField p e)
  /-- Equation (8). -/
  h_decomposition :
    q = canonicalDecompositionPolynomial blockSize components
  /-- Each component has degree below the common block size. -/
  h_component_degree : ∀ i : Fin d, (components i).degree < blockSize

/-- The left component index affected by randomizer `i`. -/
def canonicalRandomizerLeftIndex (i : Fin (d - 1)) : Fin d :=
  ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩

/-- The right component index affected by randomizer `i`. -/
def canonicalRandomizerRightIndex (i : Fin (d - 1)) : Fin d :=
  ⟨i.1 + 1, by omega⟩

/-- One adjacent randomization step from the paper. It adds `X^k̂ * tᵢ` to
component `i` and subtracts the same `tᵢ` from component `i + 1`. -/
-- span: paper=eq:canonical:randomized-quotients
def canonicalRandomizationStep
    (blockSize : ℕ)
    (i : Fin (d - 1))
    (randomizer : Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e)) :
    Fin d → Polynomial (GaloisField p e) :=
  fun j =>
    components j +
      (if j = canonicalRandomizerLeftIndex i then
        Polynomial.X ^ blockSize * randomizer else 0) -
      (if j = canonicalRandomizerRightIndex i then randomizer else 0)

/-- The randomized components in Equation (9), obtained by applying every
adjacent randomizer once in component order. -/
-- span: paper=e:zk:quotient:canonical
def canonicalRandomizedComponents
    (blockSize : ℕ)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e)) :
    Fin d → Polynomial (GaloisField p e) :=
  match d with
  | 0 => components
  | _ + 1 => canonicalMaskValues (Polynomial.X ^ blockSize) components randomizers

omit [Fact (e > 0)] in
/-- The full canonical randomization from Equation (9) preserves Equation (8). -/
theorem canonicalDecompositionPolynomial_randomizedComponents
    (blockSize : ℕ)
    (randomizers : Fin (d - 1) → Polynomial (GaloisField p e))
    (components : Fin d → Polynomial (GaloisField p e)) :
    canonicalDecompositionPolynomial blockSize
        (canonicalRandomizedComponents blockSize randomizers components) =
      canonicalDecompositionPolynomial blockSize components := by
  cases d with
  | zero => rfl
  | succ n =>
      simpa [canonicalRandomizedComponents, canonicalDecompositionPolynomial,
        canonicalValueSum, pow_mul] using
        canonicalValueSum_mask (Polynomial.X ^ blockSize) components randomizers

/-- Equations (9) and (10), including the trace-size upper bound. -/
structure CanonicalMaskingBounds
    (extensionDegree n_F n_D quotientFreedom witnessFreedom traceSize : ℕ) : Prop where
  /-- `n_F + n_D ≤ h_p`. -/
  quotient : n_F + n_D ≤ quotientFreedom
  /-- `2 * (e * n_F + n_D) ≤ h`. -/
  witness : 2 * (extensionDegree * n_F + n_D) ≤ witnessFreedom
  /-- `h ≤ |H|`. -/
  trace : witnessFreedom ≤ traceSize

end CanonicalSetup

end ZkStarks
