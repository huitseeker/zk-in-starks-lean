module
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public section
@[expose] section

noncomputable section
open scoped BigOperators
open Polynomial

namespace ZkStarks

noncomputable local instance splittingFieldDecidableEq
    {F : Type*} [Field F] (P : Polynomial F) :
    DecidableEq P.SplittingField :=
  Classical.decEq _

noncomputable local instance algebraicClosureDecidableEq
    {F : Type*} [Field F] :
    DecidableEq (AlgebraicClosure F) :=
  Classical.decEq _

/-! # Protocol 3 (IOP for AIR using DEEP-ALI) Semantics

This module encodes the semantic content of Protocol 3 (IOP for AIR using DEEP-ALI)
from the paper:

- AIR constraint evaluators for the overall constraint
- the batched overall-constraint expression with challenge `λ`
- quotient witnesses carrying the protocol's quotient identity and decomposition
- the Layer 2 query transcript map for witness and quotient evaluations

This is a semantics layer, not a zero-knowledge proof. It intentionally stops short of
asserting that valid witnesses produce such quotient data or that the resulting transcript
laws are witness-independent.
-/

variable {p : ℕ} [Fact p.Prime]

/-- A vector of witness values over the ambient field. -/
abbrev WitnessValueVector (K : Type*) (M : ℕ) := Fin M → K

/-- A semantic AIR constraint evaluator.

This is the semantic replacement for the paper's multivariate polynomial
`P_i(s_i(X), w_1(X), ..., w_M(X), w_1(gX), ..., w_M(gX))`. We do not yet formalize
that multivariate syntax directly; instead we encode the evaluator that the quotient
semantics depends on. The paper's polynomial form, and the tie between it and
this evaluator, are given in `ZkStarks.Lemmas.AIRSatisfaction`. -/
structure AIRConstraintEvaluator (K : Type*) [Field K] (M : ℕ) where
  eval :
    K →
    K →
    WitnessValueVector K M →
    WitnessValueVector K M →
    K

/-- A semantic AIR constraint system carrying selector polynomials and evaluators. -/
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

This is the polynomial whose roots define the enlarged environment `\bar Q` in
the proof of Lemma 3 (Quotient components). The paper-specific sets `Q₁`, `Q₂`,
and `Q₃` are represented below by `airQ1`, `airQ2`, and `airQ3`. -/
def airEnvelopePolynomial
    (d_air : ℕ)
    (Q1 : Finset K)
    (Q2 Q3 : Finset (ZMod p)) :
    Polynomial K :=
  (∏ w ∈ Q1, (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) *
    (∏ x ∈ Q2, (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := K) x))) *
    (∏ x ∈ Q3, (Polynomial.X - Polynomial.C (embedBasePoint (K := K) x)))

/-- A quotient witness for Protocol 3 (IOP for AIR using DEEP-ALI).

This packages the semantic data for a quotient witness:
- an overall quotient polynomial `q(X)`
- the component polynomials `q_j(X)`
- the AIR identity `overallConstraint = Z_H * q`
- the decomposition `q(X) = Σ X^(j-1) q_j(X^d)`

`AIRSatisfaction.lean` constructs this witness from per-constraint AIR
satisfaction, using the residue-class split of the computed quotient. -/
-- span: paper=prot:deep_ali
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
  rw [qw.h_decomposition, Polynomial.eval_finsetSum]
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
    fri_values := fun x =>
      { witness_values := witnessEvalAt (K := K) w (embedBasePoint (K := K) x.1)
        quotient_values := fun j => (qw.components j).eval (embedBasePoint (K := K) x.1) } }

/-- **Quotient value determination from constraint**: When `Z_H(z) ≠ 0`, the quotient value
    at `z` is determined by the overall constraint value via division.

    This is a key step in the paper's transcript determination argument:
    1. Witness values determine the constraint by `overallConstraintAt_eq_fromWitnessValues`
    2. The constraint identity `overallConstraint = Z_H * quotient` holds (by `h_overall_constraint`)
    3. When `Z_H(z) ≠ 0`, we can divide to recover `quotient(z) = constraint(z) / Z_H(z)`

    **Side condition**: This requires the DEEP query `z` to be outside the trace domain.
    The paper ensures this by requiring `Q_F ⊆ F \ (H ∪ D)`. -/
lemma quotient_value_from_constraint
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (z : K)
    (h_Z_H_ne_zero : (vanishingPoly (embeddedTraceDomain (K := K) H)).eval z ≠ 0) :
    qw.quotient.eval z =
      overallConstraintAt (K := K) air g challenges w z /
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval z := by
  rw [qw.h_overall_constraint z]
  field_simp [h_Z_H_ne_zero]

-- ================================================================================
-- FFT/Coset Recovery Interface
-- ================================================================================

/-- The finite support `U = {ζ^i | i : Fin d}` generated by a primitive `d`-th root. -/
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

/-- Membership in the primitive-root support exhibits the power it indexes. -/
lemma exists_pow_eq_of_mem_primitiveRootSupport
    {d : ℕ} {ζ z : K}
    (hz : z ∈ primitiveRootSupport (K := K) d ζ) :
    ∃ i : Fin d, ζ ^ (i : ℕ) = z := by
  unfold primitiveRootSupport at hz
  simpa using Finset.mem_image.mp hz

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

/-- The Fourier identity used by inverse-DFT component recovery. -/
abbrev PrimitiveRootFourierOrthogonality (d : ℕ) (ζ : K) : Prop :=
  ∀ j k : Fin d,
    (∑ i : Fin d, (((ζ ^ (i : ℕ)) ^ j.1)⁻¹) * ((ζ ^ (i : ℕ)) ^ k.1)) =
      if j = k then (d : K) else 0

omit [DecidableEq K] in
/-- Primitive roots give Fourier orthogonality. Off the diagonal the summands
form a geometric progression whose ratio is a nontrivial d-th root of unity;
that ratio need not itself have order d. -/
lemma primitiveRootFourier_orthogonality
    {d : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0) :
    PrimitiveRootFourierOrthogonality (K := K) d ζ := by
  intro j k
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hd
  by_cases hjk : j = k
  · subst k
    simp [pow_ne_zero _ hζ0]
  · simp only [hjk, ↓reduceIte]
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
      intro ha
      dsimp [a] at ha
      have hzj : ζ ^ j.1 ≠ 0 := pow_ne_zero _ hζ0
      have hpow : ζ ^ k.1 = ζ ^ j.1 := by
        calc
          ζ ^ k.1 = (ζ ^ k.1 * (ζ ^ j.1)⁻¹) * (ζ ^ j.1) :=
            (inv_mul_cancel_right₀ hzj (ζ ^ k.1)).symm
          _ = 1 * ζ ^ j.1 := by rw [ha]
          _ = ζ ^ j.1 := one_mul _
      exact hjk (Fin.ext (hζ.pow_inj k.isLt j.isLt hpow)).symm
    rw [← Finset.sum_range, geom_sum_eq ha_ne_one, ha_pow, sub_self, zero_div]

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
      simp_rw [horth]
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

/-- Coset recovery data for Lemma 3. It recovers the component tuple at `z^d`
from the quotient values on `z · U`. The primitive-root construction above
proves this property by inverse DFT and supplies this interface to the query
reconstruction argument. -/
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
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F) :
    FFTCosetRecoveryInterface (K := K) air H g w challenges qw Q_F where
  U := fft.support
  h_roots_of_unity := fft.support_roots_of_unity
  recoverComponents := fun z values => fft.recoverComponents z values
  h_recovers_components := by
    intro z hzQ
    exact fft.recovers_components air H g w challenges qw Q_F hzQ

/-- DEEP quotient components are recovered from constraint-derived quotient values on the
primitive-root coset.

For each coset point `z * u`, the overall constraint identity gives
`q(z * u) = overallConstraintAt(z * u) / Z_H(z * u)` when the vanishing polynomial is
nonzero there. Feeding these derived quotient values into the concrete FFT recovery
algorithm yields the DEEP transcript component tuple. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.recovers_components_from_constraints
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
    (hzQ : z ∈ Q_F)
    (h_vanishing_ne_zero :
      ∀ u : fft.support,
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1) ≠ 0) :
    fft.recoverComponents z
        (fun u =>
          overallConstraintAt (K := K) air g challenges w (z * u.1) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
      fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
  have h_values :
      (fun u : fft.support =>
          overallConstraintAt (K := K) air g challenges w (z * u.1) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
        (fun u : fft.support => qw.quotient.eval (z * u.1)) := by
    funext u
    exact (quotient_value_from_constraint
      (K := K) air H g w challenges qw (z * u.1) (h_vanishing_ne_zero u)).symm
  calc
    fft.recoverComponents z
        (fun u =>
          overallConstraintAt (K := K) air g challenges w (z * u.1) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
        fft.recoverComponents z (fun u : fft.support => qw.quotient.eval (z * u.1)) := by
      exact congrArg (fft.recoverComponents z) h_values
    _ = fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
      exact fft.recovers_components air H g w challenges qw Q_F hzQ

/-- Arbitrary-base version of
`PrimitiveRootFFTCosetRecoveryInterface.recovers_components_from_constraints`. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.recovers_components_from_constraints_at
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
    (hz : z ≠ 0)
    (h_vanishing_ne_zero :
      ∀ u : fft.support,
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1) ≠ 0) :
    fft.recoverComponents z
        (fun u =>
          overallConstraintAt (K := K) air g challenges w (z * u.1) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
      fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
  have h_values :
      (fun u : fft.support =>
          overallConstraintAt (K := K) air g challenges w (z * u.1) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
        (fun u : fft.support => qw.quotient.eval (z * u.1)) := by
    funext u
    exact (quotient_value_from_constraint
      (K := K) air H g w challenges qw (z * u.1) (h_vanishing_ne_zero u)).symm
  calc
    fft.recoverComponents z
        (fun u =>
          overallConstraintAt (K := K) air g challenges w (z * u.1) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
        fft.recoverComponents z (fun u : fft.support => qw.quotient.eval (z * u.1)) := by
      exact congrArg (fft.recoverComponents z) h_values
    _ = fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
      exact fft.recovers_components_at air H g w challenges qw Q_F hz

/-- Same reconstruction statement using the value-level constraint evaluator. This is the
form closest to the paper's determinism argument: if witness values on `Qbar` provide the
two vectors at `x` and `g*x`, then the constraint value, quotient coset values, and DEEP
component tuple are determined. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.recovers_components_from_witness_values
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
    (hzQ : z ∈ Q_F)
    (h_vanishing_ne_zero :
      ∀ u : fft.support,
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1) ≠ 0) :
    fft.recoverComponents z
        (fun u =>
          overallConstraintFromWitnessValues (K := K) air challenges (z * u.1)
              (witnessEvalAt (K := K) w (z * u.1))
              (shiftedWitnessEvalAt (K := K) g w (z * u.1)) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
      fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
  simpa [overallConstraintAt_eq_fromWitnessValues]
    using fft.recovers_components_from_constraints
      air H g w challenges qw Q_F hzQ h_vanishing_ne_zero

/-- Arbitrary-base version of
`PrimitiveRootFFTCosetRecoveryInterface.recovers_components_from_witness_values`. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.recovers_components_from_witness_values_at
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
    (hz : z ≠ 0)
    (h_vanishing_ne_zero :
      ∀ u : fft.support,
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1) ≠ 0) :
    fft.recoverComponents z
        (fun u =>
          overallConstraintFromWitnessValues (K := K) air challenges (z * u.1)
              (witnessEvalAt (K := K) w (z * u.1))
              (shiftedWitnessEvalAt (K := K) g w (z * u.1)) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1)) =
      fun j => (qw.components j).eval (z ^ air.reducedDegree) := by
  simpa [overallConstraintAt_eq_fromWitnessValues]
    using fft.recovers_components_from_constraints_at
      air H g w challenges qw Q_F hz h_vanishing_ne_zero

/-- Transcript-facing form of the DEEP quotient reconstruction theorem.

The quotient component field of the actual Layer 2 DEEP transcript equals the concrete
FFT recovery applied to quotient values derived from AIR constraints on the coset. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.deep_transcript_quotient_values_from_constraints
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F)
    (z : Q_F)
    (h_vanishing_ne_zero :
      ∀ u : fft.support,
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z.1 * u.1) ≠ 0) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values z).quotient_values =
      fft.recoverComponents z.1
        (fun u =>
          overallConstraintAt (K := K) air g challenges w (z.1 * u.1) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z.1 * u.1)) := by
  exact (fft.recovers_components_from_constraints
    air H g w challenges qw Q_F z.2 h_vanishing_ne_zero).symm

/-- Transcript-facing form using the value-level constraint evaluator. -/
lemma PrimitiveRootFFTCosetRecoveryInterface.deep_transcript_quotient_values_from_witness_values
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F)
    (z : Q_F)
    (h_vanishing_ne_zero :
      ∀ u : fft.support,
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z.1 * u.1) ≠ 0) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values z).quotient_values =
      fft.recoverComponents z.1
        (fun u =>
          overallConstraintFromWitnessValues (K := K) air challenges (z.1 * u.1)
              (witnessEvalAt (K := K) w (z.1 * u.1))
              (shiftedWitnessEvalAt (K := K) g w (z.1 * u.1)) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z.1 * u.1)) := by
  exact (fft.recovers_components_from_witness_values
    air H g w challenges qw Q_F z.2 h_vanishing_ne_zero).symm

/-- Data needed to reconstruct all DEEP-query transcript fields from witness values on
an enlarged environment `Qbar`.

The fields are exactly the paper-side membership/nonzero facts needed for this part:
query bases, shifted query bases, quotient coset points, and shifted quotient coset points
must lie in `Qbar`, and the vanishing polynomial must be nonzero on the quotient coset. -/
structure AIRDeepCosetReconstructionData
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset K) where
  Qbar : Finset K
  fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F
  h_query_mem : ∀ z : K, z ∈ Q_F → z ∈ Qbar
  h_shifted_query_mem : ∀ z : K, z ∈ Q_F → (embedBasePoint (K := K) g) * z ∈ Qbar
  h_coset_mem : ∀ z : K, z ∈ Q_F → ∀ u : fft.support, z * u.1 ∈ Qbar
  h_shifted_coset_mem :
    ∀ z : K, z ∈ Q_F → ∀ u : fft.support,
      (embedBasePoint (K := K) g) * (z * u.1) ∈ Qbar
  h_vanishing_ne_zero :
    ∀ z : K, z ∈ Q_F → ∀ u : fft.support,
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1) ≠ 0

/-- Reconstruct the DEEP-query part of the transcript from witness values on `Qbar`. -/
def reconstructDeepQueryValuesFromQbar
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (Q_F : Finset K)
    (data : AIRDeepCosetReconstructionData (K := K) air H g Q_F)
    (oracle : data.Qbar → WitnessValueVector K M)
    (z : Q_F) :
    AIRDeepQueryValues K M air.reducedDegree :=
  { witness_values :=
      oracle ⟨z.1, data.h_query_mem z.1 z.2⟩
    shifted_witness_values :=
      oracle ⟨(embedBasePoint (K := K) g) * z.1, data.h_shifted_query_mem z.1 z.2⟩
    quotient_values :=
      data.fft.recoverComponents z.1
        (fun u =>
          overallConstraintFromWitnessValues (K := K) air challenges (z.1 * u.1)
              (oracle ⟨z.1 * u.1, data.h_coset_mem z.1 z.2 u⟩)
              (oracle ⟨(embedBasePoint (K := K) g) * (z.1 * u.1),
                data.h_shifted_coset_mem z.1 z.2 u⟩) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z.1 * u.1)) }

/-- Reconstruct all DEEP-query transcript values from witness values on `Qbar`. -/
def reconstructDeepTranscriptFromQbar
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (Q_F : Finset K)
    (data : AIRDeepCosetReconstructionData (K := K) air H g Q_F)
    (oracle : data.Qbar → WitnessValueVector K M) :
    Q_F → AIRDeepQueryValues K M air.reducedDegree :=
  fun z =>
    reconstructDeepQueryValuesFromQbar
      (K := K) air H g challenges Q_F data oracle z

/-- The `Qbar` reconstruction map recovers the actual DEEP query transcript for the real
witness-evaluation oracle. -/
lemma reconstructDeepQueryValuesFromQbar_correct
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRDeepCosetReconstructionData (K := K) air H g Q_F)
    (z : Q_F) :
    reconstructDeepQueryValuesFromQbar
        (K := K) air H g challenges Q_F data
        (fun x => witnessEvalAt (K := K) w x.1) z =
      (layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values z := by
  ext j
  · rfl
  · rfl
  · exact congr_fun
      (data.fft.recovers_components_from_witness_values
        air H g w challenges qw Q_F z.2 (data.h_vanishing_ne_zero z.1 z.2)) j

/-- The reconstructed DEEP-query transcript function agrees with the DEEP part of the
actual Layer 2 transcript for the real witness-evaluation oracle. -/
lemma reconstructDeepTranscriptFromQbar_correct
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRDeepCosetReconstructionData (K := K) air H g Q_F) :
    reconstructDeepTranscriptFromQbar
        (K := K) air H g challenges Q_F data
        (fun x => witnessEvalAt (K := K) w x.1) =
      (layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values := by
  funext z
  exact reconstructDeepQueryValuesFromQbar_correct
    (K := K) air H g w challenges qw Q_F Q_D data z

/-- Data needed to reconstruct the FRI/in-domain query transcript fields from witness
values on an enlarged environment `Qbar`.

For each `x ∈ Q_D`, the data chooses a coset base `y` with `y^d = embed(x)`.
The quotient tuple `(q_j(embed(x)))_j` is then recovered from quotient values on
`y · U` using the same primitive-root FFT inversion as the DEEP side. -/
structure AIRFRICosetReconstructionData
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  Qbar : Finset K
  fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F
  rootBase : Q_D → K
  h_root_pow : ∀ x : Q_D, (rootBase x) ^ air.reducedDegree = embedBasePoint (K := K) x.1
  h_root_nonzero : ∀ x : Q_D, rootBase x ≠ 0
  h_query_mem : ∀ x : Q_D, embedBasePoint (K := K) x.1 ∈ Qbar
  h_coset_mem : ∀ x : Q_D, ∀ u : fft.support, rootBase x * u.1 ∈ Qbar
  h_shifted_coset_mem :
    ∀ x : Q_D, ∀ u : fft.support,
      (embedBasePoint (K := K) g) * (rootBase x * u.1) ∈ Qbar
  h_vanishing_ne_zero :
    ∀ x : Q_D, ∀ u : fft.support,
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (rootBase x * u.1) ≠ 0

/-- Reconstruct one FRI/in-domain query value from witness values on `Qbar`. -/
def reconstructFRIQueryValuesFromQbar
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRFRICosetReconstructionData (K := K) air H g Q_F Q_D)
    (oracle : data.Qbar → WitnessValueVector K M)
    (x : Q_D) :
    AIRFRIQueryValues K M air.reducedDegree :=
  { witness_values :=
      oracle ⟨embedBasePoint (K := K) x.1, data.h_query_mem x⟩
    quotient_values :=
      data.fft.recoverComponents (data.rootBase x)
        (fun u =>
          overallConstraintFromWitnessValues (K := K) air challenges (data.rootBase x * u.1)
              (oracle ⟨data.rootBase x * u.1, data.h_coset_mem x u⟩)
              (oracle ⟨(embedBasePoint (K := K) g) * (data.rootBase x * u.1),
                data.h_shifted_coset_mem x u⟩) /
            (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (data.rootBase x * u.1)) }

/-- Reconstruct all FRI/in-domain query transcript values from witness values on `Qbar`. -/
def reconstructFRITranscriptFromQbar
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRFRICosetReconstructionData (K := K) air H g Q_F Q_D)
    (oracle : data.Qbar → WitnessValueVector K M) :
    Q_D → AIRFRIQueryValues K M air.reducedDegree :=
  fun x =>
    reconstructFRIQueryValuesFromQbar
      (K := K) air H g challenges Q_F Q_D data oracle x

/-- The `Qbar` reconstruction map recovers the actual FRI/in-domain query transcript for
the real witness-evaluation oracle. -/
lemma reconstructFRIQueryValuesFromQbar_correct
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRFRICosetReconstructionData (K := K) air H g Q_F Q_D)
    (x : Q_D) :
    reconstructFRIQueryValuesFromQbar
        (K := K) air H g challenges Q_F Q_D data
        (fun y => witnessEvalAt (K := K) w y.1) x =
      (layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).fri_values x := by
  ext j
  · rfl
  · have h_recover :=
      data.fft.recovers_components_from_witness_values_at
        air H g w challenges qw Q_F
        (data.h_root_nonzero x)
        (data.h_vanishing_ne_zero x)
    have h_eval :
        (fun j => (qw.components j).eval ((data.rootBase x) ^ air.reducedDegree)) =
          fun j => (qw.components j).eval (embedBasePoint (K := K) x.1) := by
      funext j
      rw [data.h_root_pow x]
    exact congr_fun (h_recover.trans h_eval) j

/-- The reconstructed FRI/in-domain transcript function agrees with the FRI part of the
actual Layer 2 transcript for the real witness-evaluation oracle. -/
lemma reconstructFRITranscriptFromQbar_correct
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRFRICosetReconstructionData (K := K) air H g Q_F Q_D) :
    reconstructFRITranscriptFromQbar
        (K := K) air H g challenges Q_F Q_D data
        (fun y => witnessEvalAt (K := K) w y.1) =
      (layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).fri_values := by
  funext x
  exact reconstructFRIQueryValuesFromQbar_correct
    (K := K) air H g w challenges qw Q_F Q_D data x

/-- Combined data needed to reconstruct the full Layer 2 query transcript from witness
values on one common enlarged environment `Qbar`.

The structure intentionally keeps every side condition explicit:
- DEEP query and shifted-query membership in `Qbar`,
- DEEP quotient coset membership and nonvanishing,
- FRI query membership in `Qbar`,
- a chosen `d`-th root coset for each `x ∈ Q_D`,
- FRI quotient coset membership and nonvanishing. -/
structure AIRLayerTwoCosetReconstructionData
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  Qbar : Finset K
  fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F
  h_deep_query_mem : ∀ z : K, z ∈ Q_F → z ∈ Qbar
  h_deep_shifted_query_mem : ∀ z : K, z ∈ Q_F → (embedBasePoint (K := K) g) * z ∈ Qbar
  h_deep_coset_mem : ∀ z : K, z ∈ Q_F → ∀ u : fft.support, z * u.1 ∈ Qbar
  h_deep_shifted_coset_mem :
    ∀ z : K, z ∈ Q_F → ∀ u : fft.support,
      (embedBasePoint (K := K) g) * (z * u.1) ∈ Qbar
  h_deep_vanishing_ne_zero :
    ∀ z : K, z ∈ Q_F → ∀ u : fft.support,
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1) ≠ 0
  friRootBase : Q_D → K
  h_fri_root_pow :
    ∀ x : Q_D, (friRootBase x) ^ air.reducedDegree = embedBasePoint (K := K) x.1
  h_fri_root_nonzero : ∀ x : Q_D, friRootBase x ≠ 0
  h_fri_query_mem : ∀ x : Q_D, embedBasePoint (K := K) x.1 ∈ Qbar
  h_fri_coset_mem : ∀ x : Q_D, ∀ u : fft.support, friRootBase x * u.1 ∈ Qbar
  h_fri_shifted_coset_mem :
    ∀ x : Q_D, ∀ u : fft.support,
      (embedBasePoint (K := K) g) * (friRootBase x * u.1) ∈ Qbar
  h_fri_vanishing_ne_zero :
    ∀ x : Q_D, ∀ u : fft.support,
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (friRootBase x * u.1) ≠ 0

/-- Primitive FFT support and invertible reduced degree in the ambient field. -/
structure AIRPrimitiveRootFFTEnvironment
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (Q_F : Finset K) where
  ζ : K
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree
  h_degree_nonzero : (air.reducedDegree : K) ≠ 0
  h_query_nonzero : ∀ z ∈ Q_F, z ≠ 0

/-- The primitive FFT environment supplies the concrete FFT recovery interface. -/
def AIRPrimitiveRootFFTEnvironment.toFFTInterface
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {Q_F : Finset K}
    (fftEnv : AIRPrimitiveRootFFTEnvironment (K := K) air Q_F) :
    PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F where
  ζ := fftEnv.ζ
  h_primitive := fftEnv.h_primitive
  h_degree_nonzero := fftEnv.h_degree_nonzero
  h_query_nonzero := fftEnv.h_query_nonzero

/-- For each `x ∈ Q_D`, choose a nonzero `d`-th root of `embed(x)`. -/
structure AIRFRIRootBaseEnvironment
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (Q_D : Finset (ZMod p)) where
  rootBase : Q_D → K
  h_root_pow : ∀ x : Q_D, (rootBase x) ^ air.reducedDegree = embedBasePoint (K := K) x.1
  h_root_nonzero : ∀ x : Q_D, rootBase x ≠ 0

omit [DecidableEq K] in
/-- A `d`-th root of a nonzero value is nonzero when `d ≠ 0`. -/
lemma rootBase_nonzero_of_pow_eq_nonzero
    {d : ℕ}
    (h_d_ne_zero : d ≠ 0)
    {y target : K}
    (h_pow : y ^ d = target)
    (h_target_ne_zero : target ≠ 0) :
    y ≠ 0 := by
  intro hy
  apply h_target_ne_zero
  rw [← h_pow, hy, zero_pow h_d_ne_zero]

/-- Construct FRI root-base data from `d`-th root equations and nonzero target points. -/
def AIRFRIRootBaseEnvironment.ofNonzeroTargets
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (Q_D : Finset (ZMod p))
    (rootBase : Q_D → K)
    (h_degree_ne_zero : air.reducedDegree ≠ 0)
    (h_root_pow : ∀ x : Q_D, (rootBase x) ^ air.reducedDegree = embedBasePoint (K := K) x.1)
    (h_target_nonzero : ∀ x : Q_D, embedBasePoint (K := K) x.1 ≠ 0) :
    AIRFRIRootBaseEnvironment (K := K) air Q_D where
  rootBase := rootBase
  h_root_pow := h_root_pow
  h_root_nonzero := by
    intro x
    exact rootBase_nonzero_of_pow_eq_nonzero
      (K := K) h_degree_ne_zero (h_root_pow x) (h_target_nonzero x)

/-- Membership and nonvanishing facts supplied by the paper's enlarged environment
`Qbar` in the chosen ambient/splitting field. -/
structure AIRLayerTwoQbarCompatibility
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (fft : PrimitiveRootFFTCosetRecoveryInterface (K := K) air Q_F)
    (friRoots : AIRFRIRootBaseEnvironment (K := K) air Q_D) where
  Qbar : Finset K
  h_deep_query_mem : ∀ z : K, z ∈ Q_F → z ∈ Qbar
  h_deep_shifted_query_mem : ∀ z : K, z ∈ Q_F → (embedBasePoint (K := K) g) * z ∈ Qbar
  h_deep_coset_mem : ∀ z : K, z ∈ Q_F → ∀ u : fft.support, z * u.1 ∈ Qbar
  h_deep_shifted_coset_mem :
    ∀ z : K, z ∈ Q_F → ∀ u : fft.support,
      (embedBasePoint (K := K) g) * (z * u.1) ∈ Qbar
  h_deep_vanishing_ne_zero :
    ∀ z : K, z ∈ Q_F → ∀ u : fft.support,
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (z * u.1) ≠ 0
  h_fri_query_mem : ∀ x : Q_D, embedBasePoint (K := K) x.1 ∈ Qbar
  h_fri_coset_mem : ∀ x : Q_D, ∀ u : fft.support, friRoots.rootBase x * u.1 ∈ Qbar
  h_fri_shifted_coset_mem :
    ∀ x : Q_D, ∀ u : fft.support,
      (embedBasePoint (K := K) g) * (friRoots.rootBase x * u.1) ∈ Qbar
  h_fri_vanishing_ne_zero :
    ∀ x : Q_D, ∀ u : fft.support,
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval (friRoots.rootBase x * u.1) ≠ 0

/-- Assemble the five blocker interfaces into the single reconstruction datum consumed by
`airTranscriptDeterminedByCosetReconstructionData`. -/
def AIRLayerTwoCosetReconstructionData.ofEnvironments
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (fftEnv : AIRPrimitiveRootFFTEnvironment (K := K) air Q_F)
    (friRoots : AIRFRIRootBaseEnvironment (K := K) air Q_D)
    (qbarCompat : AIRLayerTwoQbarCompatibility
      (K := K) air H g Q_F Q_D fftEnv.toFFTInterface friRoots) :
    AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D where
  Qbar := qbarCompat.Qbar
  fft := fftEnv.toFFTInterface
  h_deep_query_mem := qbarCompat.h_deep_query_mem
  h_deep_shifted_query_mem := qbarCompat.h_deep_shifted_query_mem
  h_deep_coset_mem := qbarCompat.h_deep_coset_mem
  h_deep_shifted_coset_mem := qbarCompat.h_deep_shifted_coset_mem
  h_deep_vanishing_ne_zero := qbarCompat.h_deep_vanishing_ne_zero
  friRootBase := friRoots.rootBase
  h_fri_root_pow := friRoots.h_root_pow
  h_fri_root_nonzero := friRoots.h_root_nonzero
  h_fri_query_mem := qbarCompat.h_fri_query_mem
  h_fri_coset_mem := qbarCompat.h_fri_coset_mem
  h_fri_shifted_coset_mem := qbarCompat.h_fri_shifted_coset_mem
  h_fri_vanishing_ne_zero := qbarCompat.h_fri_vanishing_ne_zero

/-- Extract the DEEP reconstruction datum from full Layer 2 reconstruction data. -/
def AIRLayerTwoCosetReconstructionData.toDeepData
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D) :
    AIRDeepCosetReconstructionData (K := K) air H g Q_F where
  Qbar := data.Qbar
  fft := data.fft
  h_query_mem := data.h_deep_query_mem
  h_shifted_query_mem := data.h_deep_shifted_query_mem
  h_coset_mem := data.h_deep_coset_mem
  h_shifted_coset_mem := data.h_deep_shifted_coset_mem
  h_vanishing_ne_zero := data.h_deep_vanishing_ne_zero

/-- Extract the FRI reconstruction datum from full Layer 2 reconstruction data. -/
def AIRLayerTwoCosetReconstructionData.toFRIData
    {M C : ℕ}
    {air : AIRConstraintSystem p K M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset K}
    {Q_D : Finset (ZMod p)}
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D) :
    AIRFRICosetReconstructionData (K := K) air H g Q_F Q_D where
  Qbar := data.Qbar
  fft := data.fft
  rootBase := data.friRootBase
  h_root_pow := data.h_fri_root_pow
  h_root_nonzero := data.h_fri_root_nonzero
  h_query_mem := data.h_fri_query_mem
  h_coset_mem := data.h_fri_coset_mem
  h_shifted_coset_mem := data.h_fri_shifted_coset_mem
  h_vanishing_ne_zero := data.h_fri_vanishing_ne_zero

/-- Reconstruct the full Layer 2 query transcript from witness values on `Qbar`. -/
def reconstructLayerTwoTranscriptFromQbar
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D)
    (oracle : data.Qbar → WitnessValueVector K M) :
    AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D :=
  { deep_values :=
      reconstructDeepTranscriptFromQbar
        (K := K) air H g challenges Q_F data.toDeepData oracle
    fri_values :=
      reconstructFRITranscriptFromQbar
        (K := K) air H g challenges Q_F Q_D data.toFRIData oracle }

/-- The full Layer 2 reconstruction map recovers the actual transcript for the real
witness-evaluation oracle. -/
lemma reconstructLayerTwoTranscriptFromQbar_correct
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (data : AIRLayerTwoCosetReconstructionData (K := K) air H g Q_F Q_D) :
    reconstructLayerTwoTranscriptFromQbar
        (K := K) air H g challenges Q_F Q_D data
      (fun y => witnessEvalAt (K := K) w y.1) =
      layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D := by
  apply AIRLayerTwoQueryTranscript.ext
  · exact reconstructDeepTranscriptFromQbar_correct
      (K := K) air H g w challenges qw Q_F Q_D data.toDeepData
  · exact reconstructFRITranscriptFromQbar_correct
      (K := K) air H g w challenges qw Q_F Q_D data.toFRIData

end AmbientField

end ZkStarks
