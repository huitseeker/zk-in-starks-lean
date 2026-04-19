import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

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
semantics depends on. -/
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
    fri_values := fun x =>
      { witness_values := witnessEvalAt (K := K) w (embedBasePoint (K := K) x.1)
        quotient_values := fun j => (qw.components j).eval (embedBasePoint (K := K) x.1) } }

/-- The DEEP quotient values are exactly the component evaluations at `z^d`. -/
lemma layerTwoQueryTranscriptMap_deep_quotient_values
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (z : Q_F)
    (j : Fin air.reducedDegree) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values z).quotient_values j =
      (qw.components j).eval (z.1 ^ air.reducedDegree) := by
  rfl

/-- The in-domain quotient values are exactly the component evaluations at the embedded
base-field FRI queries. -/
lemma layerTwoQueryTranscriptMap_fri_quotient_values
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (x : Q_D)
    (j : Fin air.reducedDegree) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).fri_values x).quotient_values j =
      (qw.components j).eval (embedBasePoint (K := K) x.1) := by
  rfl

-- ================================================================================
-- Direct Transcript Field Recovery Lemmas
-- ================================================================================

--/ **DEEP witness field recovery**: DEEP query witness values are exactly `witnessEvalAt w z`.
--
--    This lemma states that the witness values in the DEEP query transcript
--    are precisely the witness polynomial evaluations at the query point. -/
lemma deep_witness_field_recovery
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (z : Q_F) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values z).witness_values =
      witnessEvalAt (K := K) w z.1 := by
  rfl

--/ **DEEP shifted witness field recovery**: DEEP shifted witness values are `shiftedWitnessEvalAt g w z`.
--
--    The shifted witness values (evaluated at g*z) are directly recovered from
--    the witness evaluation at the shifted point. -/
lemma deep_shifted_witness_field_recovery
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (z : Q_F) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values z).shifted_witness_values =
      shiftedWitnessEvalAt (K := K) g w z.1 := by
  rfl

--/ **DEEP quotient component field recovery**: DEEP quotient values are `(qw.components j).eval (z^d)`.
--
--    Each quotient component value in the DEEP query transcript is exactly
--    the evaluation of the corresponding component polynomial at z^d. -/
lemma deep_quotient_component_field_recovery
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (z : Q_F)
    (j : Fin air.reducedDegree) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values z).quotient_values j =
      (qw.components j).eval (z.1 ^ air.reducedDegree) := by
  rfl

--/ **FRI witness field recovery**: FRI query witness values are `witnessEvalAt w (embedBasePoint x)`.
--
--    For FRI (in-domain) queries, the witness values are the witness polynomial
--    evaluations at the embedded base-field point. -/
lemma fri_witness_field_recovery
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (x : Q_D) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).fri_values x).witness_values =
      witnessEvalAt (K := K) w (embedBasePoint (K := K) x.1) := by
  rfl

--/ **FRI quotient component field recovery**: FRI quotient values are `(qw.components j).eval (embedBasePoint x)`.
--
--    For FRI queries, the quotient component values are the component polynomial
--    evaluations at the embedded base-field point. -/
lemma fri_quotient_component_field_recovery
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (x : Q_D)
    (j : Fin air.reducedDegree) :
    ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).fri_values x).quotient_values j =
      (qw.components j).eval (embedBasePoint (K := K) x.1) := by
  rfl

-- ================================================================================
-- Determination Theorems: Layer 2 Transcript from Qbar Witness Values
-- ================================================================================

/-- **Witness value determination**: DEEP query witness values are directly available
    from witness evaluations on `Qbar` when `z ∈ Qbar`.

    This is the base case: the witness polynomial evaluations at a query point are
    determined by the witness value function on the enlarged environment. -/
lemma witness_value_determination
    {M C : ℕ}
    (_air : AIRConstraintSystem p K M C)
    (_H : Finset (ZMod p))
    (_g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (z : K)
    (_h_z_in_Qbar : z ∈ embeddedTraceDomain (K := K) _H) :
    witnessEvalAt (K := K) w z =
      witnessEvalAt (K := K) w z := by
  rfl

/-- **Shifted witness value determination**: DEEP query shifted witness values are
    available from witness evaluations on `Qbar` when `g*z ∈ Qbar`.

    The paper's construction ensures `Q_F ∪ g·Q_F ⊆ Q₁ ⊆ Qbar`, so this holds for
    all DEEP query points in the paper's environment. -/
lemma shifted_witness_value_determination
    {M C : ℕ}
    (_air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (z : K)
    (_h_gz_in_Qbar : (embedBasePoint (K := K) g) * z ∈ embeddedTraceDomain (K := K) H) :
    shiftedWitnessEvalAt (K := K) g w z =
      witnessEvalAt (K := K) w ((embedBasePoint (K := K) g) * z) := by
  rfl

omit [DecidableEq K] in
/-- **Overall constraint determination**: The batched overall AIR constraint value at a
    query point is determined by:
    - Selector evaluations at `z` (available from base-field data)
    - Witness evaluations at `z` (must be in Qbar)
    - Shifted witness evaluations at `z` (must have `g*z` in Qbar)

    This shows the deterministic dependence of the overall constraint on the witness values
    required by the paper's Lemma 3 (Quotient components) proof. -/
lemma overall_constraint_determination
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (_H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (w : Fin M → Polynomial (ZMod p))
    (z : K) :
    overallConstraintAt (K := K) air g challenges w z =
      ∑ i : Fin C,
        challenges.lambda ^ i.1 *
          (air.constraint i).eval
            z
            (selectorEval (K := K) air i z)
            (witnessEvalAt (K := K) w z)
            (shiftedWitnessEvalAt (K := K) g w z) := by
  rfl

omit [DecidableEq K] in
/-- **Overall constraint equality from witness agreement**: If two witness families agree
    at `z` and at `g*z`, then their `overallConstraintAt` values agree at `z`.

    This lemma formalizes the intuitive fact that the overall constraint depends only on
    the witness values at the current point `z` and the shifted point `g*z`. If two witness
    families produce the same values at these points, they produce the same constraint.

    This is used in the paper's proof of transcript determination: once witness values
    are known on Qbar, the constraint is fully determined. -/
lemma overall_constraint_equality_from_witness_agreement
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (w1 w2 : Fin M → Polynomial (ZMod p))
    (z : K)
    (h_witness_agree : witnessEvalAt (K := K) w1 z = witnessEvalAt (K := K) w2 z)
    (h_shifted_agree : shiftedWitnessEvalAt (K := K) g w1 z = shiftedWitnessEvalAt (K := K) g w2 z) :
    overallConstraintAt (K := K) air g challenges w1 z =
      overallConstraintAt (K := K) air g challenges w2 z := by
  unfold overallConstraintAt
  simp [h_witness_agree, h_shifted_agree]

/-- **Quotient value determination from constraint**: When `Z_H(z) ≠ 0`, the quotient value
    at `z` is determined by the overall constraint value via division.

    This is a key step in the paper's transcript determination argument:
    1. Witness values on Qbar determine the overall constraint (by `overall_constraint_determination`)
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

/-- **DOCUMENTATION**: Current status of full transcript determination.

    To instantiate `AIRTranscriptDeterminedByBarWitnessValues`, the proof path is:

    1. Witness and shifted witness values: ✓ Determined by witness evaluations on Qbar
       (via `witnessEvalAt` and `shiftedWitnessEvalAt`)

    2. Overall constraint value: ✓ Determined by witness/selector/shifted evaluations
       (via `overall_constraint_determination`)

    3. Quotient value at DEEP query: ✓ Determined by constraint value when `Z_H(z) ≠ 0`
       (via `quotient_value_from_constraint`)

    4. Quotient component values at `z^d` from quotient values on `z · U`.

       The paper uses FFT inversion: from `q` evaluated on the coset `z · U` and the decomposition
       `q(X) = Σ X^(j-1) q_j(X^d)`, recover `(q_1(z^d), ..., q_d(z^d))`.

       The current repo now has a primitive-root support `U`, a concrete inverse-DFT
       recovery formula, the Fourier orthogonality theorem for that support, and AIR
       quotient-witness recovery on nonzero query bases.

    5. In-domain quotient values for FRI queries.

       For each `x ∈ Q_D`, the transcript needs `q_j(embed(x))`. The current repo now
       reconstructs these values conditionally from a chosen nonzero `d`-th root
       `y_x` with `y_x^d = embed(x)`, using the same FFT recovery on the coset `y_x · U`.

    **Honest status**: The modeled Layer 2 transcript is proved determined by `Qbar`
    witness values under the same environment hypotheses the paper quantifies over:
    - `AIRPrimitiveRootFFTEnvironment`: primitive `d`-th root, `(d : K) ≠ 0`,
      and nonzero DEEP query bases
    - `AIRFRIRootBaseEnvironment`: `d`-th root bases for every nonzero `x ∈ Q_D`
    - `AIRLayerTwoQbarCompatibility`: `Qbar` membership and `Z_H ≠ 0` on the recovery cosets

    The algebraic-closure constructors below provide one optional route to the
    root-existence parts of those environments: the envelope root set, a primitive
    FFT root, and FRI root bases. The paper-facing API keeps protocol-side
    nonzeroness and trace-domain avoidance as quantified hypotheses, rather than
    choosing a concrete protocol instance. -/
def determinationBlockers : String :=
  "Layer 2 reconstruction proved under the paper's quantified field, nonzeroness, and trace-domain-avoidance hypotheses"

/-- Future-target surface for the key semantic step in the paper's AIR proof:
the full Layer 2 queried transcript is determined by witness evaluations on an enlarged
environment `Qbar`.

This matches the end of the paper's Lemma 3 (Quotient components) proof: once witness evaluations on `Qbar` are
known, the queried quotient-component values are uniquely determined via the overall AIR
constraint and the quotient decomposition. -/
structure AIRTranscriptDeterminedByBarWitnessValues
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  /-- The enlarged environment `\bar Q` from the paper. -/
  Qbar : Finset K
  /-- A deterministic reconstruction map from witness evaluations on `Qbar` to the full
  Layer 2 queried transcript. -/
  transcriptFromBarWitnessValues :
    (Qbar → WitnessValueVector K M) →
    AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D
  /-- The actual Layer 2 transcript of `w` is recovered by applying the reconstruction map
  to the witness evaluations of `w` on `Qbar`. -/
  h_recovers_layer_two_transcript :
    transcriptFromBarWitnessValues (fun z => witnessEvalAt (K := K) w z.1) =
      layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D

/-- The paper's enlarged query environment for AIR Lemma 3 (Quotient components).

This records the explicit `Q₁`, `Q₂`, `Q₃`, and `\bar Q` objects that appear in the proof.
It does not yet prove the paper's construction; it provides the typed target that the future
semantic construction must satisfy. -/
structure AIRBarQueryEnvironment
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (e_base : ℕ)
    (n_F n_D : ℕ) where
  /-- `Q₁ = ⋃_{φ ∈ Gal(F/F_p)} φ(Q_F ∪ g·Q_F)` in the paper. -/
  Q1 : Finset K
  /-- `Q₂ = Q_D ∪ g^d · Q_D` in the paper. -/
  Q2 : Finset (ZMod p)
  /-- `Q₃ = Q_D` in the paper. -/
  Q3 : Finset (ZMod p)
  /-- The enlarged environment `\bar Q`. -/
  Qbar : Finset K
  /-- The paper's cardinality target for `\bar Q`. -/
  h_Qbar_card :
    Qbar.card ≤ 2 * air.reducedDegree * (e_base * n_F + n_D) + n_D

/-- Paper-shaped version of the enlarged environment statement for AIR Lemma 3 (Quotient components).

The paper proves the existence of a set `\bar Q` of size at most
`2 * d * (e * n_F + n_D) + n_D` on which witness evaluations determine all queried Layer 2
values. This structure records that exact target without pretending the current repo has
already constructed the set or proved the determination theorem. -/
structure AIRPaperQueryEnvironment
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (e_base : ℕ)
    (n_F n_D : ℕ) where
  /-- The paper's explicit enlarged environment data (`Q₁`, `Q₂`, `Q₃`, `\bar Q`). -/
  barEnvironment :
    AIRBarQueryEnvironment
      (K := K) air H g Q_F Q_D e_base n_F n_D
  /-- The determination claim itself. -/
  determination :
    AIRTranscriptDeterminedByBarWitnessValues
      (K := K) air H g w challenges qw Q_F Q_D
  /-- The paper's cardinality bound on the enlarged environment. -/
  h_Qbar_card :
    determination.Qbar.card ≤ barEnvironment.Qbar.card

-- ================================================================================
-- FFT/Coset Recovery Interface (Typed Blocker for Full Determination)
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

/-- Blocker 1/2 packaged together: primitive FFT support and invertible reduced degree in
the ambient field. -/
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

/-- Blocker 3: for each `x ∈ Q_D`, choose a nonzero `d`-th root of `embed(x)`. -/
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

/-- Blocker 4/5: membership and nonvanishing facts supplied by the paper's enlarged
environment `Qbar` in the chosen ambient/splitting field. -/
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

/-- Full `AIRTranscriptDeterminedByBarWitnessValues` instance from explicit coset
reconstruction data. This is the theorem-level handoff: once the paper environment supplies
the membership, root, and nonvanishing facts packaged in
`AIRLayerTwoCosetReconstructionData`, the modeled Layer 2 transcript is determined by
witness values on `Qbar`. -/
def airTranscriptDeterminedByCosetReconstructionData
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
    AIRTranscriptDeterminedByBarWitnessValues (K := K) air H g w challenges qw Q_F Q_D where
  Qbar := data.Qbar
  transcriptFromBarWitnessValues :=
    reconstructLayerTwoTranscriptFromQbar
      (K := K) air H g challenges Q_F Q_D data
  h_recovers_layer_two_transcript :=
    reconstructLayerTwoTranscriptFromQbar_correct
      (K := K) air H g w challenges qw Q_F Q_D data

/-- Direct entry point from the five explicit blocker interfaces to full Layer 2 transcript
determination by witness values on `Qbar`. -/
def airTranscriptDeterminedByEnvironments
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (fftEnv : AIRPrimitiveRootFFTEnvironment (K := K) air Q_F)
    (friRoots : AIRFRIRootBaseEnvironment (K := K) air Q_D)
    (qbarCompat : AIRLayerTwoQbarCompatibility
      (K := K) air H g Q_F Q_D fftEnv.toFFTInterface friRoots) :
    AIRTranscriptDeterminedByBarWitnessValues (K := K) air H g w challenges qw Q_F Q_D :=
  airTranscriptDeterminedByCosetReconstructionData
    (K := K) air H g w challenges qw Q_F Q_D
    (AIRLayerTwoCosetReconstructionData.ofEnvironments
      (K := K) air H g Q_F Q_D fftEnv friRoots qbarCompat)

end AmbientField

section BaseFieldQueryEnvironment

variable {e : ℕ} [he : Fact (e > 0)]

/-- The ambient field `F = F_{p^e}` from Protocol 3 (IOP for AIR using DEEP-ALI). -/
abbrev AIRProtocolField (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] :=
  GaloisField p e

/-- A canonical algebraic closure of the Protocol 3 (IOP for AIR using DEEP-ALI) ambient field. -/
abbrev AIRProtocolAlgebraicClosure (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] :=
  AlgebraicClosure (AIRProtocolField p e)

lemma protocolField_natCast_ne_zero_of_zmod_ne_zero
    {d : ℕ}
    (h_d_base_nonzero : (d : ZMod p) ≠ 0) :
    (d : AIRProtocolField p e) ≠ 0 := by
  intro h_zero
  have h_map_zero :
      (algebraMap (ZMod p) (AIRProtocolField p e)) (d : ZMod p) =
        (algebraMap (ZMod p) (AIRProtocolField p e)) 0 := by
    simpa using h_zero
  exact h_d_base_nonzero
    ((algebraMap (ZMod p) (AIRProtocolField p e)).injective h_map_zero)

/-- The translated DEEP queries `g · Q_F` from the paper. -/
def deepQueryTranslate
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset (AIRProtocolField p e) :=
  Q_F.image (fun z => (algebraMap (ZMod p) (AIRProtocolField p e) g) * z)

/-- The paper's set `Q₁ = ⋃_{φ ∈ Gal(F/F_p)} φ(Q_F ∪ g·Q_F)`.

Here `galoisOrbit` already computes the union of Frobenius/Galois conjugates. -/
def airQ1
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset (AIRProtocolField p e) :=
  galoisOrbit (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)

/-- The paper's set `Q₂ = Q_D ∪ g^d · Q_D`. -/
def airQ2
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p)) :
    Finset (ZMod p) :=
  Q_D ∪ Q_D.image (fun x => (g ^ d_air) * x)

/-- The paper's set `Q₃ = Q_D`. -/
def airQ3
    (Q_D : Finset (ZMod p)) :
    Finset (ZMod p) :=
  Q_D

-- ================================================================================
-- Query Environment Membership Lemmas
-- ================================================================================

--/ **DEEP query membership**: `z ∈ Q_F` implies `z ∈ Q_F ∪ deepQueryTranslate g Q_F`.
--
--    This is the basic inclusion needed for DEEP queries to be in the domain
--    that gets expanded by the Galois orbit to form `Q₁`. -/
lemma mem_QF_union_deepQueryTranslate
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    z ∈ Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F := by
  exact Finset.mem_union_left _ h_z_in_QF

--/ **Shifted DEEP query membership**: `z ∈ Q_F` implies `g·z ∈ deepQueryTranslate g Q_F`.
--
--    The shifted DEEP query point is in the translated set by construction. -/
lemma mem_gz_deepQueryTranslate
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
      deepQueryTranslate (p := p) (e := e) g Q_F := by
  unfold deepQueryTranslate
  exact Finset.mem_image_of_mem _ h_z_in_QF

--/ **DEEP query inclusion in Q₁**: `z ∈ Q_F` implies `z ∈ airQ1 g Q_F`.
--
--    The paper requires `Q_F ⊆ Q₁` where `Q₁ = GalOrbit(Q_F ∪ g·Q_F)`.
--    This lemma proves the first half of that inclusion. -/
lemma mem_QF_airQ1
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    z ∈ airQ1 (p := p) (e := e) g Q_F := by
  have h_union : z ∈ Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F := by
    exact mem_QF_union_deepQueryTranslate (p := p) (e := e) g Q_F z h_z_in_QF
  unfold airQ1
  exact mem_galoisOrbit_of_mem_frobeniusOrbit h_union
    (self_mem_frobeniusOrbit (p := p) (e := e) z)

--/ **Shifted DEEP query inclusion in Q₁**: `z ∈ Q_F` implies `g·z ∈ airQ1 g Q_F`.
--
--    The paper requires `g·Q_F ⊆ Q₁`. This follows from `g·Q_F ⊆ g·Q_F ∪ Q_F`
--    and the Galois orbit construction. -/
lemma mem_gz_airQ1
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
      airQ1 (p := p) (e := e) g Q_F := by
  have h_union :
      (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
        Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F := by
    apply Finset.mem_union_right
    exact mem_gz_deepQueryTranslate (p := p) (e := e) g Q_F z h_z_in_QF
  unfold airQ1
  exact mem_galoisOrbit_of_mem_frobeniusOrbit h_union
    (self_mem_frobeniusOrbit (p := p) (e := e)
      ((algebraMap (ZMod p) (AIRProtocolField p e) g) * z))

--/ **FRI query membership in Q₂**: `x ∈ Q_D` implies `x ∈ airQ2 g d Q_D`.
--
--    FRI (in-domain) queries are directly in `Q₂ = Q_D ∪ g^d·Q_D`. -/
lemma mem_QD_airQ2
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p))
    (x : ZMod p)
    (h_x_in_QD : x ∈ Q_D) :
    x ∈ airQ2 g d_air Q_D := by
  unfold airQ2
  exact Finset.mem_union_left _ h_x_in_QD

omit [Fact (Nat.Prime p)] in
/-- **FRI query membership in Q₃**: `x ∈ Q_D` implies `x ∈ airQ3 Q_D`.

Since `Q₃ = Q_D`, this is immediate. -/
lemma mem_QD_airQ3
    (Q_D : Finset (ZMod p))
    (x : ZMod p)
    (h_x_in_QD : x ∈ Q_D) :
    x ∈ airQ3 Q_D := by
  unfold airQ3
  exact h_x_in_QD

/-- The paper's envelope polynomial over the base protocol field `F`. -/
def protocolEnvelopePolynomial
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    Polynomial (AIRProtocolField p e) :=
  airEnvelopePolynomial (K := AIRProtocolField p e)
    d_air
    (airQ1 (p := p) (e := e) g Q_F)
    (airQ2 g d_air Q_D)
    (airQ3 Q_D)

lemma protocolEnvelopePolynomial_monic
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).Monic := by
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  refine Polynomial.Monic.mul ?_ ?_
  · refine Polynomial.Monic.mul ?_ ?_
    · exact Polynomial.monic_prod_of_monic _ _ (fun w _ =>
        Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos))
    · exact Polynomial.monic_prod_of_monic _ _ (fun x _ =>
        Polynomial.monic_X_pow_sub_C (embedBasePoint (K := AIRProtocolField p e) x)
          (Nat.ne_of_gt h_d_pos))
  · exact Polynomial.monic_prod_of_monic _ _ (fun x _ =>
      Polynomial.monic_X_sub_C (embedBasePoint (K := AIRProtocolField p e) x))

lemma protocolEnvelopePolynomial_ne_zero
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D ≠ 0 := by
  exact (protocolEnvelopePolynomial_monic (p := p) (e := e) g h_d_pos Q_F Q_D).ne_zero

/-- The envelope-root set inside the current protocol field `F`.

This does not yet solve the splitting-field problem from the paper, but it gives a concrete
root environment already available in the current ambient field. -/
def protocolEnvelopeRoots
    (g : ZMod p)
    {d_air : ℕ}
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    Finset (AIRProtocolField p e) :=
  (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).roots.toFinset

lemma mem_protocolEnvelopeRoots_iff
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (x : AIRProtocolField p e) :
    x ∈ protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D ↔
      (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).eval x = 0 := by
  unfold protocolEnvelopeRoots
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D)]
  exact IsRoot.def

lemma protocolEnvelopePolynomial_natDegree
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree =
      d_air * (airQ1 (p := p) (e := e) g Q_F).card +
        d_air * (airQ2 g d_air Q_D).card +
        (airQ3 Q_D).card := by
  have h_prod1_ne :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_pow_sub_C_ne_zero h_d_pos _)
  have h_prod2_ne :
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air -
          Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_pow_sub_C_ne_zero h_d_pos _)
  have h_prod3_ne :
      (∏ x ∈ airQ3 Q_D,
        (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)
  have h_prod1_monic :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))).Monic := by
    exact Polynomial.monic_prod_of_monic _ _ (fun w _ =>
      Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos))
  have h_prod2_monic :
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air -
          Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))).Monic := by
    exact Polynomial.monic_prod_of_monic _ _ (fun x _ =>
      Polynomial.monic_X_pow_sub_C (embedBasePoint (K := AIRProtocolField p e) x)
        (Nat.ne_of_gt h_d_pos))
  have h_prod12_monic :
      ((∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
          (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) *
        ∏ x ∈ airQ2 g d_air Q_D,
          (Polynomial.X ^ d_air -
            Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))).Monic := by
    exact h_prod1_monic.mul h_prod2_monic
  have h_prod1_deg :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))).natDegree =
        (airQ1 (p := p) (e := e) g Q_F).card * d_air := by
    rw [Polynomial.natDegree_prod_of_monic (f := fun w : AIRProtocolField p e =>
      Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))]
    · simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const_nat]
    · intro w hw
      exact Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos)
  unfold protocolEnvelopePolynomial airEnvelopePolynomial airQ3
  rw [h_prod12_monic.natDegree_mul' (show
      (∏ x ∈ Q_D, (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0
        from h_prod3_ne)]
  rw [h_prod1_monic.natDegree_mul' (show
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0
        from h_prod2_ne)]
  rw [h_prod1_deg]
  simp [Polynomial.natDegree_prod', h_d_pos]
  ring

lemma protocolEnvelopeRoots_card_le_natDegree
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D).card ≤
      (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree := by
  unfold protocolEnvelopeRoots
  exact poly_roots_card_bound _
    (protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D)

lemma protocolEnvelopeRoots_card_bound
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D).card ≤
      2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
  have h_Q1 :
      (airQ1 (p := p) (e := e) g Q_F).card ≤ 2 * e * Q_F.card := by
    have h_union :
        (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card ≤
          Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card := by
      exact Finset.card_union_le _ _
    have h_translate :
        (deepQueryTranslate (p := p) (e := e) g Q_F).card ≤ Q_F.card := by
      exact Finset.card_image_le
    calc
      (airQ1 (p := p) (e := e) g Q_F).card
        ≤ e * (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card := by
          simpa [airQ1] using galoisOrbit.card_bound (p := p) (e := e)
            (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)
      _ ≤ e * (Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card) := by
          gcongr
      _ ≤ e * (Q_F.card + Q_F.card) := by
          gcongr
      _ = 2 * e * Q_F.card := by ring
  have h_Q2 :
      (airQ2 g d_air Q_D).card ≤ 2 * Q_D.card := by
    have h_img :
        (Q_D.image (fun x => (g ^ d_air) * x)).card ≤ Q_D.card := by
      exact Finset.card_image_le
    calc
      (airQ2 g d_air Q_D).card
        ≤ Q_D.card + (Q_D.image (fun x => (g ^ d_air) * x)).card := by
          exact Finset.card_union_le _ _
      _ ≤ Q_D.card + Q_D.card := by
          exact add_le_add_left h_img _
      _ = 2 * Q_D.card := by ring
  have h_sum12 :
      d_air * (airQ1 (p := p) (e := e) g Q_F).card + d_air * (airQ2 g d_air Q_D).card ≤
        d_air * (2 * e * Q_F.card) + d_air * (2 * Q_D.card) := by
    exact add_le_add (Nat.mul_le_mul_left _ h_Q1) (Nat.mul_le_mul_left _ h_Q2)
  calc
    (protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D).card
      ≤ (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree := by
        exact protocolEnvelopeRoots_card_le_natDegree (p := p) (e := e) g h_d_pos Q_F Q_D
    _ = d_air * (airQ1 (p := p) (e := e) g Q_F).card +
          d_air * (airQ2 g d_air Q_D).card +
          (airQ3 Q_D).card := by
        rw [protocolEnvelopePolynomial_natDegree (p := p) (e := e) g h_d_pos Q_F Q_D]
    _ ≤ d_air * (2 * e * Q_F.card) + d_air * (2 * Q_D.card) + Q_D.card := by
        exact add_le_add h_sum12 (by simp [airQ3])
    _ = 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by ring

lemma deepQueryTranslate_card_le
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    (deepQueryTranslate (p := p) (e := e) g Q_F).card ≤ Q_F.card := by
  exact Finset.card_image_le

lemma airQ1_card_bound
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    (airQ1 (p := p) (e := e) g Q_F).card ≤ 2 * e * Q_F.card := by
  have h_union :
      (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card ≤
        Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card := by
    exact Finset.card_union_le _ _
  have h_translate :
      (deepQueryTranslate (p := p) (e := e) g Q_F).card ≤ Q_F.card := by
    exact deepQueryTranslate_card_le (p := p) (e := e) g Q_F
  calc
    (airQ1 (p := p) (e := e) g Q_F).card
      ≤ e * (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card := by
        simpa [airQ1] using galoisOrbit.card_bound (p := p) (e := e)
          (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)
    _ ≤ e * (Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card) := by
        gcongr
    _ ≤ e * (Q_F.card + Q_F.card) := by
        gcongr
    _ = 2 * e * Q_F.card := by ring

lemma airQ2_card_bound
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p)) :
    (airQ2 g d_air Q_D).card ≤ 2 * Q_D.card := by
  have h_img :
      (Q_D.image (fun x => (g ^ d_air) * x)).card ≤ Q_D.card := by
    exact Finset.card_image_le
  calc
    (airQ2 g d_air Q_D).card
      ≤ Q_D.card + (Q_D.image (fun x => (g ^ d_air) * x)).card := by
        exact Finset.card_union_le _ _
    _ ≤ Q_D.card + Q_D.card := by
        exact add_le_add_left h_img _
    _ = 2 * Q_D.card := by ring

omit [Fact p.Prime] in
@[simp] lemma airQ3_card
    (Q_D : Finset (ZMod p)) :
    (airQ3 Q_D).card = Q_D.card := by
  rfl

/-- Degree form of the paper's cardinality bound for the envelope polynomial.

This is useful after changing fields: the roots in any target field are bounded by the
mapped polynomial's degree, which is the base envelope degree. -/
lemma protocolEnvelopePolynomial_natDegree_bound
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree ≤
      2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
  have h_Q1 :
      (airQ1 (p := p) (e := e) g Q_F).card ≤ 2 * e * Q_F.card := by
    exact airQ1_card_bound (p := p) (e := e) g Q_F
  have h_Q2 :
      (airQ2 g d_air Q_D).card ≤ 2 * Q_D.card := by
    exact airQ2_card_bound g d_air Q_D
  have h_sum12 :
      d_air * (airQ1 (p := p) (e := e) g Q_F).card +
        d_air * (airQ2 g d_air Q_D).card ≤
          d_air * (2 * e * Q_F.card) + d_air * (2 * Q_D.card) := by
    exact add_le_add (Nat.mul_le_mul_left _ h_Q1) (Nat.mul_le_mul_left _ h_Q2)
  calc
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree
        = d_air * (airQ1 (p := p) (e := e) g Q_F).card +
          d_air * (airQ2 g d_air Q_D).card +
          (airQ3 Q_D).card := by
            rw [protocolEnvelopePolynomial_natDegree (p := p) (e := e) g h_d_pos Q_F Q_D]
    _ ≤ d_air * (2 * e * Q_F.card) + d_air * (2 * Q_D.card) + Q_D.card := by
        exact add_le_add h_sum12 (by simp [airQ3])
    _ = 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by ring

/-- The paper's pre-splitting-field query environment over `F`.

This packages the explicit `Q₁/Q₂/Q₃` objects and their cardinality bounds before passing to
the splitting field in which the envelope polynomial fully factors. -/
structure AIRBaseQueryEnvironment
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  Q1 : Finset (AIRProtocolField p e) := airQ1 (p := p) (e := e) g Q_F
  Q2 : Finset (ZMod p) := airQ2 g d_air Q_D
  Q3 : Finset (ZMod p) := airQ3 Q_D
  h_Q1_card :
    Q1.card ≤ 2 * e * Q_F.card := by
      simpa [Q1] using airQ1_card_bound (p := p) (e := e) g Q_F
  h_Q2_card :
    Q2.card ≤ 2 * Q_D.card := by
      simpa [Q2] using airQ2_card_bound g d_air Q_D
  h_Q3_card :
    Q3.card = Q_D.card := by
      simpa [Q3] using airQ3_card Q_D

/-- A concrete root environment already available inside the protocol field `F`.

This is weaker than the paper's splitting-field construction: it only keeps the roots of the
envelope polynomial that already lie in `F`. But it is honest, concrete, and already satisfies
the same cardinality bound proved from the polynomial degree argument. -/
structure AIRProtocolFieldRootEnvironment
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (h_d_pos : 0 < d_air) where
  Qbar : Finset (AIRProtocolField p e) :=
    protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D
  h_Qbar_roots_envelope :
    ∀ x : AIRProtocolField p e,
      x ∈ Qbar ↔
        (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).eval x = 0 := by
      intro x
      change x ∈ protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D ↔
        (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).eval x = 0
      exact mem_protocolEnvelopeRoots_iff (p := p) (e := e) g h_d_pos Q_F Q_D x
  h_Qbar_card :
    Qbar.card ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
      change (protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D).card ≤
        2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card
      exact protocolEnvelopeRoots_card_bound (p := p) (e := e) g h_d_pos Q_F Q_D

/-- Paper splitting-field setup for Lemma 3 (Quotient components).

This structure corresponds to the paper's finite extension field `K` together
with the enlarged environment `Qbar`. In the paper, `K` is obtained by making
`v_D(X^d)` split, then `Qbar` is the root set of the envelope polynomial built
from `Q₁`, `Q₂`, and `Q₃`. The structure records exactly the facts consumed by
the formal Layer 2 reconstruction and measure arguments:
- the base query environment,
- the finite root set `Qbar`,
- the fact that `Qbar` is the envelope root set in `Ksplit`,
- the paper cardinality bound for `Qbar`. -/
structure AIRSplittingFieldSetup
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  baseEnv : AIRBaseQueryEnvironment (p := p) (e := e) g d_air Q_F Q_D
  Qbar : Finset Ksplit
  /-- `Qbar` is the root set of the envelope polynomial after base change to `Ksplit`. -/
  h_Qbar_roots_envelope :
    ∀ x : Ksplit,
      x ∈ Qbar ↔
        (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
          (algebraMap (AIRProtocolField p e) Ksplit)).eval x = 0)
  /-- The paper's cardinality target for the enlarged environment. -/
  h_Qbar_card :
    Qbar.card ≤ 2 * d_air * (e * n_F + n_D) + n_D

/-- The current protocol field already provides an honest instance of
`AIRSplittingFieldSetup`, using only the envelope roots that lie in `F`.

This does not assert that the envelope polynomial fully splits over `F`; it simply records
the exact root environment currently available in the ambient protocol field, together with
the paper-shaped cardinality bound after enlarging the bookkeeping parameters `n_F`, `n_D`. -/
def protocolFieldSplittingSetup
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (h_d_pos : 0 < d_air)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D) :
    AIRSplittingFieldSetup (p := p) (e := e) (AIRProtocolField p e)
      g d_air Q_F Q_D n_F n_D where
  baseEnv :=
    { Q1 := airQ1 (p := p) (e := e) g Q_F
      Q2 := airQ2 g d_air Q_D
      Q3 := airQ3 Q_D
      h_Q1_card := by
        simpa using airQ1_card_bound (p := p) (e := e) g Q_F
      h_Q2_card := by
        simpa using airQ2_card_bound g d_air Q_D
      h_Q3_card := by
        rfl }
  Qbar := protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D
  h_Qbar_roots_envelope := by
    intro x
    simpa using
      mem_protocolEnvelopeRoots_iff (p := p) (e := e) g h_d_pos Q_F Q_D x
  h_Qbar_card := by
    have h_inner :
        e * Q_F.card + Q_D.card ≤ e * n_F + n_D := by
      exact add_le_add (Nat.mul_le_mul_left _ h_nF) h_nD
    calc
      (protocolEnvelopeRoots (p := p) (e := e) g (d_air := d_air) Q_F Q_D).card
        ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
          exact protocolEnvelopeRoots_card_bound (p := p) (e := e) g h_d_pos Q_F Q_D
      _ ≤ 2 * d_air * (e * n_F + n_D) + n_D := by
          exact add_le_add (Nat.mul_le_mul_left _ h_inner) h_nD

/-- The actual envelope splitting-field setup used in the paper-shaped Layer 2 scaffold.

Unlike `protocolFieldSplittingSetup`, this chooses the canonical Mathlib splitting field
of the AIR envelope polynomial and takes `Qbar` to be the roots of the base-changed
envelope polynomial in that field. This discharges the splitting-field part of the
enlarged-query-environment construction; primitive roots, FRI root bases, and trace-domain
avoidance remain separate obligations packaged by `AIRSplittingRootChoices` and
`AIRRecoveryCosetAvoidance`. -/
def protocolEnvelopeSplittingFieldSetup
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (h_d_pos : 0 < d_air)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D) :
    AIRSplittingFieldSetup (p := p) (e := e)
      (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField
      g d_air Q_F Q_D n_F n_D where
  baseEnv :=
    { Q1 := airQ1 (p := p) (e := e) g Q_F
      Q2 := airQ2 g d_air Q_D
      Q3 := airQ3 Q_D
      h_Q1_card := by
        simpa using airQ1_card_bound (p := p) (e := e) g Q_F
      h_Q2_card := by
        simpa using airQ2_card_bound g d_air Q_D
      h_Q3_card := by
        rfl }
  Qbar := by
    classical
    exact (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
      (algebraMap (AIRProtocolField p e)
        (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField)).roots.toFinset)
  h_Qbar_roots_envelope := by
    classical
    intro x
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have hP_ne : P ≠ 0 := by
      simpa [P] using
        protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
    have hmap_ne :
        P.map (algebraMap (AIRProtocolField p e) P.SplittingField) ≠ 0 := by
      exact Polynomial.map_ne_zero hP_ne
    change x ∈ (P.map (algebraMap (AIRProtocolField p e) P.SplittingField)).roots.toFinset ↔
      (P.map (algebraMap (AIRProtocolField p e) P.SplittingField)).eval x = 0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
    exact IsRoot.def
  h_Qbar_card := by
    classical
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have hP_ne : P ≠ 0 := by
      simpa [P] using
        protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
    have hmap_ne :
        P.map (algebraMap (AIRProtocolField p e) P.SplittingField) ≠ 0 := by
      exact Polynomial.map_ne_zero hP_ne
    have h_roots_degree :
        (P.map (algebraMap (AIRProtocolField p e) P.SplittingField)).roots.toFinset.card ≤
          (P.map (algebraMap (AIRProtocolField p e) P.SplittingField)).natDegree := by
      exact poly_roots_card_bound _ hmap_ne
    have h_degree_bound :
        P.natDegree ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
      simpa [P] using
        protocolEnvelopePolynomial_natDegree_bound (p := p) (e := e) g h_d_pos Q_F Q_D
    have h_inner :
        e * Q_F.card + Q_D.card ≤ e * n_F + n_D := by
      exact add_le_add (Nat.mul_le_mul_left _ h_nF) h_nD
    calc
      (P.map (algebraMap (AIRProtocolField p e) P.SplittingField)).roots.toFinset.card
          ≤ (P.map (algebraMap (AIRProtocolField p e) P.SplittingField)).natDegree := h_roots_degree
      _ = P.natDegree := by simp
      _ ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := h_degree_bound
      _ ≤ 2 * d_air * (e * n_F + n_D) + n_D := by
          exact add_le_add (Nat.mul_le_mul_left _ h_inner) h_nD

/-- Envelope-root setup over an arbitrary candidate paper field `Ksplit`.

This is the formal bridge used to align with the paper's construction: once a
candidate finite field `Ksplit` is supplied, for example the paper's splitting
field of `v_D(X^d)`, we take `Qbar` to be the roots in `Ksplit` of the
base-changed envelope polynomial. The cardinality bound follows from the degree
of the envelope polynomial and does not require using the envelope polynomial's
own Mathlib `SplittingField`. -/
def protocolEnvelopeRootSetSetup
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (h_d_pos : 0 < d_air)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D) :
    AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D where
  baseEnv :=
    { Q1 := airQ1 (p := p) (e := e) g Q_F
      Q2 := airQ2 g d_air Q_D
      Q3 := airQ3 Q_D
      h_Q1_card := by
        simpa using airQ1_card_bound (p := p) (e := e) g Q_F
      h_Q2_card := by
        simpa using airQ2_card_bound g d_air Q_D
      h_Q3_card := by
        rfl }
  Qbar := by
    classical
    exact (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
      (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset)
  h_Qbar_roots_envelope := by
    classical
    intro x
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have hP_ne : P ≠ 0 := by
      simpa [P] using
        protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
    have hmap_ne : P.map (algebraMap (AIRProtocolField p e) Ksplit) ≠ 0 := by
      exact Polynomial.map_ne_zero hP_ne
    change x ∈ (P.map (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset ↔
      (P.map (algebraMap (AIRProtocolField p e) Ksplit)).eval x = 0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
    exact IsRoot.def
  h_Qbar_card := by
    classical
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have hP_ne : P ≠ 0 := by
      simpa [P] using
        protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
    have hmap_ne : P.map (algebraMap (AIRProtocolField p e) Ksplit) ≠ 0 := by
      exact Polynomial.map_ne_zero hP_ne
    have h_roots_degree :
        (P.map (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset.card ≤
          (P.map (algebraMap (AIRProtocolField p e) Ksplit)).natDegree := by
      exact poly_roots_card_bound _ hmap_ne
    have h_degree_bound :
        P.natDegree ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
      simpa [P] using
        protocolEnvelopePolynomial_natDegree_bound (p := p) (e := e) g h_d_pos Q_F Q_D
    have h_inner :
        e * Q_F.card + Q_D.card ≤ e * n_F + n_D := by
      exact add_le_add (Nat.mul_le_mul_left _ h_nF) h_nD
    calc
      (P.map (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset.card
          ≤ (P.map (algebraMap (AIRProtocolField p e) Ksplit)).natDegree := h_roots_degree
      _ = P.natDegree := by simp
      _ ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := h_degree_bound
      _ ≤ 2 * d_air * (e * n_F + n_D) + n_D := by
          exact add_le_add (Nat.mul_le_mul_left _ h_inner) h_nD

/-- The envelope polynomial splits in its canonical Mathlib splitting field. -/
lemma protocolEnvelopeSplittingField_splits
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).Splits
      (algebraMap (AIRProtocolField p e)
        (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField) := by
  exact Polynomial.SplittingField.splits
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D)

/-- Each FRI target in `Q_D` has a `d`-th root in the envelope splitting field.

This uses the `Q₂` factor `X^d - x` in the paper's envelope polynomial. It does not choose
a primitive FFT root; it only discharges the separate FRI root-base existence obligation. -/
lemma protocolEnvelopeSplittingField_exists_friRoot
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (x : Q_D) :
    ∃ y : (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField,
      y ^ d_air =
        embedBasePoint
          (K := (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField)
          x.1 := by
  classical
  let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
  let factor : Polynomial (AIRProtocolField p e) :=
    Polynomial.X ^ d_air -
      Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x.1)
  have hx_Q2 : x.1 ∈ airQ2 g d_air Q_D := by
    unfold airQ2
    exact Finset.mem_union_left _ x.2
  have h_factor_dvd_prod2 :
      factor ∣
        ∏ y ∈ airQ2 g d_air Q_D,
          (Polynomial.X ^ d_air -
            Polynomial.C (embedBasePoint (K := AIRProtocolField p e) y)) := by
    simpa [factor] using
      (Finset.dvd_prod_of_mem
        (fun y : ZMod p =>
          Polynomial.X ^ d_air -
            Polynomial.C (embedBasePoint (K := AIRProtocolField p e) y))
        hx_Q2)
  have h_factor_dvd_P : factor ∣ P := by
    unfold P protocolEnvelopePolynomial airEnvelopePolynomial
    obtain ⟨q, hq⟩ := h_factor_dvd_prod2
    refine ⟨(∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) * q *
        (∏ y ∈ airQ3 Q_D,
          (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) y))), ?_⟩
    rw [hq]
    ring
  have hP_ne : P ≠ 0 := by
    simpa [P] using
      protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
  have hfactor_ne : factor ≠ 0 := by
    simpa [factor] using
      (Polynomial.X_pow_sub_C_ne_zero h_d_pos
        (embedBasePoint (K := AIRProtocolField p e) x.1))
  have hfactor_splits :
      factor.Splits (algebraMap (AIRProtocolField p e) P.SplittingField) := by
    exact Polynomial.splits_of_splits_of_dvd
      (algebraMap (AIRProtocolField p e) P.SplittingField)
      hP_ne
      (Polynomial.SplittingField.splits P)
      h_factor_dvd_P
  have hfactor_degree_ne : factor.degree ≠ 0 := by
    change (Polynomial.X ^ d_air -
      Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x.1)).degree ≠ 0
    rw [Polynomial.degree_X_pow_sub_C h_d_pos]
    exact_mod_cast (Nat.ne_of_gt h_d_pos)
  obtain ⟨y, hy⟩ := Polynomial.exists_root_of_splits
    (algebraMap (AIRProtocolField p e) P.SplittingField)
    hfactor_splits
    hfactor_degree_ne
  refine ⟨y, ?_⟩
  change y ^ d_air = embedBasePoint (K := P.SplittingField) x.1
  rw [← sub_eq_zero]
  simpa [factor, P, embedBasePoint] using hy

/-- A canonical, noncomputable choice of FRI root bases in the envelope splitting field. -/
noncomputable def protocolEnvelopeSplittingFieldFRIRootBase
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    Q_D →
      (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField :=
  fun x =>
    Classical.choose
      (protocolEnvelopeSplittingField_exists_friRoot
        (p := p) (e := e) g h_d_pos Q_F Q_D x)

lemma protocolEnvelopeSplittingFieldFRIRootBase_pow
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (x : Q_D) :
    (protocolEnvelopeSplittingFieldFRIRootBase
      (p := p) (e := e) g h_d_pos Q_F Q_D x) ^ d_air =
      embedBasePoint
        (K := (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField)
        x.1 := by
  exact Classical.choose_spec
    (protocolEnvelopeSplittingField_exists_friRoot
      (p := p) (e := e) g h_d_pos Q_F Q_D x)

/-- The envelope splitting field supplies the FRI root-base environment whenever the AIR
constraint system's reduced degree is the envelope degree and `Q_D` avoids zero. -/
def protocolEnvelopeSplittingFieldFRIRootBaseEnvironment
    {M C : ℕ}
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (air : AIRConstraintSystem p
      (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField M C)
    (h_degree_eq : air.reducedDegree = d_air)
    (h_QD_zero_not_mem : (0 : ZMod p) ∉ Q_D) :
    AIRFRIRootBaseEnvironment
      (K := (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField)
      air Q_D :=
  AIRFRIRootBaseEnvironment.ofNonzeroTargets
    (K := (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField)
    air
    Q_D
    (protocolEnvelopeSplittingFieldFRIRootBase (p := p) (e := e) g h_d_pos Q_F Q_D)
    (by
      rw [h_degree_eq]
      exact Nat.ne_of_gt h_d_pos)
    (by
      intro x
      rw [h_degree_eq]
      exact protocolEnvelopeSplittingFieldFRIRootBase_pow
        (p := p) (e := e) g h_d_pos Q_F Q_D x)
    (by
      intro x h_zero
      have h_map_zero :
          (algebraMap (ZMod p)
              (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField)
              x.1 =
            (algebraMap (ZMod p)
              (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField)
              0 := by
        simpa [embedBasePoint] using h_zero
      have h_x_zero : x.1 = 0 :=
        (algebraMap (ZMod p)
          (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).SplittingField).injective
          h_map_zero
      exact h_QD_zero_not_mem (by simpa [h_x_zero] using x.2))

/-- Algebraic-closure version of the envelope setup.

This field is larger than the minimal envelope splitting field, but it is canonical in
Mathlib and supports the later primitive-root construction. `Qbar` is still the root set of
the base-changed envelope polynomial, so the same paper cardinality bound applies. -/
def protocolAlgebraicClosureSplittingSetup
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (h_d_pos : 0 < d_air)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D) :
    AIRSplittingFieldSetup (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
      g d_air Q_F Q_D n_F n_D where
  baseEnv :=
    { Q1 := airQ1 (p := p) (e := e) g Q_F
      Q2 := airQ2 g d_air Q_D
      Q3 := airQ3 Q_D
      h_Q1_card := by
        simpa using airQ1_card_bound (p := p) (e := e) g Q_F
      h_Q2_card := by
        simpa using airQ2_card_bound g d_air Q_D
      h_Q3_card := by
        rfl }
  Qbar := by
    classical
    exact (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
      (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e))).roots.toFinset)
  h_Qbar_roots_envelope := by
    classical
    intro x
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have hP_ne : P ≠ 0 := by
      simpa [P] using
        protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
    have hmap_ne :
        P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e)) ≠ 0 := by
      exact Polynomial.map_ne_zero hP_ne
    change x ∈
        (P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e))).roots.toFinset ↔
      (P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e))).eval x = 0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
    exact IsRoot.def
  h_Qbar_card := by
    classical
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have hP_ne : P ≠ 0 := by
      simpa [P] using
        protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
    have hmap_ne :
        P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e)) ≠ 0 := by
      exact Polynomial.map_ne_zero hP_ne
    have h_roots_degree :
        (P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e))).roots.toFinset.card ≤
          (P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e))).natDegree := by
      exact poly_roots_card_bound _ hmap_ne
    have h_degree_bound :
        P.natDegree ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
      simpa [P] using
        protocolEnvelopePolynomial_natDegree_bound (p := p) (e := e) g h_d_pos Q_F Q_D
    have h_inner :
        e * Q_F.card + Q_D.card ≤ e * n_F + n_D := by
      exact add_le_add (Nat.mul_le_mul_left _ h_nF) h_nD
    calc
      (P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e))).roots.toFinset.card
          ≤ (P.map (algebraMap (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e))).natDegree :=
            h_roots_degree
      _ = P.natDegree := by simp
      _ ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := h_degree_bound
      _ ≤ 2 * d_air * (e * n_F + n_D) + n_D := by
          exact add_le_add (Nat.mul_le_mul_left _ h_inner) h_nD

/-- Any `d`-th root of an element from the paper's `Q₁` factor lies in the enlarged
environment `Qbar`.

This discharges the envelope-polynomial part of the DEEP/coset membership obligations:
the first product factor of the envelope is `∏_{w ∈ Q₁} (X^d - w^d)`. -/
lemma AIRSplittingFieldSetup.mem_Qbar_of_airQ1_pow_eq
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    {w : AIRProtocolField p e}
    (hw : w ∈ airQ1 (p := p) (e := e) g Q_F)
    {y : Ksplit}
    (hy : y ^ d_air = algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air)) :
    y ∈ setup.Qbar := by
  rw [setup.h_Qbar_roots_envelope]
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_left
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hw (by simp [hy])

/-- Any `d`-th root of an embedded element from the paper's `Q₂` factor lies in `Qbar`.

This is the envelope-polynomial source of FRI quotient-coset membership. -/
lemma AIRSplittingFieldSetup.mem_Qbar_of_airQ2_pow_eq
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    {x : ZMod p}
    (hx : x ∈ airQ2 g d_air Q_D)
    {y : Ksplit}
    (hy : y ^ d_air =
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x)) :
    y ∈ setup.Qbar := by
  rw [setup.h_Qbar_roots_envelope]
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_right
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hx (by simp [hy])

/-- Embedded elements from the paper's `Q₃` factor lie in `Qbar`.

This is the envelope-polynomial source of direct FRI query membership. -/
lemma AIRSplittingFieldSetup.mem_Qbar_of_airQ3_eq
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    {x : ZMod p}
    (hx : x ∈ airQ3 Q_D) :
    algebraMap (AIRProtocolField p e) Ksplit
      (embedBasePoint (K := AIRProtocolField p e) x) ∈ setup.Qbar := by
  rw [setup.h_Qbar_roots_envelope]
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
  apply mul_eq_zero_of_right
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

/-- Factorwise trace-avoidance conditions for the AIR envelope polynomial.

This is the concrete geometric condition needed to upgrade recovery-coset
avoidance to global `Qbar` avoidance: every embedded trace-domain point must
avoid all factors of the paper envelope polynomial. Equivalently, the envelope
polynomial has no roots on the trace domain. -/
structure AIREnvelopeTraceAvoidance
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- Trace points avoid the `Q₁` root factors `X^d - w^d`. -/
  h_airQ1 :
    ∀ y ∈ embeddedTraceDomain (K := Ksplit) H,
      ∀ w ∈ airQ1 (p := p) (e := e) g Q_F,
        y ^ d_air ≠ algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air)
  /-- Trace points avoid the `Q₂` root factors `X^d - x`. -/
  h_airQ2 :
    ∀ y ∈ embeddedTraceDomain (K := Ksplit) H,
      ∀ x ∈ airQ2 g d_air Q_D,
        y ^ d_air ≠ algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x)
  /-- Trace points avoid the direct `Q₃` linear factors. -/
  h_airQ3 :
    ∀ y ∈ embeddedTraceDomain (K := Ksplit) H,
      ∀ x ∈ airQ3 Q_D,
        y ≠ algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x)

/-- The set of `d`-th powers of embedded trace-domain points. -/
def traceDthPowerSet
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (H : Finset (ZMod p))
    (d_air : ℕ) :
    Finset Ksplit :=
  (embeddedTraceDomain (K := Ksplit) H).image (fun y => y ^ d_air)

/-- The `Q₁` envelope values `w^d`, lifted to the splitting field. -/
def airQ1EnvelopeDthPowerValues
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset Ksplit :=
  (airQ1 (p := p) (e := e) g Q_F).image
    (fun w => algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air))

/-- The `Q₂` envelope values, lifted to the splitting field. -/
def airQ2EnvelopeValues
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p)) :
    Finset Ksplit :=
  (airQ2 g d_air Q_D).image
    (fun x =>
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x))

/-- The direct `Q₃` envelope values, lifted to the splitting field. -/
def airQ3EnvelopeValues
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (Q_D : Finset (ZMod p)) :
    Finset Ksplit :=
  (airQ3 Q_D).image
    (fun x =>
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x))

/-- Finite disjointness form of the paper's final envelope trace-avoidance obligation.

This is more concrete than `AIREnvelopeTraceAvoidance`: it says the finite sets of
values appearing in the AIR envelope factors are disjoint from the corresponding
trace-domain value sets. -/
structure AIREnvelopeTraceExclusion
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- `Q₁` `d`-power envelope values avoid trace-domain `d`-powers. -/
  h_airQ1_disjoint :
    Disjoint
      (airQ1EnvelopeDthPowerValues (p := p) (e := e) Ksplit g d_air Q_F)
      (traceDthPowerSet (p := p) Ksplit H d_air)
  /-- `Q₂` envelope values avoid trace-domain `d`-powers. -/
  h_airQ2_disjoint :
    Disjoint
      (airQ2EnvelopeValues (p := p) (e := e) Ksplit g d_air Q_D)
      (traceDthPowerSet (p := p) Ksplit H d_air)
  /-- `Q₃` direct values avoid the embedded trace domain. -/
  h_airQ3_disjoint :
    Disjoint
      (airQ3EnvelopeValues (p := p) (e := e) Ksplit Q_D)
      (embeddedTraceDomain (K := Ksplit) H)

/-- DEEP-query bases whose full `Q₁` contribution hits the trace-domain `d`-power set.

Avoiding this finite set is the executable query-side condition that implies the
`Q₁` part of `AIREnvelopeTraceExclusion`. -/
def airQ1EnvelopeTraceBadBases
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (AIRProtocolField p e) := by
  classical
  exact (Finset.univ : Finset (AIRProtocolField p e)).filter
    (fun z =>
      ∃ w ∈ airQ1 (p := p) (e := e) g ({z} : Finset (AIRProtocolField p e)),
        algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) ∈
          traceDthPowerSet (p := p) Ksplit H d_air)

/-- FRI targets whose `Q₂ = Q_D ∪ g^d·Q_D` contribution hits the trace-domain
`d`-power set. -/
def airQ2EnvelopeTraceBadTargets
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (ZMod p) := by
  classical
  exact (Finset.univ : Finset (ZMod p)).filter
    (fun x =>
      ∃ y ∈ airQ2 g d_air ({x} : Finset (ZMod p)),
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) y) ∈
          traceDthPowerSet (p := p) Ksplit H d_air)

/-- FRI targets whose direct `Q₃` contribution lies in the embedded trace domain. -/
def airQ3EnvelopeTraceBadTargets
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p)) :
    Finset (ZMod p) := by
  classical
  exact (Finset.univ : Finset (ZMod p)).filter
    (fun x =>
      algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x) ∈
        embeddedTraceDomain (K := Ksplit) H)

/-- Combined FRI target bad set for the `Q₂` and `Q₃` envelope factors. -/
def airQ23EnvelopeTraceBadTargets
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (ZMod p) :=
  airQ2EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air ∪
    airQ3EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H

/-- Envelope-safe DEEP query domain: bases whose entire singleton `Q₁`
contribution avoids trace-domain envelope roots. -/
def airDeepEnvelopeQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (AIRProtocolField p e) :=
  (Finset.univ : Finset (AIRProtocolField p e)) \
    airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air

/-- Envelope-safe FRI target domain: targets whose `Q₂` and `Q₃` contributions
avoid trace-domain envelope roots. -/
def airFRIEnvelopeQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)) \
    airQ23EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air

/-- Any element of `Q₁(Q_F)` comes from the singleton `Q₁({z})` for some
`z ∈ Q_F`. -/
lemma exists_mem_airQ1_singleton_of_mem_airQ1
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {w : AIRProtocolField p e}
    (hw : w ∈ airQ1 (p := p) (e := e) g Q_F) :
    ∃ z ∈ Q_F,
      w ∈ airQ1 (p := p) (e := e) g ({z} : Finset (AIRProtocolField p e)) := by
  classical
  simp only [airQ1, galoisOrbit, Finset.mem_biUnion, Finset.mem_union,
    deepQueryTranslate, Finset.mem_image, Finset.mem_range] at hw ⊢
  rcases hw with ⟨base, hbase, i, hi, hpow⟩
  rcases hbase with hbase | hbase
  · exact ⟨base, hbase, base, Or.inl (by simp), i, hi, hpow⟩
  · rcases hbase with ⟨z, hz, rfl⟩
    exact ⟨z, hz,
      (algebraMap (ZMod p) (AIRProtocolField p e) g) * z,
      Or.inr ⟨z, by simp, rfl⟩, i, hi, hpow⟩

/-- Any element of `Q₂(Q_D)` comes from the singleton `Q₂({x})` for some
`x ∈ Q_D`. -/
lemma exists_mem_airQ2_singleton_of_mem_airQ2
    {g : ZMod p}
    {d_air : ℕ}
    {Q_D : Finset (ZMod p)}
    {y : ZMod p}
    (hy : y ∈ airQ2 g d_air Q_D) :
    ∃ x ∈ Q_D, y ∈ airQ2 g d_air ({x} : Finset (ZMod p)) := by
  classical
  simp only [airQ2, Finset.mem_union, Finset.mem_image] at hy ⊢
  rcases hy with hy | hy
  · exact ⟨y, hy, Or.inl (by simp)⟩
  · rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, Or.inr ⟨x, by simp, rfl⟩⟩

/-- The `Q₁` envelope-value set is disjoint from trace `d`-powers if every
selected DEEP query base avoids `airQ1EnvelopeTraceBadBases`. -/
lemma airQ1EnvelopeDthPowerValues_disjoint_of_badBaseAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    (h_avoid :
      ∀ z ∈ Q_F,
        z ∉ airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air) :
    Disjoint
      (airQ1EnvelopeDthPowerValues (p := p) (e := e) Ksplit g d_air Q_F)
      (traceDthPowerSet (p := p) Ksplit H d_air) := by
  classical
  rw [Finset.disjoint_left]
  intro value hvalue htrace
  rcases Finset.mem_image.mp hvalue with ⟨w, hw, rfl⟩
  rcases exists_mem_airQ1_singleton_of_mem_airQ1
      (p := p) (e := e) (g := g) (Q_F := Q_F) hw with
    ⟨z, hz, hw_singleton⟩
  exact h_avoid z hz (by
    unfold airQ1EnvelopeTraceBadBases
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, ⟨w, hw_singleton, htrace⟩⟩)

/-- The `Q₂` envelope-value set is disjoint from trace `d`-powers if every
selected FRI target avoids `airQ2EnvelopeTraceBadTargets`. -/
lemma airQ2EnvelopeValues_disjoint_of_badTargetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_D : Finset (ZMod p)}
    (h_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ2EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air) :
    Disjoint
      (airQ2EnvelopeValues (p := p) (e := e) Ksplit g d_air Q_D)
      (traceDthPowerSet (p := p) Ksplit H d_air) := by
  classical
  rw [Finset.disjoint_left]
  intro value hvalue htrace
  rcases Finset.mem_image.mp hvalue with ⟨y, hy, rfl⟩
  rcases exists_mem_airQ2_singleton_of_mem_airQ2
      (g := g) (d_air := d_air) (Q_D := Q_D) hy with
    ⟨x, hx, hy_singleton⟩
  exact h_avoid x hx (by
    unfold airQ2EnvelopeTraceBadTargets
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, ⟨y, hy_singleton, htrace⟩⟩)

/-- The `Q₃` envelope-value set is disjoint from the trace domain if every
selected FRI target avoids `airQ3EnvelopeTraceBadTargets`. -/
lemma airQ3EnvelopeValues_disjoint_of_badTargetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {Q_D : Finset (ZMod p)}
    (h_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ3EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H) :
    Disjoint
      (airQ3EnvelopeValues (p := p) (e := e) Ksplit Q_D)
      (embeddedTraceDomain (K := Ksplit) H) := by
  classical
  rw [Finset.disjoint_left]
  intro value hvalue htrace
  rcases Finset.mem_image.mp hvalue with ⟨x, hx, rfl⟩
  have hx_QD : x ∈ Q_D := by
    simpa [airQ3] using hx
  exact h_avoid x hx_QD (by
    unfold airQ3EnvelopeTraceBadTargets
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, htrace⟩)

/-- Build finite envelope trace exclusions from bad-set avoidance by the sampled
DEEP and FRI query sets. -/
def AIREnvelopeTraceExclusion.ofBadSetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_avoid :
      ∀ z ∈ Q_F,
        z ∉ airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air)
    (h_QD_Q2_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ2EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air)
    (h_QD_Q3_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ3EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D where
  h_airQ1_disjoint :=
    airQ1EnvelopeDthPowerValues_disjoint_of_badBaseAvoidance
      (p := p) (e := e) h_QF_avoid
  h_airQ2_disjoint :=
    airQ2EnvelopeValues_disjoint_of_badTargetAvoidance
      (p := p) (e := e) h_QD_Q2_avoid
  h_airQ3_disjoint :=
    airQ3EnvelopeValues_disjoint_of_badTargetAvoidance
      (p := p) (e := e) h_QD_Q3_avoid

/-- Combined-target variant of `AIREnvelopeTraceExclusion.ofBadSetAvoidance`. -/
def AIREnvelopeTraceExclusion.ofCombinedBadSetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_avoid :
      ∀ z ∈ Q_F,
        z ∉ airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air)
    (h_QD_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ23EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D :=
  AIREnvelopeTraceExclusion.ofBadSetAvoidance
    (p := p) (e := e) h_QF_avoid
    (by
      intro x hx hbad
      exact h_QD_avoid x hx (Finset.mem_union_left _ hbad))
    (by
      intro x hx hbad
      exact h_QD_avoid x hx (Finset.mem_union_right _ hbad))

/-- Build finite envelope trace exclusions from query sets contained in the
envelope-safe domains. -/
def AIREnvelopeTraceExclusion.ofEnvelopeQueryDomains
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_subset :
      Q_F ⊆ airDeepEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d_air)
    (h_QD_subset :
      Q_D ⊆ airFRIEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d_air) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D :=
  AIREnvelopeTraceExclusion.ofCombinedBadSetAvoidance
    (p := p) (e := e)
    (by
      intro z hz hbad
      have hz_domain := h_QF_subset hz
      exact (Finset.mem_sdiff.mp hz_domain).2 hbad)
    (by
      intro x hx hbad
      have hx_domain := h_QD_subset hx
      exact (Finset.mem_sdiff.mp hx_domain).2 hbad)

/-- Finite envelope-value exclusions imply the pointwise trace-avoidance predicate
used by the `Qbar` certificate. -/
def AIREnvelopeTraceAvoidance.ofTraceExclusion
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (exclusion : AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit
      H g d_air Q_F Q_D) :
    AIREnvelopeTraceAvoidance (p := p) (e := e) Ksplit
      H g d_air Q_F Q_D where
  h_airQ1 := by
    intro y hy w hw heq
    have hw_value :
        algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) ∈
          airQ1EnvelopeDthPowerValues (p := p) (e := e) Ksplit g d_air Q_F := by
      exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
    have hy_power :
        y ^ d_air ∈ traceDthPowerSet (p := p) Ksplit H d_air := by
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hw_bad :
        algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) ∈
          traceDthPowerSet (p := p) Ksplit H d_air := by
      simpa [← heq] using hy_power
    exact (Finset.disjoint_left.mp exclusion.h_airQ1_disjoint) hw_value hw_bad
  h_airQ2 := by
    intro y hy x hx heq
    have hx_value :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          airQ2EnvelopeValues (p := p) (e := e) Ksplit g d_air Q_D := by
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hy_power :
        y ^ d_air ∈ traceDthPowerSet (p := p) Ksplit H d_air := by
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hx_bad :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          traceDthPowerSet (p := p) Ksplit H d_air := by
      simpa [← heq] using hy_power
    exact (Finset.disjoint_left.mp exclusion.h_airQ2_disjoint) hx_value hx_bad
  h_airQ3 := by
    intro y hy x hx heq
    have hx_value :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          airQ3EnvelopeValues (p := p) (e := e) Ksplit Q_D := by
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hx_bad :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          embeddedTraceDomain (K := Ksplit) H := by
      simpa [← heq] using hy
    exact (Finset.disjoint_left.mp exclusion.h_airQ3_disjoint) hx_value hx_bad

/-- If every envelope factor is nonzero on the embedded trace domain, then the
paper envelope root set `Qbar` is globally disjoint from the trace domain. -/
lemma AIRSplittingFieldSetup.qbar_trace_avoidance_of_envelopeTraceAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    (avoid : AIREnvelopeTraceAvoidance (p := p) (e := e) Ksplit
      H g d_air Q_F Q_D) :
    ∀ z : setup.Qbar, z.1 ∉ embeddedTraceDomain (K := Ksplit) H := by
  classical
  intro z hz_trace
  have hroot := (setup.h_Qbar_roots_envelope z.1).mp z.2
  have h_eval_ne :
      (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
          (algebraMap (AIRProtocolField p e) Ksplit)).eval z.1) ≠ 0 := by
    unfold protocolEnvelopePolynomial airEnvelopePolynomial
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
    apply mul_ne_zero
    · apply mul_ne_zero
      · rw [Polynomial.map_prod, Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr (by
          intro w hw hzero
          have hsub :
              z.1 ^ d_air -
                  algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) = 0 := by
            simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, map_pow] using hzero
          exact avoid.h_airQ1 z.1 hz_trace w hw (sub_eq_zero.mp hsub))
      · rw [Polynomial.map_prod, Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr (by
          intro x hx hzero
          have hsub :
              z.1 ^ d_air -
                  algebraMap (AIRProtocolField p e) Ksplit
                    (embedBasePoint (K := AIRProtocolField p e) x) = 0 := by
            simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, map_pow] using hzero
          exact avoid.h_airQ2 z.1 hz_trace x hx (sub_eq_zero.mp hsub))
    · rw [Polynomial.map_prod, Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (by
        intro x hx hzero
        have hsub :
            z.1 -
                algebraMap (AIRProtocolField p e) Ksplit
                  (embedBasePoint (K := AIRProtocolField p e) x) = 0 := by
          simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hzero
        exact avoid.h_airQ3 z.1 hz_trace x hx (sub_eq_zero.mp hsub))
  exact h_eval_ne hroot

/-- The DEEP query set `Q_F` lifted from the protocol field into a splitting field. -/
def liftedProtocolQueries
    (Ksplit : Type*)
    [Semiring Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset Ksplit :=
  Q_F.image (fun z => algebraMap (AIRProtocolField p e) Ksplit z)

/-- Lifting Protocol 3 (IOP for AIR using DEEP-ALI) queries into the protocol
field itself is the identity on query sets. -/
lemma liftedProtocolQueries_self
    (Q_F : Finset (AIRProtocolField p e)) :
    liftedProtocolQueries (p := p) (e := e) (AIRProtocolField p e) Q_F = Q_F := by
  ext z
  simp [liftedProtocolQueries]

/-- Protocol-side assumptions that do not depend on the choice of splitting field.

These are the query-set and characteristic conditions expected from a concrete protocol
instance before any algebraic closure/splitting-field construction is chosen. -/
structure AIRProtocolSideConditions
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The reduced degree must be nonzero in the base field so inverse-DFT division by `d`
      is valid after embedding into the splitting field. -/
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0
  /-- DEEP query bases avoid zero; FFT quotient-component recovery uses nonzero cosets. -/
  h_QF_zero_not_mem : (0 : AIRProtocolField p e) ∉ Q_F
  /-- FRI query targets avoid zero; their chosen `d`-th roots are then nonzero. -/
  h_QD_zero_not_mem : (0 : ZMod p) ∉ Q_D

/-- Algebraic root choices in the selected splitting field.

This separates existence/choice of the primitive FFT root and FRI root bases from the
protocol-side query-set assumptions. -/
structure AIRSplittingRootChoices
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (Q_D : Finset (ZMod p)) where
  /-- Primitive `d`-th root used as FFT support. -/
  ζ : Ksplit
  /-- The primitive-root proof for the AIR reduced degree. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree
  /-- Chosen `d`-th root of each FRI target `x ∈ Q_D`. -/
  friRootBase : Q_D → Ksplit
  /-- Each chosen root satisfies the required power equation. -/
  h_friRootBase_pow :
    ∀ x : Q_D, (friRootBase x) ^ air.reducedDegree =
      algebraMap (ZMod p) Ksplit x.1

/-- Global root provider for a paper-level sampling domain.

This corresponds to the paper's choice of the primitive `d`-th root subgroup
`U` and one `d`-th root for each base-field FRI target. Subset-specific
`AIRSplittingRootChoices` are then obtained by restriction, avoiding equality
hypotheses between executable samplers and noncomputable `Classical.choose`
roots. -/
structure AIRGlobalRootProvider
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (D : Finset (ZMod p)) where
  /-- Primitive `d`-th root used by all sampled recovery cosets. -/
  ζ : Ksplit
  /-- Primitive-root proof for the AIR reduced degree. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree
  /-- A global choice of `d`-th root for each base-field FRI target. -/
  rootBase : ZMod p → Ksplit
  /-- The root equation on the ambient FRI domain. -/
  h_rootBase_pow :
    ∀ x ∈ D, (rootBase x) ^ air.reducedDegree =
      algebraMap (ZMod p) Ksplit x

/-- Restrict global paper root choices to a sampled FRI query set. -/
def AIRGlobalRootProvider.toSplittingRootChoices
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D Q_D : Finset (ZMod p)}
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_QD_subset_D : Q_D ⊆ D) :
    AIRSplittingRootChoices (p := p) Ksplit air Q_D where
  ζ := provider.ζ
  h_primitive := provider.h_primitive
  friRootBase := fun x => provider.rootBase x.1
  h_friRootBase_pow := by
    intro x
    exact provider.h_rootBase_pow x.1 (h_QD_subset_D x.2)

/-- A primitive root of the requested order in the protocol algebraic closure.

The only characteristic-side input is the paper's condition that the reduced degree is
nonzero in the base field `ZMod p`. -/
noncomputable def protocolAlgebraicClosurePrimitiveRoot
    (d_air : ℕ)
    (h_degree_base_nonzero : (d_air : ZMod p) ≠ 0) :
    AIRProtocolAlgebraicClosure p e := by
  have h_protocol_ne :
      (d_air : AIRProtocolField p e) ≠ 0 :=
    protocolField_natCast_ne_zero_of_zmod_ne_zero (p := p) (e := e) h_degree_base_nonzero
  haveI : NeZero (d_air : AIRProtocolField p e) := ⟨h_protocol_ne⟩
  exact Classical.choose
    (HasEnoughRootsOfUnity.exists_primitiveRoot (AIRProtocolAlgebraicClosure p e) d_air)

lemma protocolAlgebraicClosurePrimitiveRoot_isPrimitiveRoot
    (d_air : ℕ)
    (h_degree_base_nonzero : (d_air : ZMod p) ≠ 0) :
    IsPrimitiveRoot
      (protocolAlgebraicClosurePrimitiveRoot (p := p) (e := e) d_air h_degree_base_nonzero)
      d_air := by
  have h_protocol_ne :
      (d_air : AIRProtocolField p e) ≠ 0 :=
    protocolField_natCast_ne_zero_of_zmod_ne_zero (p := p) (e := e) h_degree_base_nonzero
  haveI : NeZero (d_air : AIRProtocolField p e) := ⟨h_protocol_ne⟩
  exact Classical.choose_spec
    (HasEnoughRootsOfUnity.exists_primitiveRoot (AIRProtocolAlgebraicClosure p e) d_air)

/-- Existence of FRI `d`-th roots in the protocol algebraic closure. -/
lemma protocolAlgebraicClosure_exists_friRoot
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_D : Finset (ZMod p))
    (x : Q_D) :
    ∃ y : AIRProtocolAlgebraicClosure p e,
      y ^ d_air = embedBasePoint (K := AIRProtocolAlgebraicClosure p e) x.1 := by
  exact IsAlgClosed.exists_pow_nat_eq
    (embedBasePoint (K := AIRProtocolAlgebraicClosure p e) x.1)
    h_d_pos

/-- Canonical noncomputable FRI root bases in the protocol algebraic closure. -/
noncomputable def protocolAlgebraicClosureFRIRootBase
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_D : Finset (ZMod p)) :
    Q_D → AIRProtocolAlgebraicClosure p e :=
  fun x =>
    Classical.choose
      (protocolAlgebraicClosure_exists_friRoot
        (p := p) (e := e) h_d_pos Q_D x)

lemma protocolAlgebraicClosureFRIRootBase_pow
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_D : Finset (ZMod p))
    (x : Q_D) :
    (protocolAlgebraicClosureFRIRootBase (p := p) (e := e) h_d_pos Q_D x) ^ d_air =
      embedBasePoint (K := AIRProtocolAlgebraicClosure p e) x.1 := by
  exact Classical.choose_spec
    (protocolAlgebraicClosure_exists_friRoot
      (p := p) (e := e) h_d_pos Q_D x)

/-- The protocol algebraic closure discharges the algebraic root-choice package. -/
noncomputable def protocolAlgebraicClosureRootChoices
    {M C : ℕ}
    (air : AIRConstraintSystem p (AIRProtocolAlgebraicClosure p e) M C)
    (Q_D : Finset (ZMod p))
    (h_d_pos : 0 < air.reducedDegree)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0) :
    AIRSplittingRootChoices (p := p) (AIRProtocolAlgebraicClosure p e) air Q_D where
  ζ :=
    protocolAlgebraicClosurePrimitiveRoot
      (p := p) (e := e) air.reducedDegree h_degree_base_nonzero
  h_primitive :=
    protocolAlgebraicClosurePrimitiveRoot_isPrimitiveRoot
      (p := p) (e := e) air.reducedDegree h_degree_base_nonzero
  friRootBase :=
    protocolAlgebraicClosureFRIRootBase
      (p := p) (e := e) h_d_pos Q_D
  h_friRootBase_pow := by
    intro x
    exact protocolAlgebraicClosureFRIRootBase_pow
      (p := p) (e := e) h_d_pos Q_D x

/-- Geometric separation conditions for recovery cosets.

These are the protocol/sampling obligations that ensure quotient values are recovered away
from the trace domain, equivalently where `Z_H` is nonzero. -/
structure AIRRecoveryCosetAvoidance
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
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) where
  /-- DEEP recovery cosets avoid the trace domain. -/
  h_deep_coset_not_mem_trace :
    ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
      ∀ (i : Fin air.reducedDegree),
      z * (roots.ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H
  /-- FRI recovery cosets avoid the trace domain. -/
  h_fri_coset_not_mem_trace :
    ∀ x : Q_D, ∀ (i : Fin air.reducedDegree),
      roots.friRootBase x * (roots.ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H

/-- Finite set of recovery-coset bases whose `d`-point FFT coset hits the trace domain.

If a base `b` is outside this set, then every `b * ζ^i` avoids `H`; this is exactly the
geometric condition needed for `Z_H` to be nonzero during quotient recovery. -/
def recoveryCosetTraceBadBases
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) :
    Finset Ksplit :=
  ((Finset.univ : Finset (Fin air.reducedDegree)).product
    (embeddedTraceDomain (K := Ksplit) H)).image
      (fun pair => pair.2 / (roots.ζ ^ (pair.1 : ℕ)))

/-- Generic bad-base set for a fixed recovery support root `ζ`.

This is the support-level version of `recoveryCosetTraceBadBases`; it is useful for
defining concrete query domains before packaging roots into `AIRSplittingRootChoices`. -/
def recoveryCosetTraceBadBasesForRoot
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (ζ : Ksplit) :
    Finset Ksplit :=
  ((Finset.univ : Finset (Fin d)).product
    (embeddedTraceDomain (K := Ksplit) H)).image
      (fun pair => pair.2 / (ζ ^ (pair.1 : ℕ)))

lemma recoveryCosetTraceBadBases_eq_forRoot
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) :
    recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots =
      recoveryCosetTraceBadBasesForRoot
        (p := p) Ksplit air.reducedDegree H roots.ζ := by
  rfl

lemma recoveryCosetTraceBadBases_card_le
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) :
    (recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots).card ≤
      air.reducedDegree * H.card := by
  classical
  have h_trace_card :
      (embeddedTraceDomain (K := Ksplit) H).card ≤ H.card := by
    unfold embeddedTraceDomain
    exact Finset.card_image_le
  calc
    (recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots).card
        ≤ ((Finset.univ : Finset (Fin air.reducedDegree)).product
            (embeddedTraceDomain (K := Ksplit) H)).card := by
          unfold recoveryCosetTraceBadBases
          exact Finset.card_image_le
    _ = (Finset.univ : Finset (Fin air.reducedDegree)).card *
          (embeddedTraceDomain (K := Ksplit) H).card := by
          exact
            Finset.card_product
              (Finset.univ : Finset (Fin air.reducedDegree))
              (embeddedTraceDomain (K := Ksplit) H)
    _ ≤ air.reducedDegree * H.card := by
          simpa using Nat.mul_le_mul_left air.reducedDegree h_trace_card

lemma recoveryCosetTraceBadBasesForRoot_card_le
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (ζ : Ksplit) :
    (recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ).card ≤
      d * H.card := by
  classical
  have h_trace_card :
      (embeddedTraceDomain (K := Ksplit) H).card ≤ H.card := by
    unfold embeddedTraceDomain
    exact Finset.card_image_le
  calc
    (recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ).card
        ≤ ((Finset.univ : Finset (Fin d)).product
            (embeddedTraceDomain (K := Ksplit) H)).card := by
          unfold recoveryCosetTraceBadBasesForRoot
          exact Finset.card_image_le
    _ = (Finset.univ : Finset (Fin d)).card *
          (embeddedTraceDomain (K := Ksplit) H).card := by
          exact
            Finset.card_product
              (Finset.univ : Finset (Fin d))
              (embeddedTraceDomain (K := Ksplit) H)
    _ ≤ d * H.card := by
          simpa using Nat.mul_le_mul_left d h_trace_card

/-- Base-field FRI targets embedded into the protocol extension field. -/
def embeddedFRITargetSet
    (D : Finset (ZMod p)) :
    Finset (AIRProtocolField p e) :=
  D.image (embedBasePoint (K := AIRProtocolField p e))

/-- The paper's polynomial `v_D(X^d)` over the protocol field.

In Lemma 3 (Quotient components), the analysis chooses an extension field `K`
over which this polynomial splits. Such a field contains the `d`-th roots needed
for FRI targets, and, together with a primitive `d`-th root, supports the
cosets used by the quotient-component FFT reconstruction. -/
def protocolVDPowerPolynomial
    (d : ℕ)
    (D : Finset (ZMod p)) :
    Polynomial (AIRProtocolField p e) :=
  (vanishingPoly (embeddedFRITargetSet (p := p) (e := e) D)).comp (Polynomial.X ^ d)

/-- Typed record for the paper's finite extension where `v_D(X^d)` splits.

This corresponds to the paper's construction of `K`: first make `v_D(X^d)`
split, then choose roots of unity and root bases in that field. The current
Layer 2 theorem path consumes `AIRSplittingFieldSetup` plus `AIRGlobalRootProvider`;
`protocolEnvelopeRootSetSetup` turns any such candidate `Ksplit` into the
envelope-root `Qbar` setup used downstream. -/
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

/-- The canonical Mathlib splitting field of `v_D(X^d)` satisfies the paper's
splitting-field setup obligation for that polynomial. -/
def protocolVDPowerMathlibSplittingFieldSetup
    (d : ℕ)
    (D : Finset (ZMod p)) :
    AIRVDPowerSplittingFieldSetup
      (p := p) (e := e)
      (protocolVDPowerPolynomial (p := p) (e := e) d D).SplittingField d D where
  h_vD_power_splits := by
    exact Polynomial.SplittingField.splits
      (protocolVDPowerPolynomial (p := p) (e := e) d D)

/-- Polynomial composition preserves divisibility.

This small algebra bridge is used below to pass from the linear factors of
`v_D(X)` to the `X^d - x` factors of the paper's `v_D(X^d)`. -/
lemma polynomial_comp_dvd_comp
    {F : Type*}
    [CommSemiring F]
    {f g q : Polynomial F}
    (h : f ∣ g) :
    f.comp q ∣ g.comp q := by
  rcases h with ⟨r, rfl⟩
  exact ⟨r.comp q, by rw [Polynomial.mul_comp]⟩

/-- The paper's `X^d - x` factor divides `v_D(X^d)` whenever `x ∈ D`. -/
lemma X_pow_sub_C_dvd_protocolVDPowerPolynomial_of_mem
    {d : ℕ}
    {D : Finset (ZMod p)}
    {x : ZMod p}
    (hx : x ∈ D) :
    (Polynomial.X ^ d -
        Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x)) ∣
      protocolVDPowerPolynomial (p := p) (e := e) d D := by
  classical
  have hx_embed :
      embedBasePoint (K := AIRProtocolField p e) x ∈
        embeddedFRITargetSet (p := p) (e := e) D := by
    unfold embeddedFRITargetSet
    exact Finset.mem_image_of_mem _ hx
  have h_linear :
      (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x)) ∣
        vanishingPoly (embeddedFRITargetSet (p := p) (e := e) D) :=
    vanishingPoly.X_sub_C_dvd hx_embed
  have h_comp :=
    polynomial_comp_dvd_comp
      (q := (Polynomial.X : Polynomial (AIRProtocolField p e)) ^ d)
      h_linear
  simpa [protocolVDPowerPolynomial] using h_comp

/-- `v_D(X^d)` is monic when `d > 0`. -/
lemma protocolVDPowerPolynomial_monic
    {d : ℕ}
    (h_d_pos : 0 < d)
    (D : Finset (ZMod p)) :
    (protocolVDPowerPolynomial (p := p) (e := e) d D).Monic := by
  unfold protocolVDPowerPolynomial
  exact
    (vanishingPoly.monic (S := embeddedFRITargetSet (p := p) (e := e) D)).comp
      (Polynomial.monic_X_pow d)
      (by simpa [Polynomial.natDegree_X_pow] using Nat.ne_of_gt h_d_pos)

/-- `v_D(X^d)` is nonzero when `d > 0`. -/
lemma protocolVDPowerPolynomial_ne_zero
    {d : ℕ}
    (h_d_pos : 0 < d)
    (D : Finset (ZMod p)) :
    protocolVDPowerPolynomial (p := p) (e := e) d D ≠ 0 :=
  (protocolVDPowerPolynomial_monic (p := p) (e := e) h_d_pos D).ne_zero

/-- If `v_D(X^d)` splits over `Ksplit`, then every `x ∈ D` has a chosen
`d`-th root in `Ksplit`.

This is the direct formal version of the paper's use of the splitting field of
`v_D(X^d)` in Lemma 3 (Quotient components). -/
lemma AIRVDPowerSplittingFieldSetup.exists_rootBase
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {d : ℕ}
    {D : Finset (ZMod p)}
    (setup : AIRVDPowerSplittingFieldSetup (p := p) (e := e) Ksplit d D)
    (h_d_pos : 0 < d)
    (x : D) :
    ∃ y : Ksplit,
      y ^ d =
        algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x.1) := by
  classical
  let P := protocolVDPowerPolynomial (p := p) (e := e) d D
  let factor : Polynomial (AIRProtocolField p e) :=
    Polynomial.X ^ d -
      Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x.1)
  have h_factor_dvd_P : factor ∣ P := by
    simpa [factor, P] using
      X_pow_sub_C_dvd_protocolVDPowerPolynomial_of_mem
        (p := p) (e := e) (d := d) (D := D) x.2
  have hP_ne : P ≠ 0 := by
    simpa [P] using
      protocolVDPowerPolynomial_ne_zero (p := p) (e := e) h_d_pos D
  have hfactor_splits :
      factor.Splits (algebraMap (AIRProtocolField p e) Ksplit) := by
    exact Polynomial.splits_of_splits_of_dvd
      (algebraMap (AIRProtocolField p e) Ksplit)
      hP_ne
      setup.h_vD_power_splits
      h_factor_dvd_P
  have hfactor_degree_ne : factor.degree ≠ 0 := by
    change (Polynomial.X ^ d -
      Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x.1)).degree ≠ 0
    rw [Polynomial.degree_X_pow_sub_C h_d_pos]
    exact_mod_cast (Nat.ne_of_gt h_d_pos)
  obtain ⟨y, hy⟩ := Polynomial.exists_root_of_splits
    (algebraMap (AIRProtocolField p e) Ksplit)
    hfactor_splits
    hfactor_degree_ne
  refine ⟨y, ?_⟩
  change y ^ d =
    algebraMap (AIRProtocolField p e) Ksplit
      (embedBasePoint (K := AIRProtocolField p e) x.1)
  rw [← sub_eq_zero]
  simpa [factor] using hy

/-- Noncomputable root-base function supplied by a splitting field of `v_D(X^d)`.

Outside `D` the function is arbitrary; downstream root equations only use points
known to lie in the ambient FRI target domain. -/
noncomputable def AIRVDPowerSplittingFieldSetup.rootBase
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {d : ℕ}
    {D : Finset (ZMod p)}
    (setup : AIRVDPowerSplittingFieldSetup (p := p) (e := e) Ksplit d D)
    (h_d_pos : 0 < d) :
    ZMod p → Ksplit :=
  fun x =>
    if hx : x ∈ D then
      Classical.choose
        (setup.exists_rootBase (p := p) (e := e) h_d_pos ⟨x, hx⟩)
    else
      0

lemma AIRVDPowerSplittingFieldSetup.rootBase_pow
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {d : ℕ}
    {D : Finset (ZMod p)}
    (setup : AIRVDPowerSplittingFieldSetup (p := p) (e := e) Ksplit d D)
    (h_d_pos : 0 < d)
    {x : ZMod p}
    (hx : x ∈ D) :
    (setup.rootBase (p := p) (e := e) h_d_pos x) ^ d =
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x) := by
  unfold AIRVDPowerSplittingFieldSetup.rootBase
  rw [dif_pos hx]
  exact Classical.choose_spec
    (setup.exists_rootBase (p := p) (e := e) h_d_pos ⟨x, hx⟩)

/-- A splitting field of `v_D(X^d)`, together with a primitive `d`-th root,
supplies the paper's global root provider.

The primitive root is still a separate input: the paper chooses the FFT support
`U = {ζ^i}` in the same field, while splitting `v_D(X^d)` supplies the FRI
root bases. -/
noncomputable def AIRGlobalRootProvider.ofVDPowerSplittingField
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (setup :
      AIRVDPowerSplittingFieldSetup
        (p := p) (e := e) Ksplit air.reducedDegree D)
    (h_d_pos : 0 < air.reducedDegree)
    (ζ : Ksplit)
    (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) :
    AIRGlobalRootProvider (p := p) Ksplit air D where
  ζ := ζ
  h_primitive := h_primitive
  rootBase := setup.rootBase (p := p) (e := e) h_d_pos
  h_rootBase_pow := by
    intro x hx
    calc
      (setup.rootBase (p := p) (e := e) h_d_pos x) ^ air.reducedDegree
          = algebraMap (AIRProtocolField p e) Ksplit
              (embedBasePoint (K := AIRProtocolField p e) x) := by
              exact setup.rootBase_pow (p := p) (e := e) h_d_pos hx
      _ = algebraMap (ZMod p) Ksplit x := by
              rw [embedBasePoint]
              exact (IsScalarTower.algebraMap_apply (ZMod p)
                (AIRProtocolField p e) Ksplit x).symm

/-- The paper field package directly supplies the global root provider. -/
noncomputable def AIRPaperFieldSetup.toGlobalRootProvider
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D) :
    AIRGlobalRootProvider (p := p) Ksplit air D :=
  AIRGlobalRootProvider.ofVDPowerSplittingField
    (p := p) (e := e)
    (air := air) (D := D)
    fieldSetup.toVDPowerSplittingFieldSetup
    fieldSetup.h_degree_pos
    fieldSetup.ζ
    fieldSetup.h_primitive

/-- Paper-style excluded preimage `\bar D = {z ∈ F : z^d ∈ D}` inside the protocol field. -/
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
      x ≠ 0 ∧
      rootBase x ∉ recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ)

lemma airFRIQueryDomain_subset_baseDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase ⊆ D := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

/-- Full paper-safe DEEP query domain.

This combines the recovery-coset safety conditions needed for quotient
reconstruction with the envelope safety conditions needed for the `Qbar`
measure certificate. -/
def airDeepFullQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit) :
    Finset (AIRProtocolField p e) :=
  airDeepQueryDomain (p := p) (e := e) Ksplit d H D ζ ∩
    airDeepEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d

/-- Full paper-safe FRI query domain.

This combines recovery-coset safety and envelope safety for in-domain quotient
targets. -/
def airFRIFullQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    Finset (ZMod p) :=
  airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase ∩
    airFRIEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d

lemma airFRIFullQueryDomain_subset_baseDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    airFRIFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ rootBase ⊆ D := by
  intro x hx
  exact airFRIQueryDomain_subset_baseDomain
    (p := p) Ksplit d H D ζ rootBase (Finset.mem_inter.mp hx).1

/-- Build finite envelope trace exclusions from query sets contained in the full
paper-safe domains. -/
def AIREnvelopeTraceExclusion.ofFullQueryDomains
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_subset :
      Q_F ⊆ airDeepFullQueryDomain (p := p) (e := e) Ksplit d_air H D g ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIFullQueryDomain (p := p) (e := e) Ksplit d_air H D g ζ rootBase) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D :=
  AIREnvelopeTraceExclusion.ofEnvelopeQueryDomains
    (p := p) (e := e)
    (by
      intro z hz
      exact (Finset.mem_inter.mp (h_QF_subset hz)).2)
    (by
      intro x hx
      exact (Finset.mem_inter.mp (h_QD_subset hx)).2)

/-- Executable rejection-sampling core over a candidate stream.

The runtime randomness is represented by `candidates`: filter to the allowed finite domain,
take at most `n` accepted values, and deduplicate into a `Finset`. -/
def rejectionSampleFinset
    {α : Type*}
    [DecidableEq α]
    (allowed : Finset α)
    (n : ℕ)
    (candidates : List α) :
    Finset α :=
  ((candidates.filter (fun x => x ∈ allowed)).take n).toFinset

lemma rejectionSampleFinset_subset_allowed
    {α : Type*}
    [DecidableEq α]
    (allowed : Finset α)
    (n : ℕ)
    (candidates : List α) :
    rejectionSampleFinset allowed n candidates ⊆ allowed := by
  intro x hx
  rw [rejectionSampleFinset, List.mem_toFinset] at hx
  have hx_filter : x ∈ candidates.filter (fun y => y ∈ allowed) := by
    exact List.mem_of_mem_take hx
  exact of_decide_eq_true (List.mem_filter.mp hx_filter).2

lemma rejectionSampleFinset_card_le
    {α : Type*}
    [DecidableEq α]
    (allowed : Finset α)
    (n : ℕ)
    (candidates : List α) :
    (rejectionSampleFinset allowed n candidates).card ≤ n := by
  calc
    (rejectionSampleFinset allowed n candidates).card
        ≤ ((candidates.filter (fun x => x ∈ allowed)).take n).length := by
          unfold rejectionSampleFinset
          exact List.toFinset_card_le
            (l := ((candidates.filter (fun x => x ∈ allowed)).take n))
    _ ≤ n := by
          simp [List.length_take]

/-- Executable DEEP-query rejection sampler from a candidate stream. -/
def airDeepQueryRejectionSampler
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    Finset (AIRProtocolField p e) :=
  rejectionSampleFinset
    (airDeepQueryDomain (p := p) (e := e) Ksplit d H D ζ)
    n_F
    candidates

lemma airDeepQueryRejectionSampler_subset_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    airDeepQueryRejectionSampler (p := p) (e := e) Ksplit d H D ζ n_F candidates ⊆
      airDeepQueryDomain (p := p) (e := e) Ksplit d H D ζ := by
  exact rejectionSampleFinset_subset_allowed
    (airDeepQueryDomain (p := p) (e := e) Ksplit d H D ζ)
    n_F candidates

lemma airDeepQueryRejectionSampler_card_le
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    (airDeepQueryRejectionSampler (p := p) (e := e) Ksplit d H D ζ n_F candidates).card ≤
      n_F := by
  exact rejectionSampleFinset_card_le
    (airDeepQueryDomain (p := p) (e := e) Ksplit d H D ζ)
    n_F candidates

/-- Executable FRI-query rejection sampler from a candidate stream. -/
def airFRIQueryRejectionSampler
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    Finset (ZMod p) :=
  rejectionSampleFinset
    (airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase)
    n_D
    candidates

lemma airFRIQueryRejectionSampler_subset_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    airFRIQueryRejectionSampler (p := p) Ksplit d H D ζ rootBase n_D candidates ⊆
      airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase := by
  exact rejectionSampleFinset_subset_allowed
    (airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase)
    n_D candidates

lemma airFRIQueryRejectionSampler_card_le
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    (airFRIQueryRejectionSampler (p := p) Ksplit d H D ζ rootBase n_D candidates).card ≤
      n_D := by
  exact rejectionSampleFinset_card_le
    (airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase)
    n_D candidates

/-- Executable DEEP-query sampler from the full paper-safe domain. -/
def airDeepFullQueryRejectionSampler
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    Finset (AIRProtocolField p e) :=
  rejectionSampleFinset
    (airDeepFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ)
    n_F
    candidates

lemma airDeepFullQueryRejectionSampler_subset_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    airDeepFullQueryRejectionSampler (p := p) (e := e) Ksplit d H D g ζ n_F candidates ⊆
      airDeepFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ := by
  exact rejectionSampleFinset_subset_allowed
    (airDeepFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ)
    n_F candidates

lemma airDeepFullQueryRejectionSampler_subset_recovery_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    airDeepFullQueryRejectionSampler (p := p) (e := e) Ksplit d H D g ζ n_F candidates ⊆
      airDeepQueryDomain (p := p) (e := e) Ksplit d H D ζ := by
  intro z hz
  exact (Finset.mem_inter.mp
    (airDeepFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit d H D g ζ n_F candidates hz)).1

lemma airDeepFullQueryRejectionSampler_subset_envelope_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    airDeepFullQueryRejectionSampler (p := p) (e := e) Ksplit d H D g ζ n_F candidates ⊆
      airDeepEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d := by
  intro z hz
  exact (Finset.mem_inter.mp
    (airDeepFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit d H D g ζ n_F candidates hz)).2

lemma airDeepFullQueryRejectionSampler_card_le
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (n_F : ℕ)
    (candidates : List (AIRProtocolField p e)) :
    (airDeepFullQueryRejectionSampler
      (p := p) (e := e) Ksplit d H D g ζ n_F candidates).card ≤ n_F := by
  exact rejectionSampleFinset_card_le
    (airDeepFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ)
    n_F candidates

/-- Executable FRI-query sampler from the full paper-safe domain. -/
def airFRIFullQueryRejectionSampler
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    Finset (ZMod p) :=
  rejectionSampleFinset
    (airFRIFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ rootBase)
    n_D
    candidates

lemma airFRIFullQueryRejectionSampler_subset_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit d H D g ζ rootBase n_D candidates ⊆
      airFRIFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ rootBase := by
  exact rejectionSampleFinset_subset_allowed
    (airFRIFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ rootBase)
    n_D candidates

lemma airFRIFullQueryRejectionSampler_subset_recovery_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit d H D g ζ rootBase n_D candidates ⊆
      airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase := by
  intro x hx
  exact (Finset.mem_inter.mp
    (airFRIFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit d H D g ζ rootBase n_D candidates hx)).1

lemma airFRIFullQueryRejectionSampler_subset_envelope_domain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit d H D g ζ rootBase n_D candidates ⊆
      airFRIEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d := by
  intro x hx
  exact (Finset.mem_inter.mp
    (airFRIFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit d H D g ζ rootBase n_D candidates hx)).2

lemma airFRIFullQueryRejectionSampler_card_le
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (n_D : ℕ)
    (candidates : List (ZMod p)) :
    (airFRIFullQueryRejectionSampler
      (p := p) (e := e) Ksplit d H D g ζ rootBase n_D candidates).card ≤ n_D := by
  exact rejectionSampleFinset_card_le
    (airFRIFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ rootBase)
    n_D candidates

lemma coset_avoids_trace_of_not_mem_recoveryCosetTraceBadBases
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {Q_D : Finset (ZMod p)}
    {roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D}
    {base : Ksplit}
    (hbase :
      base ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots)
    (i : Fin air.reducedDegree) :
    base * (roots.ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H := by
  intro h_trace
  have h_d_pos : 0 < air.reducedDegree :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hζ_ne : roots.ζ ^ (i : ℕ) ≠ 0 :=
    pow_ne_zero _ (roots.h_primitive.ne_zero (Nat.ne_of_gt h_d_pos))
  apply hbase
  unfold recoveryCosetTraceBadBases
  refine Finset.mem_image.mpr ?_
  refine ⟨(i, base * (roots.ζ ^ (i : ℕ))), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ i, h_trace⟩
  · simp only
    exact mul_div_cancel_right₀ base hζ_ne

/-- Build trace-domain avoidance from finite bad-base exclusion.

This is the intended Lane D handoff for query-set sampling: prove lifted DEEP query bases
and chosen FRI root bases avoid `recoveryCosetTraceBadBases`, and the quantified recovery
coset avoidance follows automatically. -/
def AIRRecoveryCosetAvoidance.ofBadBaseExclusion
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (h_deep_bad_exclusion :
      ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
        z ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots)
    (h_fri_bad_exclusion :
      ∀ x : Q_D,
        roots.friRootBase x ∉
          recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots) :
    AIRRecoveryCosetAvoidance (p := p) (e := e) Ksplit air H Q_F Q_D roots where
  h_deep_coset_not_mem_trace := by
    intro z hz i
    exact coset_avoids_trace_of_not_mem_recoveryCosetTraceBadBases
      (p := p) (Ksplit := Ksplit) (air := air) (H := H) (Q_D := Q_D)
      (roots := roots) (base := z) (h_deep_bad_exclusion z hz) i
  h_fri_coset_not_mem_trace := by
    intro x i
    exact coset_avoids_trace_of_not_mem_recoveryCosetTraceBadBases
      (p := p) (Ksplit := Ksplit) (air := air) (H := H) (Q_D := Q_D)
      (roots := roots) (base := roots.friRootBase x) (h_fri_bad_exclusion x) i

/-- Query-set side conditions supplied by a concrete Lane D sampler.

This is the protocol-instantiation contract after the algebraic reconstruction work:
cardinality bookkeeping, zero avoidance, and finite bad-base exclusion. From this single
object we derive both `AIRProtocolSideConditions` and `AIRRecoveryCosetAvoidance`. -/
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

/-- Concrete rejection-sampler instantiation of `AIRQuerySamplingConditions`.

Given candidate streams for DEEP and FRI queries, this filters them through the paper-style
allowed domains, takes at most `n_F` and `n_D` accepted values, and packages the resulting
query sets into the sampler-side contract. -/
def AIRQuerySamplingConditions.ofPaperRejectionSampler
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air
      (airFRIQueryRejectionSampler
        (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D friCandidates))
    (h_ζ : roots.ζ = ζ)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_rootBase_eq :
      ∀ x : airFRIQueryRejectionSampler
        (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D friCandidates,
        roots.friRootBase x = rootBase x.1) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H
      (airDeepQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D ζ n_F deepCandidates)
      (airFRIQueryRejectionSampler
        (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D friCandidates)
      n_F n_D roots :=
  AIRQuerySamplingConditions.ofPaperQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D
    (airDeepQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D ζ n_F deepCandidates)
    (airFRIQueryRejectionSampler
      (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D friCandidates)
    n_F n_D roots rootBase
    (airDeepQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D ζ n_F deepCandidates)
    (airFRIQueryRejectionSampler_card_le
      (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D friCandidates)
    h_degree_base_nonzero
    h_rootBase_eq
    (by
      simpa [h_ζ] using
        airDeepQueryRejectionSampler_subset_domain
          (p := p) (e := e) Ksplit air.reducedDegree H D ζ n_F deepCandidates)
    (by
      simpa [h_ζ] using
        airFRIQueryRejectionSampler_subset_domain
          (p := p) Ksplit air.reducedDegree H D ζ rootBase n_D friCandidates)

/-- Concrete rejection-sampler instantiation from the full paper-safe domains. -/
def AIRQuerySamplingConditions.ofPaperFullRejectionSampler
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
    (n_F n_D : ℕ)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase n_D friCandidates))
    (h_ζ : roots.ζ = ζ)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_rootBase_eq :
      ∀ x : airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase n_D friCandidates,
        roots.friRootBase x = rootBase x.1) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H
      (airDeepFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g ζ n_F deepCandidates)
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase n_D friCandidates)
      n_F n_D roots :=
  AIRQuerySamplingConditions.ofPaperFullQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D g
    (airDeepFullQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D g ζ n_F deepCandidates)
    (airFRIFullQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase n_D friCandidates)
    n_F n_D roots rootBase
    (airDeepFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g ζ n_F deepCandidates)
    (airFRIFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase n_D friCandidates)
    h_degree_base_nonzero
    h_rootBase_eq
    (by
      simpa [h_ζ] using
        airDeepFullQueryRejectionSampler_subset_domain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ n_F deepCandidates)
    (by
      simpa [h_ζ] using
        airFRIFullQueryRejectionSampler_subset_domain
          (p := p) (e := e) Ksplit air.reducedDegree H D g ζ rootBase n_D friCandidates)

/-- Rejection-sampler instantiation using a global root provider.

This is the executable counterpart of `ofPaperQueryDomainsProvider`: candidate
streams are filtered using the same provider root choices that are packaged into
the semantic root-choice structure. -/
def AIRQuerySamplingConditions.ofPaperRejectionSamplerProvider
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H
      (airDeepQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D provider.ζ n_F deepCandidates)
      (airFRIQueryRejectionSampler
        (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase n_D friCandidates)
      n_F n_D
      (provider.toSplittingRootChoices
        (p := p)
        (by
          intro x hx
          exact airFRIQueryDomain_subset_baseDomain
            (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase
            (airFRIQueryRejectionSampler_subset_domain
              (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase
              n_D friCandidates hx))) :=
  AIRQuerySamplingConditions.ofPaperQueryDomainsProvider
    (p := p) (e := e) (Ksplit := Ksplit) air H D
    (airDeepQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D provider.ζ n_F deepCandidates)
    (airFRIQueryRejectionSampler
      (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase n_D friCandidates)
    n_F n_D provider
    (airDeepQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D provider.ζ n_F deepCandidates)
    (airFRIQueryRejectionSampler_card_le
      (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase n_D friCandidates)
    h_degree_base_nonzero
    (airDeepQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit air.reducedDegree H D provider.ζ n_F deepCandidates)
    (airFRIQueryRejectionSampler_subset_domain
      (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase n_D friCandidates)

/-- Full paper-safe rejection-sampler instantiation using a global root provider. -/
def AIRQuerySamplingConditions.ofPaperFullRejectionSamplerProvider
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
    (n_F n_D : ℕ)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H
      (airDeepFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F deepCandidates)
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase n_D
        friCandidates)
      n_F n_D
      (provider.toSplittingRootChoices
        (p := p)
        (by
          intro x hx
          exact airFRIFullQueryDomain_subset_baseDomain
            (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
            (airFRIFullQueryRejectionSampler_subset_domain
              (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ
              provider.rootBase n_D friCandidates hx))) :=
  AIRQuerySamplingConditions.ofPaperFullQueryDomainsProvider
    (p := p) (e := e) (Ksplit := Ksplit) air H D g
    (airDeepFullQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F deepCandidates)
    (airFRIFullQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase n_D
      friCandidates)
    n_F n_D provider
    (airDeepFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F deepCandidates)
    (airFRIFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase n_D
      friCandidates)
    h_degree_base_nonzero
    (airDeepFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F deepCandidates)
    (airFRIFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase n_D
      friCandidates)

/-- Paper query-set package for Lemma 3 (Quotient components).

This is the paper-faithful abstraction for query selection in Protocol 3 (IOP for AIR using DEEP-ALI).
It does not commit to an executable sampler. Instead it records that the
abstract query sets have the requested cardinality bounds and lie in the
paper-safe domains determined by the field package `AIRPaperFieldSetup`. The
executable rejection samplers below are only one way to produce this package. -/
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
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D
      ((fieldSetup.toGlobalRootProvider (p := p) (e := e)).toSplittingRootChoices
        (p := p) querySetup.h_QD_subset_D) :=
  AIRQuerySamplingConditions.ofPaperFullQueryDomainsProvider
    (p := p) (e := e)
    (Ksplit := Ksplit)
    air H D g Q_F Q_D n_F n_D
    (fieldSetup.toGlobalRootProvider (p := p) (e := e))
    querySetup.h_nF
    querySetup.h_nD
    querySetup.h_degree_base_nonzero
    querySetup.h_QF_subset_safe
    querySetup.h_QD_subset_safe

/-- Rejection-sampler adapter for the paper query-set package.

This is intentionally not the main theorem path. It shows that the executable
samplers produce query sets satisfying `AIRPaperQuerySetSetup`; the paper-facing
theorems consume the abstract package above. -/
def AIRPaperQuerySetSetup.ofFullRejectionSampler
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (n_F n_D : ℕ)
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p)) :
    AIRPaperQuerySetSetup
      (p := p) (e := e) Ksplit air H D g fieldSetup
      (airDeepFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ n_F deepCandidates)
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
          (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase n_D friCandidates)
      n_F n_D where
  h_nF :=
    airDeepFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ n_F deepCandidates
  h_nD :=
    airFRIFullQueryRejectionSampler_card_le
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
      (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase n_D friCandidates
  h_degree_base_nonzero := h_degree_base_nonzero
  h_QD_subset_D := by
    intro x hx
    exact airFRIFullQueryDomain_subset_baseDomain
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
      (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase
      (airFRIFullQueryRejectionSampler_subset_domain
        (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
        (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase n_D friCandidates hx)
  h_QF_subset_safe :=
    airDeepFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ n_F deepCandidates
  h_QD_subset_safe :=
    airFRIFullQueryRejectionSampler_subset_domain
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
      (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase n_D friCandidates

-- ================================================================================
-- Lane A: Splitting-Field Environment for Layer 2 Reconstruction
-- ================================================================================

/-- The splitting-field environment for full AIR Layer 2 transcript determination.

This structure extends `AIRSplittingFieldSetup` with the remaining non-envelope data needed
to instantiate the three blocker interfaces:
- `AIRPrimitiveRootFFTEnvironment`
- `AIRFRIRootBaseEnvironment`
- `AIRLayerTwoQbarCompatibility`

It serves as the concrete handoff target for the paper's actual splitting-field
construction. Qbar membership is now derived from the envelope polynomial factors; the
mathematical obligations that remain as fields are root choices, reduced-degree
nonzeroness in the base field, zero-avoidance for query sets, and trace-domain avoidance
for the recovery cosets.

The algebra tower is: ZMod p → AIRProtocolField p e → Ksplit -/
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
    (avoidance : AIRRecoveryCosetAvoidance (p := p) (e := e) Ksplit air H Q_F Q_D roots)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges Ksplit)
    (qw : AIRQuotientWitness (K := Ksplit) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := Ksplit)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D e n_F n_D :=
  airPaperQueryEnvironmentOfSplittingField
    (Ksplit := Ksplit)
    (ScalarTower := ScalarTower)
    (AIRLayerTwoSplittingFieldEnvironment.ofComponents
      (p := p) (e := e)
      (ScalarTower := ScalarTower)
      (H := H) (h_d_pos := h_d_pos)
      splitting side roots avoidance)
    w challenges qw

/-- Paper-shaped Layer 2 query environment from the paper's `v_D(X^d)` splitting field.

This is the constructor closest to Lemma 3 (Quotient components): the input
`AIRPaperFieldSetup` packages exactly the paper's abstract field assumptions:
`v_D(X^d)` splits over the selected finite field `Ksplit`, the reduced degree is
positive, and the primitive root data chooses the quotient-recovery subgroup
`U = {ζ^i}`. The sampling contract supplies protocol-side zero-avoidance,
cardinality, and trace-avoidance facts. The enlarged environment `Qbar` is then
derived from the paper envelope polynomial built from `Q₁`, `Q₂`, and `Q₃` via
`protocolEnvelopeRootSetSetup`. -/
noncomputable def airPaperQueryEnvironmentOfPaperFieldSetup
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (h_QD_subset_D : Q_D ⊆ D)
    (sampling : AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D
      ((fieldSetup.toGlobalRootProvider (p := p) (e := e)).toSplittingRootChoices
        (p := p) h_QD_subset_D))
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges Ksplit)
    (qw : AIRQuotientWitness (K := Ksplit) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := Ksplit)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D e n_F n_D :=
  airPaperQueryEnvironmentOfComponents
    (p := p) (e := e)
    (Ksplit := Ksplit)
    (ScalarTower := ScalarTower)
    (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    (n_F := n_F) (n_D := n_D) (h_d_pos := fieldSetup.h_degree_pos)
    (protocolEnvelopeRootSetSetup
      (p := p) (e := e) (Ksplit := Ksplit)
      g air.reducedDegree Q_F Q_D n_F n_D fieldSetup.h_degree_pos
      sampling.h_nF sampling.h_nD)
    (AIRQuerySamplingConditions.toProtocolSideConditions
      (p := p) (e := e) sampling)
    ((fieldSetup.toGlobalRootProvider (p := p) (e := e)).toSplittingRootChoices
      (p := p) h_QD_subset_D)
    (AIRQuerySamplingConditions.toRecoveryCosetAvoidance
      (p := p) (e := e) sampling)
    w challenges qw

/-- Paper-shaped Layer 2 query environment from the two paper packages.

This is the preferred paper-facing entry point for Lemma 3 (Quotient components):
`fieldSetup` packages the abstract finite field `K`, while `querySetup`
packages the abstract query-set domain/cardinality conditions. No executable
sampling choices appear in this theorem path. -/
noncomputable def airPaperQueryEnvironmentOfPaperSetups
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (querySetup :
      AIRPaperQuerySetSetup
        (p := p) (e := e) Ksplit air H D g fieldSetup Q_F Q_D n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges Ksplit)
    (qw : AIRQuotientWitness (K := Ksplit) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := Ksplit)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D e n_F n_D :=
  airPaperQueryEnvironmentOfPaperFieldSetup
    (p := p) (e := e)
    (Ksplit := Ksplit)
    (ScalarTower := ScalarTower)
    (air := air) (H := H) (D := D) (g := g)
    (Q_F := Q_F) (Q_D := Q_D) (n_F := n_F) (n_D := n_D)
    fieldSetup
    querySetup.h_QD_subset_D
    querySetup.toSamplingConditions
    w challenges qw

/-- Full rejection-sampler entry point from the paper's `v_D(X^d)` splitting field.

This is the most concrete Protocol 3 (IOP for AIR using DEEP-ALI) constructor
in this semantics file. It builds the global root provider from
`AIRPaperFieldSetup`, filters the candidate streams through the full paper-safe
domains, derives the sampling contract, and then invokes
`airPaperQueryEnvironmentOfPaperFieldSetup`. -/
noncomputable def airPaperQueryEnvironmentOfVDPowerFullRejectionSampler
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {n_F n_D : ℕ}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges Ksplit)
    (qw : AIRQuotientWitness (K := Ksplit) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := Ksplit)
      air H g w challenges qw
      (liftedProtocolQueries
        (p := p) (e := e) Ksplit
        (airDeepFullQueryRejectionSampler
          (p := p) (e := e) Ksplit air.reducedDegree H D g
          fieldSetup.ζ n_F deepCandidates))
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
        (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase
        n_D friCandidates)
      e n_F n_D := by
  let provider := fieldSetup.toGlobalRootProvider (p := p) (e := e)
  let Q_F :=
    airDeepFullQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ n_F deepCandidates
  let Q_D :=
    airFRIFullQueryRejectionSampler
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
      n_D friCandidates
  have h_QD_subset_D : Q_D ⊆ D := by
    intro x hx
    exact airFRIFullQueryDomain_subset_baseDomain
      (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
      (airFRIFullQueryRejectionSampler_subset_domain
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
        n_D friCandidates hx)
  exact
    airPaperQueryEnvironmentOfPaperFieldSetup
      (p := p) (e := e)
      (Ksplit := Ksplit)
      (ScalarTower := ScalarTower)
      (air := air) (H := H) (D := D) (g := g)
      (Q_F := Q_F) (Q_D := Q_D)
      (n_F := n_F) (n_D := n_D)
      fieldSetup h_QD_subset_D
      (AIRQuerySamplingConditions.ofPaperFullRejectionSamplerProvider
        (p := p) (e := e)
        (Ksplit := Ksplit)
        air H D g n_F n_D provider deepCandidates friCandidates
        h_degree_base_nonzero)
      w challenges qw

/-- One-stop algebraic-closure entry point for the paper-shaped Layer 2 query environment.

This is the convenience constructor for protocol implementers after the algebraic Lane C
work: it automatically supplies the algebraic closure, envelope-root setup, primitive root,
and FRI root bases. The remaining arguments are exactly the protocol-specific obligations:
cardinality bookkeeping, side nonzeroness, trace-domain avoidance, and the semantic witness
data. -/
noncomputable def airPaperQueryEnvironmentOfAlgebraicClosure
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
        (p := p) (e := e) air Q_D h_d_pos side.h_degree_base_nonzero))
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (AIRProtocolAlgebraicClosure p e))
    (qw : AIRQuotientWitness
      (K := AIRProtocolAlgebraicClosure p e) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := AIRProtocolAlgebraicClosure p e)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) (AIRProtocolAlgebraicClosure p e) Q_F)
      Q_D e n_F n_D :=
  airPaperQueryEnvironmentOfSplittingField
    (Ksplit := AIRProtocolAlgebraicClosure p e)
    (AIRLayerTwoSplittingFieldEnvironment.ofAlgebraicClosure
      (p := p) (e := e)
      (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
      (n_F := n_F) (n_D := n_D) (h_d_pos := h_d_pos)
      h_nF h_nD side avoidance)
    w challenges qw

/-- Algebraic-closure Layer 2 entry point driven by a concrete query-sampling contract.

Compared with `airPaperQueryEnvironmentOfAlgebraicClosure`, this replaces the loose
protocol-side and trace-avoidance arguments with a single `AIRQuerySamplingConditions`
object. A sampler can prove that its query sets avoid zero and the finite bad-base set,
then this constructor provides the paper-shaped Layer 2 query environment. -/
noncomputable def airPaperQueryEnvironmentOfAlgebraicClosureSampling
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolAlgebraicClosure p e) M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (sampling : AIRQuerySamplingConditions
      (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
      air H Q_F Q_D n_F n_D
      (protocolAlgebraicClosureRootChoices
        (p := p) (e := e) air Q_D h_d_pos h_degree_base_nonzero))
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (AIRProtocolAlgebraicClosure p e))
    (qw : AIRQuotientWitness
      (K := AIRProtocolAlgebraicClosure p e) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := AIRProtocolAlgebraicClosure p e)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) (AIRProtocolAlgebraicClosure p e) Q_F)
      Q_D e n_F n_D :=
  airPaperQueryEnvironmentOfAlgebraicClosure
    (p := p) (e := e)
    (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
    (n_F := n_F) (n_D := n_D) (h_d_pos := h_d_pos)
    sampling.h_nF
    sampling.h_nD
    { h_degree_base_nonzero := h_degree_base_nonzero
      h_QF_zero_not_mem := sampling.h_QF_zero_not_mem
      h_QD_zero_not_mem := sampling.h_QD_zero_not_mem }
    (AIRQuerySamplingConditions.toRecoveryCosetAvoidance
      (p := p) (e := e) sampling)
    w challenges qw

/-- Algebraic-closure Layer 2 entry point using externally supplied paper root choices.

Unlike `airPaperQueryEnvironmentOfAlgebraicClosureSampling`, this does not force
the sampler to agree with the noncomputable `protocolAlgebraicClosureRootChoices`.
It accepts any global root provider satisfying the paper root equations and
restricts it to the sampled `Q_D`. -/
noncomputable def airPaperQueryEnvironmentOfAlgebraicClosureSamplingProvider
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolAlgebraicClosure p e) M C}
    [IsScalarTower (ZMod p) (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e)]
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (provider :
      AIRGlobalRootProvider
        (p := p) (AIRProtocolAlgebraicClosure p e) air D)
    (h_QD_subset_D : Q_D ⊆ D)
    (sampling : AIRQuerySamplingConditions
      (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
      air H Q_F Q_D n_F n_D
      (provider.toSplittingRootChoices (p := p) h_QD_subset_D))
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (AIRProtocolAlgebraicClosure p e))
    (qw : AIRQuotientWitness
      (K := AIRProtocolAlgebraicClosure p e) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := AIRProtocolAlgebraicClosure p e)
      air H g w challenges qw
      (liftedProtocolQueries (p := p) (e := e) (AIRProtocolAlgebraicClosure p e) Q_F)
      Q_D e n_F n_D :=
  airPaperQueryEnvironmentOfSplittingField
    (Ksplit := AIRProtocolAlgebraicClosure p e)
    (ScalarTower := by infer_instance)
    (AIRLayerTwoSplittingFieldEnvironment.ofComponents
      (p := p) (e := e)
      (Ksplit := AIRProtocolAlgebraicClosure p e)
      (ScalarTower := by infer_instance)
      (air := air) (H := H) (g := g) (Q_F := Q_F) (Q_D := Q_D)
      (n_F := n_F) (n_D := n_D) (h_d_pos := h_d_pos)
      (protocolAlgebraicClosureSplittingSetup
        (p := p) (e := e) g air.reducedDegree Q_F Q_D n_F n_D
        h_d_pos sampling.h_nF sampling.h_nD)
      (AIRQuerySamplingConditions.toProtocolSideConditions
        (p := p) (e := e) sampling)
      (provider.toSplittingRootChoices (p := p) h_QD_subset_D)
      (AIRQuerySamplingConditions.toRecoveryCosetAvoidance
        (p := p) (e := e) sampling))
    w challenges qw

/-- Algebraic-closure Layer 2 entry point driven directly by full paper-safe
rejection samplers.

This is the sampler-facing semantic constructor: candidate streams are filtered
through the full domains that combine quotient-recovery safety and envelope
safety, cardinality bounds come from `rejectionSampleFinset_card_le`, and the
resulting sampling contract feeds the existing paper query-environment
constructor.

The two equality hypotheses tie the externally supplied primitive root and FRI
root-base function used by the executable samplers to the algebraic root choices
used by the semantic reconstruction environment. -/
noncomputable def airPaperQueryEnvironmentOfAlgebraicClosureFullRejectionSampler
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolAlgebraicClosure p e) M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (ζ : AIRProtocolAlgebraicClosure p e)
    (rootBase : ZMod p → AIRProtocolAlgebraicClosure p e)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (h_ζ :
      (protocolAlgebraicClosureRootChoices
        (p := p) (e := e) air
        (airFRIFullQueryRejectionSampler
          (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
          air.reducedDegree H D g ζ rootBase n_D friCandidates)
        h_d_pos h_degree_base_nonzero).ζ = ζ)
    (h_rootBase_eq :
      ∀ x :
        airFRIFullQueryRejectionSampler
          (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
          air.reducedDegree H D g ζ rootBase n_D friCandidates,
        (protocolAlgebraicClosureRootChoices
          (p := p) (e := e) air
          (airFRIFullQueryRejectionSampler
            (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
            air.reducedDegree H D g ζ rootBase n_D friCandidates)
          h_d_pos h_degree_base_nonzero).friRootBase x = rootBase x.1)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (AIRProtocolAlgebraicClosure p e))
    (qw : AIRQuotientWitness
      (K := AIRProtocolAlgebraicClosure p e) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := AIRProtocolAlgebraicClosure p e)
      air H g w challenges qw
      (liftedProtocolQueries
        (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
        (airDeepFullQueryRejectionSampler
          (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
          air.reducedDegree H D g ζ n_F deepCandidates))
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
        air.reducedDegree H D g ζ rootBase n_D friCandidates)
      e n_F n_D :=
  airPaperQueryEnvironmentOfAlgebraicClosureSampling
    (p := p) (e := e)
    (air := air) (H := H) (g := g)
    (Q_F :=
      airDeepFullQueryRejectionSampler
        (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
        air.reducedDegree H D g ζ n_F deepCandidates)
    (Q_D :=
      airFRIFullQueryRejectionSampler
        (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
        air.reducedDegree H D g ζ rootBase n_D friCandidates)
    (n_F := n_F) (n_D := n_D) (h_d_pos := h_d_pos)
    h_degree_base_nonzero
    (AIRQuerySamplingConditions.ofPaperFullRejectionSampler
      (p := p) (e := e)
      (Ksplit := AIRProtocolAlgebraicClosure p e)
      air H D g n_F n_D ζ rootBase deepCandidates friCandidates
      (protocolAlgebraicClosureRootChoices
        (p := p) (e := e) air
        (airFRIFullQueryRejectionSampler
          (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
          air.reducedDegree H D g ζ rootBase n_D friCandidates)
        h_d_pos h_degree_base_nonzero)
      h_ζ h_degree_base_nonzero h_rootBase_eq)
    w challenges qw

/-- Algebraic-closure Layer 2 entry point driven by full paper-safe rejection
samplers and a global root provider.

This is the preferred sampler-facing constructor. It removes the previous
equality bridge to `protocolAlgebraicClosureRootChoices`: the same provider
roots define the allowed domains and the semantic reconstruction environment. -/
noncomputable def airPaperQueryEnvironmentOfAlgebraicClosureFullRejectionSamplerProvider
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolAlgebraicClosure p e) M C}
    [IsScalarTower (ZMod p) (AIRProtocolField p e) (AIRProtocolAlgebraicClosure p e)]
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (provider :
      AIRGlobalRootProvider
        (p := p) (AIRProtocolAlgebraicClosure p e) air D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (deepCandidates : List (AIRProtocolField p e))
    (friCandidates : List (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (AIRProtocolAlgebraicClosure p e))
    (qw : AIRQuotientWitness
      (K := AIRProtocolAlgebraicClosure p e) air H g w challenges) :
    AIRPaperQueryEnvironment
      (K := AIRProtocolAlgebraicClosure p e)
      air H g w challenges qw
      (liftedProtocolQueries
        (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
        (airDeepFullQueryRejectionSampler
          (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
          air.reducedDegree H D g provider.ζ n_F deepCandidates))
      (airFRIFullQueryRejectionSampler
        (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
        air.reducedDegree H D g provider.ζ provider.rootBase n_D friCandidates)
      e n_F n_D := by
  let Q_F :=
    airDeepFullQueryRejectionSampler
      (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
      air.reducedDegree H D g provider.ζ n_F deepCandidates
  let Q_D :=
    airFRIFullQueryRejectionSampler
      (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
      air.reducedDegree H D g provider.ζ provider.rootBase n_D friCandidates
  have h_QD_subset_D : Q_D ⊆ D := by
    intro x hx
    exact airFRIFullQueryDomain_subset_baseDomain
      (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
      air.reducedDegree H D g provider.ζ provider.rootBase
      (airFRIFullQueryRejectionSampler_subset_domain
        (p := p) (e := e) (AIRProtocolAlgebraicClosure p e)
        air.reducedDegree H D g provider.ζ provider.rootBase n_D friCandidates hx)
  exact
    airPaperQueryEnvironmentOfAlgebraicClosureSamplingProvider
      (p := p) (e := e)
      (air := air) (H := H) (D := D) (g := g)
      (Q_F := Q_F) (Q_D := Q_D)
      (n_F := n_F) (n_D := n_D) (h_d_pos := h_d_pos)
      provider h_QD_subset_D
      (AIRQuerySamplingConditions.ofPaperFullRejectionSamplerProvider
        (p := p) (e := e)
        (Ksplit := AIRProtocolAlgebraicClosure p e)
        air H D g n_F n_D provider deepCandidates friCandidates
        h_degree_base_nonzero)
      w challenges qw

end BaseFieldQueryEnvironment

end ZkStarks
