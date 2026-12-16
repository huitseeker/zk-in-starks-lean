module
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public section
@[expose] section

noncomputable section
open scoped BigOperators
open Polynomial

namespace ZkStarks

noncomputable local instance splittingFieldDecidableEq
    {F : Type*} [Field F] (P : Polynomial F) : DecidableEq P.SplittingField :=
  Classical.decEq _

noncomputable local instance algebraicClosureDecidableEq
    {F : Type*} [Field F] : DecidableEq (AlgebraicClosure F) :=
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
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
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
    {M : ℕ} (w : Fin M → Polynomial (ZMod p))
    (x : K) : WitnessValueVector K M :=
  fun i => (w i).eval₂ (algebraMap (ZMod p) K) x

/-- Evaluate the shifted witness family at `g * x`. -/
def shiftedWitnessEvalAt
    {M : ℕ} (g : ZMod p) (w : Fin M → Polynomial (ZMod p))
    (x : K) : WitnessValueVector K M :=
  witnessEvalAt (K := K) w ((embedBasePoint (K := K) g) * x)

/-- Evaluate the selector polynomial `s_i(X)` at an ambient-field point. -/
def selectorEval
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (i : Fin C)
    (x : K) : K :=
  (air.selector i).eval₂ (algebraMap (ZMod p) K) x

/-- The paper's overall AIR constraint expression at a point `x`.

This is the left-hand side of Equation `e:air:overall:constraint`:
`Σ λ^(i-1) P_i(s_i(X), ŵ(X), ŵ(gX))`.

Since Lean indexes `Fin C` from `0`, we use `λ^(i.1)` to model the paper's exponent. -/
def overallConstraintAt
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (g : ZMod p) (challenges : AIRChallenges K)
    (w : Fin M → Polynomial (ZMod p))
    (x : K) : K :=
  ∑ i : Fin C,
    challenges.lambda ^ i.1 *
      (air.constraint i).eval
        x
        (selectorEval (K := K) air i x) (witnessEvalAt (K := K) w x)
        (shiftedWitnessEvalAt (K := K) g w x)

/-- The overall AIR constraint expression evaluated from already-known witness values.

This separates the deterministic constraint evaluator from polynomial evaluation. It is the
form used when reconstructing transcript fields from an oracle of witness values on `Qbar`. -/
def overallConstraintFromWitnessValues
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (challenges : AIRChallenges K) (x : K)
    (witnessValues shiftedWitnessValues : WitnessValueVector K M) : K :=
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
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (g : ZMod p) (challenges : AIRChallenges K)
    (w : Fin M → Polynomial (ZMod p))
    (x : K) : overallConstraintAt (K := K) air g challenges w x =
      overallConstraintFromWitnessValues (K := K) air challenges x
        (witnessEvalAt (K := K) w x)
        (shiftedWitnessEvalAt (K := K) g w x) := rfl

/-- The trace domain embedded into the ambient field. -/
def embeddedTraceDomain (H : Finset (ZMod p)) : Finset K :=
  H.image (embedBasePoint (K := K))

/-- The paper proof's envelope polynomial

`p(X) = ∏_{w ∈ Q₁} (X^d - w^d) · ∏_{x ∈ Q₂} (X^d - x) · ∏_{x ∈ Q₃} (X - x)`.

This is the polynomial whose roots define the enlarged environment `\bar Q` in
the proof of Lemma 3 (Quotient components). The paper-specific sets `Q₁`, `Q₂`,
and `Q₃` are represented below by `airQ1`, `airQ2`, and `airQ3`. -/
def airEnvelopePolynomial
    (d_air : ℕ) (Q1 : Finset K)
    (Q2 Q3 : Finset (ZMod p)) : Polynomial K :=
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
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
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
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p)) (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (z : K) : qw.quotient.eval z =
      ∑ j : Fin air.reducedDegree,
        z ^ j.1 * (qw.components j).eval (z ^ air.reducedDegree) := by
  simp [qw.h_decomposition, Polynomial.eval_finsetSum, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Transcript values returned for each DEEP query `z ∈ Q_F`. -/
structure AIRDeepQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  shifted_witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

omit [DecidableEq K] in
@[ext] theorem AIRDeepQueryValues.ext
    {M d : ℕ} {a b : AIRDeepQueryValues K M d} (h_witness : a.witness_values = b.witness_values)
    (h_shifted : a.shifted_witness_values = b.shifted_witness_values)
    (h_quotient : a.quotient_values = b.quotient_values) : a = b := by
  cases a
  cases b
  simpa using ⟨h_witness, h_shifted, h_quotient⟩

/-- Transcript values returned for each in-domain / FRI query `x ∈ Q_D`. -/
structure AIRFRIQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

omit [DecidableEq K] in
@[ext] theorem AIRFRIQueryValues.ext
    {M d : ℕ} {a b : AIRFRIQueryValues K M d} (h_witness : a.witness_values = b.witness_values)
    (h_quotient : a.quotient_values = b.quotient_values) : a = b := by
  cases a
  cases b
  simpa using ⟨h_witness, h_quotient⟩

/-- The full Layer 2 transcript queried before the FRI proof layer. -/
structure AIRLayerTwoQueryTranscript
    (K : Type*) [Field K] (M d : ℕ) (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  deep_values : Q_F → AIRDeepQueryValues K M d
  fri_values : Q_D → AIRFRIQueryValues K M d

omit [Fact (Nat.Prime p)] [DecidableEq K] [Algebra (ZMod p) K] in
@[ext] theorem AIRLayerTwoQueryTranscript.ext
    {M d : ℕ} {Q_F : Finset K}
    {Q_D : Finset (ZMod p)} {a b : AIRLayerTwoQueryTranscript K M d Q_F Q_D}
    (h_deep : a.deep_values = b.deep_values)
    (h_fri : a.fri_values = b.fri_values) : a = b := by
  cases a
  cases b
  simpa using ⟨h_deep, h_fri⟩

/-- The deterministic Layer 2 transcript map from witnesses and quotient data. -/
def layerTwoQueryTranscriptMap
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p)) (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges) (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) : AIRLayerTwoQueryTranscript K M air.reducedDegree Q_F Q_D :=
  { deep_values := fun z =>
      { witness_values := witnessEvalAt (K := K) w z.1
        shifted_witness_values := shiftedWitnessEvalAt (K := K) g w z.1
        quotient_values := fun j => (qw.components j).eval (z.1 ^ air.reducedDegree) }
    fri_values := fun x =>
      { witness_values := witnessEvalAt (K := K) w (embedBasePoint (K := K) x.1)
        quotient_values := fun j => (qw.components j).eval (embedBasePoint (K := K) x.1) } }

noncomputable instance airLayerTwoQueryTranscriptMeasurableSpace
    {M d : ℕ} {Q_F : Finset K} {Q_D : Finset (ZMod p)} :
    MeasurableSpace (AIRLayerTwoQueryTranscript K M d Q_F Q_D) :=
  ⊤

instance airLayerTwoQueryTranscriptCountable
    {p M d : ℕ} {F : Type*} [Field F] [Countable F]
    {QF : Finset F} {QD : Finset (ZMod p)} :
    Countable (AIRLayerTwoQueryTranscript F M d QF QD) := by
  let f := fun v : AIRLayerTwoQueryTranscript F M d QF QD =>
    ((fun z => ((v.deep_values z).witness_values,
      (v.deep_values z).shifted_witness_values, (v.deep_values z).quotient_values)),
      fun x => ((v.fri_values x).witness_values, (v.fri_values x).quotient_values))
  apply Function.Injective.countable (f := f)
  intro a b h
  obtain ⟨hdeep, hfri⟩ := Prod.mk.inj h
  apply AIRLayerTwoQueryTranscript.ext
  · funext z
    obtain ⟨hw, hrest⟩ := Prod.mk.inj (congrFun hdeep z)
    obtain ⟨hs, hq⟩ := Prod.mk.inj hrest
    exact AIRDeepQueryValues.ext hw hs hq
  · funext x
    obtain ⟨hw, hq⟩ := Prod.mk.inj (congrFun hfri x)
    exact AIRFRIQueryValues.ext hw hq

end AmbientField

end ZkStarks
