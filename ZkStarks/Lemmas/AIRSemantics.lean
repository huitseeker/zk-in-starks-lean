import ZkStarks.Polynomials

noncomputable section
open scoped BigOperators
open Polynomial

namespace ZkStarks

/-! # Protocol 3 AIR Semantics

This module encodes the semantic content of Protocol 3 from the paper:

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
  /-- Selector polynomials `s_i(X)` from Protocol 3. -/
  selector : Fin C → Polynomial (ZMod p)
  /-- Semantic evaluator for each constraint polynomial `P_i`. -/
  constraint : Fin C → AIRConstraintEvaluator K M
  /-- Reduced degree parameter `d` from Protocol 3. -/
  reducedDegree : ℕ

/-- Protocol 3 verifier challenge data used before the FRI layer. -/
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

/-- The trace domain embedded into the ambient field. -/
def embeddedTraceDomain (H : Finset (ZMod p)) : Finset K :=
  H.image (embedBasePoint (K := K))

/-- A quotient witness for Protocol 3.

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
  /-- Equation `e:quotient:decomposition` from Protocol 3. -/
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

/-- Transcript values returned for each DEEP query `z ∈ Q_F`. -/
structure AIRDeepQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  shifted_witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

/-- Transcript values returned for each in-domain / FRI query `x ∈ Q_D`. -/
structure AIRFRIQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

/-- The full Layer 2 transcript queried before the FRI proof layer. -/
structure AIRLayerTwoQueryTranscript
    (K : Type*) [Field K] (M d : ℕ)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p)) where
  deep_values : Q_F → AIRDeepQueryValues K M d
  fri_values : Q_D → AIRFRIQueryValues K M d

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

end AmbientField

end ZkStarks
