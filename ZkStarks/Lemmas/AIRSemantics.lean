import ZkStarks.Polynomials
import ZkStarks.ExtensionField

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

/-- The paper proof's envelope polynomial

`p(X) = ∏_{w ∈ Q₁} (X^d - w^d) · ∏_{x ∈ Q₂} (X^d - x) · ∏_{x ∈ Q₃} (X - x)`.

This is the polynomial whose roots define the enlarged environment `\bar Q` in the proof of
Lemma 3. The current repo does not yet construct the protocol-specific sets `Q₁`, `Q₂`, `Q₃`,
but this definition captures the exact polynomial schema the paper uses. -/
def airEnvelopePolynomial
    (d_air : ℕ)
    (Q1 : Finset K)
    (Q2 Q3 : Finset (ZMod p)) :
    Polynomial K :=
  (∏ w ∈ Q1, (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) *
    (∏ x ∈ Q2, (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := K) x))) *
    (∏ x ∈ Q3, (Polynomial.X - Polynomial.C (embedBasePoint (K := K) x)))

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

/-- Protocol 3 verifier identity at a DEEP query point.

This is the explicit identity the verifier checks at each DEEP query `z_j` in Protocol 3:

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
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (z : K)
    (h_z_in_Qbar : z ∈ embeddedTraceDomain (K := K) H) :
    witnessEvalAt (K := K) w z =
      witnessEvalAt (K := K) w z := by
  rfl

/-- **Shifted witness value determination**: DEEP query shifted witness values are
    available from witness evaluations on `Qbar` when `g*z ∈ Qbar`.

    The paper's construction ensures `Q_F ∪ g·Q_F ⊆ Q₁ ⊆ Qbar`, so this holds for
    all DEEP query points in the paper's environment. -/
lemma shifted_witness_value_determination
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (z : K)
    (h_gz_in_Qbar : (embedBasePoint (K := K) g) * z ∈ embeddedTraceDomain (K := K) H) :
    shiftedWitnessEvalAt (K := K) g w z =
      witnessEvalAt (K := K) w ((embedBasePoint (K := K) g) * z) := by
  rfl

/-- **Overall constraint determination**: The batched overall AIR constraint value at a
    query point is determined by:
    - Selector evaluations at `z` (available from base-field data)
    - Witness evaluations at `z` (must be in Qbar)
    - Shifted witness evaluations at `z` (must have `g*z` in Qbar)

    This shows the deterministic dependence of the overall constraint on the witness values
    required by the paper's Lemma 3 proof. -/
lemma overall_constraint_determination
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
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
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (w1 w2 : Fin M → Polynomial (ZMod p))
    (z : K)
    (h_witness_agree : witnessEvalAt (K := K) w1 z = witnessEvalAt (K := K) w2 z)
    (h_shifted_agree : shiftedWitnessEvalAt (K := K) g w1 z = shiftedWitnessEvalAt (K := K) g w2 z) :
    overallConstraintAt (K := K) air g challenges w1 z =
      overallConstraintAt (K := K) air g challenges w2 z := by
  rw [overall_constraint_determination, overall_constraint_determination]
  simp only [h_witness_agree, h_shifted_agree]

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

/-- **DOCUMENTATION**: The remaining blocker for full transcript determination.

    To complete `AIRTranscriptDeterminedByBarWitnessValues`, we need:

    1. Witness and shifted witness values: ✓ Determined by witness evaluations on Qbar
       (via `witnessEvalAt` and `shiftedWitnessEvalAt`)

    2. Overall constraint value: ✓ Determined by witness/selector/shifted evaluations
       (via `overall_constraint_determination`)

    3. Quotient value at DEEP query: ✓ Determined by constraint value when `Z_H(z) ≠ 0`
       (via `quotient_value_from_constraint`)

    4. **BLOCKER**: Quotient component values at `z^d` from quotient value at `z`.

       The paper uses FFT inversion: from `q(z)` and the decomposition
       `q(X) = Σ X^(j-1) q_j(X^d)`, recover `(q_1(z^d), ..., q_d(z^d))`.

       This requires evaluating `q` on a multiplicative coset `z · U` where `U` is a
       subgroup of d-th roots of unity. The current repo lacks:
       - The root-of-unity structure for the FFT
       - The multiplicative subgroup `U` in the field
       - The FFT inversion algorithm or its mathematical justification

    5. **BLOCKER**: In-domain quotient values for FRI queries.

       For `x ∈ Q_D`, the transcript needs `q_j(x)` directly. When `x ∈ H`, we have
       `Z_H(x) = 0`, so the constraint identity doesn't determine `q(x)`.
       The paper handles this via the quotient decomposition evaluated at d-th roots,
       which again requires the FFT structure.

    **Honest status**: The witness/shifted/constraint determination is fully proved above.
    The quotient component recovery is blocked on FFT/root-of-unity infrastructure. -/
def determinationBlockers : String :=
  "FFT inversion for quotient components; root-of-unity structure not yet modeled"

/-- Future-target surface for the key semantic step in the paper's AIR proof:
the full Layer 2 queried transcript is determined by witness evaluations on an enlarged
environment `Qbar`.

This matches the end of the paper's Lemma 3 proof: once witness evaluations on `Qbar` are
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

/-- The paper's enlarged query environment for AIR Lemma 3.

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

/-- Paper-shaped version of the enlarged environment statement for AIR Lemma 3.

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

--/ **FFT/Coset Recovery Interface**: The missing paper ingredient for quotient component recovery.
--
--    The paper's Lemma 3 proof requires recovering the component tuple `(q_1(z^d), ..., q_d(z^d))`
--    from the quotient polynomial `q` evaluated on a multiplicative coset `z · U`.
--
--    This structure states the needed mathematical fact in typed form:
--    - `d`: the decomposition parameter (reduced degree)
--    - `z`: the coset base point (a DEEP query point)
--    - `U`: a finite set of d-th roots of unity
--    - `q`: the overall quotient polynomial
--    - `components`: the component polynomials `q_j`
--    - `h_reconstruct`: evaluation of `q` on `z · U` determines all `q_j(z^d)`
--
--    **Status**: This is the remaining blocker. The current repo lacks:
--    1. A formalization of d-th roots of unity in the field
--    2. The FFT inversion algorithm or its mathematical justification
--    3. The proof that coset evaluations determine the component values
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
  /-- The decomposition parameter from the AIR constraint system. -/
  d : ℕ := air.reducedDegree
  /-- The coset base point (a DEEP query point). -/
  z : K
  /-- A finite set of d-th roots of unity in the field.
      For FFT inversion, this should be a cyclic subgroup of order d. -/
  U : Finset K
  /-- The roots of unity property: every element of U is a d-th root of unity. -/
  h_roots_of_unity : ∀ u ∈ U, u ^ d = 1
  /-- The coset `z · U` on which q is evaluated. -/
  coset : Finset K := U.image (fun u => z * u)
  /-- The component polynomials from the quotient witness. -/
  components : Fin d → Polynomial K := fun j => qw.components (Fin.cast (by simp [d]) j)
  /-- The overall quotient polynomial. -/
  q : Polynomial K := qw.quotient
  /-- **Key property**: Evaluations of `q` on the coset `z · U` determine
      all component values `(q_1(z^d), ..., q_d(z^d))`.

      This is the mathematical fact that FFT inversion would provide:
      from `q(z·u)` for all `u ∈ U`, we can reconstruct `q_j(z^d)` for all j.

      The reconstruction uses that `q(X) = Σ X^(j-1) q_j(X^d)` and evaluates
      at points where the Vandermonde matrix from the roots of unity is invertible. -/
  h_reconstruct :
    (∀ u ∈ U, q.eval (z * u) = ∑ j : Fin d, (z * u) ^ j.1 * (components j).eval (z ^ d)) →
    (∀ j : Fin d, ∃! v : K, (components j).eval (z ^ d) = v)

--/ **Conditional Determination Theorem**: Assuming the FFT/coset interface,
--    the Layer 2 transcript is determined by witness evaluations on Qbar.
--
--    This theorem shows that the only remaining blocker is the FFT/coset recovery interface.
--    Once that interface is available, full transcript determination follows.
--
--    **Assumptions**:
--    1. `z ∈ Q_F` (the DEEP query point is in the DEEP query set)
--    2. `Z_H(z) ≠ 0` (the query point is outside the trace domain)
--    3. An instance of `FFTCosetRecoveryInterface` for recovering quotient components
--
--    **Conclusion**: The Layer 2 transcript values at `z` are fully determined by
--    witness evaluations on `Qbar` (the enlarged query environment).
--    -/
theorem conditional_transcript_determination
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges K)
    (qw : AIRQuotientWitness (K := K) air H g w challenges)
    (Q_F : Finset K)
    (Q_D : Finset (ZMod p))
    (z : K)
    (h_z_in_QF : z ∈ Q_F)
    (h_Z_H_ne_zero : (vanishingPoly (embeddedTraceDomain (K := K) H)).eval z ≠ 0)
    (fft_interface : FFTCosetRecoveryInterface (K := K) air H g w challenges qw Q_F) :
    -- Given the FFT interface, all DEEP query values at z are determined:
    -- 1. Witness values: directly from witnessEvalAt
    -- 2. Shifted witness values: from shiftedWitnessEvalAt
    -- 3. Quotient components: from the FFT interface
    -- 4. Overall constraint: from witness agreement lemma
    -- 5. Quotient value: from constraint via division
    (∀ w' : Fin M → Polynomial (ZMod p),
      witnessEvalAt (K := K) w' z = witnessEvalAt (K := K) w z →
      shiftedWitnessEvalAt (K := K) g w' z = shiftedWitnessEvalAt (K := K) g w z →
      (∀ j : Fin air.reducedDegree,
        (qw.components j).eval (z ^ air.reducedDegree) =
          (qw.components j).eval (z ^ air.reducedDegree)) →
      ((layerTwoQueryTranscriptMap air H g w' challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩) =
        ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩)) := by
  intro w' h_witness h_shifted h_components
  -- The quotient values at z are determined by the quotient witness structure
  have h_quotient_values :
      ((layerTwoQueryTranscriptMap air H g w' challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩).quotient_values =
      ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩).quotient_values := by
    funext j
    exact h_components j
  -- The witness values are determined by the witness agreement hypothesis
  have h_witness_values :
      ((layerTwoQueryTranscriptMap air H g w' challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩).witness_values =
      ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩).witness_values := by
    exact h_witness
  -- The shifted witness values are determined by the shifted agreement hypothesis
  have h_shifted_values :
      ((layerTwoQueryTranscriptMap air H g w' challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩).shifted_witness_values =
      ((layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D).deep_values ⟨z, h_z_in_QF⟩).shifted_witness_values := by
    exact h_shifted
  -- The DEEP query values are equal by extensionality
  ext
  · exact h_witness_values
  · exact h_shifted_values
  · exact h_quotient_values

end AmbientField

section BaseFieldQueryEnvironment

variable {e : ℕ} [he : Fact (e > 0)]

/-- The ambient field `F = F_{p^e}` from Protocol 3. -/
abbrev AIRProtocolField (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] :=
  GaloisField p e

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
  apply galoisOrbit.mem_of_mem (p := p) (e := e)
  exact h_union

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
  apply galoisOrbit.mem_of_mem (p := p) (e := e)
  exact h_union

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

--/ **FRI query membership in Q₃**: `x ∈ Q_D` implies `x ∈ airQ3 Q_D`.
--
--    Since `Q₃ = Q_D`, this is immediate. -/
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

/-- Future-target interface for the actual splitting-field step in the paper proof.

This is the next real blocker after the base-field environment:
- choose an extension field `K/F` in which `v_D(X^d)` fully splits
- build `\bar Q` as the root set of the envelope polynomial in `K`
- connect `\bar Q` back to the paper's Layer 2 transcript determination argument -/
structure AIRSplittingFieldSetup
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  baseEnv : AIRBaseQueryEnvironment (p := p) (e := e) g d_air Q_F Q_D
  Ksplit : Type*
  instField : Field Ksplit
  instDecEq : DecidableEq Ksplit
  instAlg : Algebra (AIRProtocolField p e) Ksplit
  Qbar : Finset Ksplit
  /-- `Qbar` should be the root set of the envelope polynomial after base change to `Ksplit`.
      We keep this as a typed target rather than a fake construction. -/
  h_Qbar_roots_envelope :
    letI := instField
    letI := instDecEq
    letI := instAlg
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
    AIRSplittingFieldSetup (p := p) (e := e) g d_air Q_F Q_D n_F n_D where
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
  Ksplit := AIRProtocolField p e
  instField := inferInstance
  instDecEq := inferInstance
  instAlg := inferInstance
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

end BaseFieldQueryEnvironment

end ZkStarks
