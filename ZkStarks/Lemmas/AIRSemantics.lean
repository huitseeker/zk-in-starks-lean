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
