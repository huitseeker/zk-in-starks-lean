import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Implication
import ZkStarks.Prob.ProductMeasure
import ZkStarks.Prob.Uniform

/-! # Lemma 1 (Extension field evaluation)

**PAPER REFERENCE:** Lemma 1 (Extension field evaluation) from
"A note on adding zero-knowledge to STARK"

## Paper Statement

Fix query sets Q_F ⊆ F \ H and Q_D ⊆ D with |Q_F| ≤ n_F and |Q_D| ≤ n_D.
Assume the bound e·n_F + n_D ≤ h holds.

For witness polynomials w_1, ..., w_M ∈ F_p[X]^{<|H|} and randomizers
r_i ~ Uniform(F_p[X]^{< h}), the randomized witnesses are:

    ŵ_i(X) = w_i(X) + v_H(X) · r_i(X)

where v_H is the vanishing polynomial of the trace domain H.

**CLAIM:** The joint distribution of evaluations
    v⃗_i = ŵ_i(z) for z ∈ Q̄ (the Galois closure), i = 1,..., M
is:
1. **UNIFORM** over the evaluation-map range described in the paper
2. **INDEPENDENT** of the witness polynomials w_1, ..., w_M

## Mathematical Explanation

The evaluation at the Galois closure gives a linear map:

    E_Q̄ : F_p[X]^{< h} → F^{|Q̄|}
    r ↦ (r(z))_{z ∈ Q̄}

Because the randomizers have base-field coefficients, this map is not generally
surjective onto the ambient full function space `Q̄ → F`: values on Galois
conjugates must satisfy Frobenius compatibility. The paper proves uniformity
over the evaluation-map range.

`Prob.Uniform` now also defines the corrected range codomain
`EvaluationRange Q h`, proves normalized range-valued evaluation laws are
uniform by constant fibers, and proves the degree-reduction condition from the
paper-shaped bound `e * |Q_F| ≤ h`.

For the randomized witness ŵ = w + v_H · r:
- At q ∉ H: v_H(q) ≠ 0, so ŵ(q) = w(q) + v_H(q)·r(q) is uniform regardless of w(q)
- At q ∈ H: v_H(q) = 0, so ŵ(q) = w(q) (deterministic)

Since the paper assumes Q ∩ H = ∅, all evaluations are uniform and witness-independent.

## Formalization Strategy

1. Define the query set structure `QuerySet'` with bounds
2. Prove the cardinality bound |Q̄| ≤ e·n_F + n_D ≤ h
3. Prove the sharper degree budget `e * |Q_F| ≤ h`
4. Apply corrected range-valued uniformity and bridge-free independence from `Prob.Uniform`

-/

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

/-! ## Galois Closure and Evaluation Map

The Galois closure Q̄ is the union of all Galois orbits of points in Q.
For finite fields, each element of Q has at most e conjugates, so |Q̄| ≤ e·|Q|.
-/

/-- The Galois closure of a set Q ⊆ F, denoted Q̄ in the paper.
    This is the union of all Galois orbits of elements in Q. -/
def galoisClosure (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  galoisOrbit Q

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

    This cardinality bound is one input to legacy ambient helper lemmas.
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
      randomizedWitnessEvaluationMeasure H w1 qs.Q_F hdeg =
      randomizedWitnessEvaluationMeasure H w2 qs.Q_F hdeg := by
    intro w1 w2
    exact witness_independence_of_card_mul_le H w1 w2 qs.Q_F hdeg
      h_degree_budget qs.h_Q_F_disjoint
  -- Step 4: Construct the results
  constructor
  · -- EvaluationsUniform
    exact h_uniform
  · -- EvaluationsIndependent
    exact { h_card_le := h_card,
            h_disjoint := fun q hq => qs.h_Q_F_disjoint q hq,
            h_independent := h_independent }

/-- Corollary: Single witness case (M = 1) of Lemma 1 (Extension field evaluation). -/
theorem lemma1_single_witness
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (w : Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsUniform H w qs.Q_F hdeg ∧
    EvaluationsIndependent H qs.Q_F hdeg := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2
  -- Convert single witness to Fin 1 indexed family
  let w_fin : Fin 1 → Polynomial (ZMod p) := fun _ => w
  have h := lemma1_extension_field_evaluation p e H hdeg 1 w_fin n_F n_D qs h_bound h_H_nonempty h_h_pos
  -- Extract the result for the single witness (index 0)
  specialize h 0
  exact ⟨h.1, h.2⟩

end Lemma1Proof

/-! ## Joint Distribution (Multi-Witness)

For M witnesses, the joint distribution over all evaluations is the product
of the individual distributions. The bridge-free statements below use the
corrected range model; older ambient-space helper theorems remain for
compatibility where explicitly stated.

This is used in later lemmas about the complete protocol.
-/

section JointDistribution

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds
variable {M : ℕ}              -- Number of witness columns

/-- The joint evaluation space for M witnesses: (F^{|Q̄|})^M ≅ F^{M·|Q̄|} -/
def JointEvaluationSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (M : ℕ) : Type :=
  Fin M → EvaluationSpace Q

instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {M : ℕ}
    [MeasurableSpace (EvaluationSpace Q)] :
    MeasurableSpace (JointEvaluationSpace p e Q M) :=
  by
    delta JointEvaluationSpace
    infer_instance

instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    {Q : Finset (GaloisField p e)} {M : ℕ}
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    DiscreteMeasurableSpace (JointEvaluationSpace p e Q M) :=
  by
    delta JointEvaluationSpace
    infer_instance

/-- The joint randomized witness evaluation measure for M witnesses.
    This is the distribution of (ŵ_i(z))_{z∈Q̄, i∈[M]} when each r_i is uniform. -/
def jointRandomizedWitnessEvaluationFun
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) :
    (Fin M → PolynomialsDegreeLt p h) → JointEvaluationSpace p e Q M :=
  fun r i => randomizedWitnessEvaluationFun H (w i) Q (r i).val

/-- The joint randomized witness evaluation measure for M witnesses.
    This is the actual pushforward distribution of the joint sampler
    `r ↦ (ŵ_i(z))_{z∈Q̄, i∈[M]}` when the randomizers are sampled
    independently and uniformly. -/
def jointRandomizedWitnessEvaluationMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (JointEvaluationSpace p e Q M) :=
  Measure.map (jointRandomizedWitnessEvaluationFun (h := h) H w Q)
    (Measure.pi (fun _ : Fin M => uniformPolynomialMeasure p h))

/-- The normalized joint randomized witness evaluation measure on the finite
    joint evaluation space. -/
def jointRandomizedWitnessEvaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    Measure (JointEvaluationSpace p e Q M) :=
  let card := Fintype.card (Fin M → PolynomialsDegreeLt p h)
  ((card : ENNReal)⁻¹) • jointRandomizedWitnessEvaluationMeasure H w Q h

lemma jointRandomizedWitnessEvaluationMeasure_eq_pi
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    jointRandomizedWitnessEvaluationMeasure H w Q h =
      Measure.pi (fun i : Fin M => randomizedWitnessEvaluationMeasure H (w i) Q h) := by
  have h_meas :
      ∀ i : Fin M,
        AEMeasurable
          (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)
          (uniformPolynomialMeasure p h) := by
    intro i
    exact AEMeasurable.of_discrete
  have h_sigma :
      ∀ i : Fin M,
        SigmaFinite
          ((uniformPolynomialMeasure p h).map
            (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)) := by
    intro i
    haveI : IsFiniteMeasure (uniformPolynomialMeasure p h) := by
      dsimp [uniformPolynomialMeasure]
      infer_instance
    haveI : IsFiniteMeasure
        ((uniformPolynomialMeasure p h).map
          (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)) := by
      exact Measure.isFiniteMeasure_map (uniformPolynomialMeasure p h) _
    infer_instance
  letI : ∀ i : Fin M,
      SigmaFinite
        ((uniformPolynomialMeasure p h).map
          (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)) := h_sigma
  simpa [jointRandomizedWitnessEvaluationMeasure, jointRandomizedWitnessEvaluationFun,
    randomizedWitnessEvaluationMeasure] using
    (Measure.pi_map_pi
      (μ := fun _ : Fin M => uniformPolynomialMeasure p h)
      (f := fun i (r : PolynomialsDegreeLt p h) => randomizedWitnessEvaluationFun H (w i) Q r.val)
      h_meas)

lemma jointRandomizedWitnessEvaluationMeasure_congr
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (hμ : ∀ i : Fin M,
      randomizedWitnessEvaluationMeasure H (w i) Q h =
        randomizedWitnessEvaluationMeasure H (w' i) Q h) :
    jointRandomizedWitnessEvaluationMeasure H w Q h =
      jointRandomizedWitnessEvaluationMeasure H w' Q h := by
  rw [jointRandomizedWitnessEvaluationMeasure_eq_pi, jointRandomizedWitnessEvaluationMeasure_eq_pi]
  simp [funext hμ]

lemma jointRandomizedWitnessEvaluationMeasure_map_eval
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (i : Fin M) :
    Measure.map (Function.eval i) (jointRandomizedWitnessEvaluationMeasure H w Q h) =
      ((∏ j ∈ Finset.univ.erase i,
          randomizedWitnessEvaluationMeasure H (w j) Q h Set.univ) : ℝ≥0∞) •
        randomizedWitnessEvaluationMeasure H (w i) Q h := by
  classical
  let μ : Fin M → Measure (EvaluationSpace Q) :=
    fun j => randomizedWitnessEvaluationMeasure H (w j) Q h
  haveI : IsFiniteMeasure (uniformPolynomialMeasure p h) := by
    dsimp [uniformPolynomialMeasure]
    infer_instance
  haveI : ∀ j : Fin M, IsFiniteMeasure (μ j) := by
    intro j
    change IsFiniteMeasure
      (Measure.map
        (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w j) Q r.val)
        (uniformPolynomialMeasure p h))
    exact Measure.isFiniteMeasure_map (uniformPolynomialMeasure p h) _
  haveI : ∀ j : Fin M, SigmaFinite (μ j) := by
    intro j
    infer_instance
  rw [jointRandomizedWitnessEvaluationMeasure_eq_pi]
  simpa [JointEvaluationSpace] using
    (Measure.pi_map_eval (μ := μ) i)

lemma jointRandomizedWitnessEvaluationMeasure_eq_pi_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationMeasure H w Q h =
      Measure.pi (fun _ : Fin M => uniformEvaluationMeasure Q) := by
  calc
    jointRandomizedWitnessEvaluationMeasure H w Q h =
        jointRandomizedWitnessEvaluationMeasure H (fun _ => 0) Q h := by
          apply jointRandomizedWitnessEvaluationMeasure_congr H w (fun _ => 0) Q h
          intro i
          calc
            randomizedWitnessEvaluationMeasure H (w i) Q h = uniformEvaluationMeasure Q := by
              exact Prob.LegacyAmbient.randomizedEval_eq_uniform H (w i) Q h h_card h_eval_uniform h_disjoint
            _ = randomizedWitnessEvaluationMeasure H 0 Q h := by
              symm
              exact Prob.LegacyAmbient.randomizedEval_eq_uniform H 0 Q h h_card h_eval_uniform h_disjoint
    _ = Measure.pi (fun _ : Fin M => uniformEvaluationMeasure Q) := by
          have hfactor :
              (fun i : Fin M => randomizedWitnessEvaluationMeasure H 0 Q h) =
                (fun _ : Fin M => uniformEvaluationMeasure Q) := by
            funext i
            exact Prob.LegacyAmbient.randomizedEval_eq_uniform H 0 Q h h_card h_eval_uniform h_disjoint
          rw [jointRandomizedWitnessEvaluationMeasure_eq_pi]
          simp [hfactor]

lemma jointRandomizedWitnessEvaluationMeasure_map_eval_eq_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (i : Fin M) :
    Measure.map (Function.eval i) (jointRandomizedWitnessEvaluationMeasure H w Q h) =
      ((∏ _j ∈ Finset.univ.erase i, uniformEvaluationMeasure Q Set.univ) : ℝ≥0∞) •
        uniformEvaluationMeasure Q := by
  have hfactor : ∀ j : Fin M,
      randomizedWitnessEvaluationMeasure H (w j) Q h = uniformEvaluationMeasure Q := by
    intro j
    exact Prob.LegacyAmbient.randomizedEval_eq_uniform H (w j) Q h h_card h_eval_uniform h_disjoint
  calc
    Measure.map (Function.eval i) (jointRandomizedWitnessEvaluationMeasure H w Q h)
      = ((∏ j ∈ Finset.univ.erase i,
            randomizedWitnessEvaluationMeasure H (w j) Q h Set.univ) : ℝ≥0∞) •
          randomizedWitnessEvaluationMeasure H (w i) Q h := by
            exact jointRandomizedWitnessEvaluationMeasure_map_eval H w Q h i
    _ = ((∏ j ∈ Finset.univ.erase i, uniformEvaluationMeasure Q Set.univ) : ℝ≥0∞) •
          uniformEvaluationMeasure Q := by
            simp [hfactor]

lemma uniformEvaluationProbabilityMeasure_isProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e))
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    IsProbabilityMeasure (uniformEvaluationProbabilityMeasure Q) := by
  constructor
  rw [uniformEvaluationProbabilityMeasure, Measure.smul_apply]
  have h_univ :
      (Measure.count : Measure (EvaluationSpace Q)) Set.univ = Fintype.card (EvaluationSpace Q) := by
    simp
  rw [h_univ]
  have h_card_pos : 0 < Fintype.card (EvaluationSpace Q) := Fintype.card_pos_iff.mpr inferInstance
  have h_card_ne_top : ((Fintype.card (EvaluationSpace Q) : ℕ) : ENNReal) ≠ ⊤ := by
    simp
  simpa using ENNReal.inv_mul_cancel (by
    exact_mod_cast Nat.ne_of_gt h_card_pos) h_card_ne_top

lemma uniformEvaluationProbabilityMeasure_apply_singleton
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e))
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (x : EvaluationSpace Q) :
    uniformEvaluationProbabilityMeasure Q {x} =
      (Fintype.card (EvaluationSpace Q) : ENNReal)⁻¹ := by
  rw [uniformEvaluationProbabilityMeasure, Measure.smul_apply]
  simp

lemma randomizedWitnessEvaluationMeasure_univ
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    randomizedWitnessEvaluationMeasure H w Q h Set.univ =
      Fintype.card (PolynomialsDegreeLt p h) := by
  rw [randomizedWitnessEvaluationMeasure,
    Measure.map_apply_of_aemeasurable (AEMeasurable.of_discrete : AEMeasurable _ _)
      MeasurableSet.univ]
  simp [uniformPolynomialMeasure]

lemma jointRandomizedWitnessEvaluationMeasure_univ
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    jointRandomizedWitnessEvaluationMeasure H w Q h Set.univ =
      Fintype.card (Fin M → PolynomialsDegreeLt p h) := by
  rw [jointRandomizedWitnessEvaluationMeasure,
    Measure.map_apply_of_aemeasurable (AEMeasurable.of_discrete : AEMeasurable _ _)
      MeasurableSet.univ, Set.preimage_univ]
  haveI : IsFiniteMeasure (uniformPolynomialMeasure p h) := by
    dsimp [uniformPolynomialMeasure]
    infer_instance
  haveI : SigmaFinite (uniformPolynomialMeasure p h) := by
    infer_instance
  haveI : ∀ i : Fin M, SigmaFinite (uniformPolynomialMeasure p h) := by
    intro i
    infer_instance
  rw [Measure.pi_univ]
  simp [uniformPolynomialMeasure]

lemma jointRandomizedWitnessEvaluationProbabilityMeasure_isProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    IsProbabilityMeasure (jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h) := by
  constructor
  rw [jointRandomizedWitnessEvaluationProbabilityMeasure, Measure.smul_apply,
    jointRandomizedWitnessEvaluationMeasure_univ]
  have h_card_pos : 0 < Fintype.card (Fin M → PolynomialsDegreeLt p h) :=
    Fintype.card_pos_iff.mpr inferInstance
  have h_card_ne_top :
      ((Fintype.card (Fin M → PolynomialsDegreeLt p h) : ℕ) : ENNReal) ≠ ⊤ := by
    simp
  simpa using ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.ne_of_gt h_card_pos) h_card_ne_top

lemma jointRandomizedWitnessEvaluationMeasure_witness_independent
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationMeasure H w Q h =
      jointRandomizedWitnessEvaluationMeasure H w' Q h := by
  calc
    jointRandomizedWitnessEvaluationMeasure H w Q h =
        Measure.pi (fun _ : Fin M => uniformEvaluationMeasure Q) := by
          exact jointRandomizedWitnessEvaluationMeasure_eq_pi_uniform H w Q h
            h_card h_eval_uniform h_disjoint
    _ = jointRandomizedWitnessEvaluationMeasure H w' Q h := by
          symm
          exact jointRandomizedWitnessEvaluationMeasure_eq_pi_uniform H w' Q h
            h_card h_eval_uniform h_disjoint

/-- Joint witness-independence using the corrected range model and the exact
    degree-reduction target, rather than the old ambient full-space uniformity
    bridge. -/
lemma jointRandomizedWitnessEvaluationMeasure_witness_independent_of_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : Prob.EvaluationRangeDegreeReduction Q h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationMeasure H w Q h =
      jointRandomizedWitnessEvaluationMeasure H w' Q h := by
  apply jointRandomizedWitnessEvaluationMeasure_congr H w w' Q h
  intro i
  exact Prob.witness_independence_of_degreeReduction H (w i) (w' i) Q h h_reduce h_disjoint

/-- Joint witness-independence from the concrete paper-shaped degree budget
    `e * |Q| ≤ h`, using the minpoly-product degree-reduction theorem in
    `Prob.Uniform`. -/
lemma jointRandomizedWitnessEvaluationMeasure_witness_independent_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationMeasure H w Q h =
      jointRandomizedWitnessEvaluationMeasure H w' Q h := by
  exact jointRandomizedWitnessEvaluationMeasure_witness_independent_of_degreeReduction
    H w w' Q h (Prob.evaluationRangeDegreeReduction_of_card_mul_le Q h h_card) h_disjoint

lemma jointRandomizedWitnessEvaluationProbabilityMeasure_eq_pi_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p h) = Fintype.card (EvaluationSpace Q)) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h =
      Measure.pi (fun _ : Fin M => uniformEvaluationProbabilityMeasure Q) := by
  classical
  haveI : Countable (JointEvaluationSpace p e Q M) := by
    delta JointEvaluationSpace
    infer_instance
  refine Measure.ext_iff_singleton.mpr ?_
  intro x
  have h_singleton :
      ({x} : Set (JointEvaluationSpace p e Q M)) =
        Set.pi Set.univ (fun i : Fin M => ({x i} : Set (EvaluationSpace Q))) := by
    ext y
    constructor
    · intro hy
      subst hy
      intro i hi
      simp
    · intro hy
      apply _root_.funext
      intro i
      have hyi : y i ∈ ({x i} : Set (EvaluationSpace Q)) := hy i (by simp)
      simpa using hyi
  have h_card_source :
      Fintype.card (Fin M → PolynomialsDegreeLt p h) =
        (Fintype.card (PolynomialsDegreeLt p h)) ^ M := by
    simp
  haveI : IsFiniteMeasure (uniformEvaluationMeasure Q) := by
    dsimp [uniformEvaluationMeasure]
    infer_instance
  haveI : SigmaFinite (uniformEvaluationMeasure Q) := by
    infer_instance
  haveI : IsProbabilityMeasure (uniformEvaluationProbabilityMeasure Q) :=
    uniformEvaluationProbabilityMeasure_isProbabilityMeasure Q
  haveI : SigmaFinite (uniformEvaluationProbabilityMeasure Q) := by
    infer_instance
  rw [jointRandomizedWitnessEvaluationProbabilityMeasure, Measure.smul_apply, h_singleton,
    jointRandomizedWitnessEvaluationMeasure_eq_pi_uniform H w Q h
      h_card h_eval_uniform h_disjoint]
  have h_left :
      (Measure.pi (fun _ : Fin M => uniformEvaluationMeasure Q))
        (Set.univ.pi (fun i : Fin M => ({x i} : Set (EvaluationSpace Q)))) = 1 := by
    rw [Measure.pi_pi]
    simp [uniformEvaluationMeasure]
  have h_right :
      (Measure.pi (fun _ : Fin M => uniformEvaluationProbabilityMeasure Q))
        (Set.univ.pi (fun i : Fin M => ({x i} : Set (EvaluationSpace Q)))) =
          (((Fintype.card (EvaluationSpace Q) : ENNReal)⁻¹) ^ M) := by
    rw [Measure.pi_pi]
    simp [uniformEvaluationProbabilityMeasure, Finset.prod_const]
  calc
    ((Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal)⁻¹) •
        (Measure.pi (fun _ : Fin M => uniformEvaluationMeasure Q))
          (Set.univ.pi (fun i : Fin M => ({x i} : Set (EvaluationSpace Q))))
      = ((Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal)⁻¹) := by
          simp [h_left]
    _ = (((Fintype.card (EvaluationSpace Q) : ENNReal)⁻¹) ^ M) := by
          rw [h_card_source, h_card_eq]
          simp [ENNReal.inv_pow]
    _ = (Measure.pi (fun _ : Fin M => uniformEvaluationProbabilityMeasure Q))
          (Set.univ.pi (fun i : Fin M => ({x i} : Set (EvaluationSpace Q)))) := by
          rw [h_right]

lemma jointRandomizedWitnessEvaluationProbabilityMeasure_map_eval_eq_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p h) = Fintype.card (EvaluationSpace Q))
    (i : Fin M) :
    Measure.map (Function.eval i) (jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h) =
      uniformEvaluationProbabilityMeasure Q := by
  haveI : IsProbabilityMeasure (uniformEvaluationProbabilityMeasure Q) :=
    uniformEvaluationProbabilityMeasure_isProbabilityMeasure Q
  calc
    Measure.map (Function.eval i) (jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h)
      = Measure.map (Function.eval i) (Measure.pi (fun _ : Fin M => uniformEvaluationProbabilityMeasure Q)) := by
          rw [jointRandomizedWitnessEvaluationProbabilityMeasure_eq_pi_uniform
            H w Q h h_card h_eval_uniform h_disjoint h_card_eq]
    _ = uniformEvaluationProbabilityMeasure Q := by
          simpa using pi_map_eval_eq
            (fun _ : Fin M => uniformEvaluationProbabilityMeasure Q) i

lemma jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h := by
  rw [jointRandomizedWitnessEvaluationProbabilityMeasure,
    jointRandomizedWitnessEvaluationProbabilityMeasure]
  congr 1
  exact jointRandomizedWitnessEvaluationMeasure_witness_independent
    H w w' Q h h_card h_eval_uniform h_disjoint

/-- Normalized joint witness-independence using the corrected range model and
    degree-reduction target. -/
lemma jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_reduce : Prob.EvaluationRangeDegreeReduction Q h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h := by
  rw [jointRandomizedWitnessEvaluationProbabilityMeasure,
    jointRandomizedWitnessEvaluationProbabilityMeasure]
  congr 1
  exact jointRandomizedWitnessEvaluationMeasure_witness_independent_of_degreeReduction
    H w w' Q h h_reduce h_disjoint

/-- Normalized joint witness-independence from the concrete paper-shaped degree
    budget `e * |Q| ≤ h`. -/
lemma jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)]
    (h_card : e * Q.card ≤ h)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h := by
  exact jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
    H w w' Q h (Prob.evaluationRangeDegreeReduction_of_card_mul_le Q h h_card) h_disjoint

lemma jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p h) = Fintype.card (EvaluationSpace Q))
    (x : JointEvaluationSpace p e Q M) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h {x} =
      (((Fintype.card (EvaluationSpace Q) : ENNReal)⁻¹) ^ M) := by
  have h_singleton :
      ({x} : Set (JointEvaluationSpace p e Q M)) =
        Set.pi Set.univ (fun i : Fin M => ({x i} : Set (EvaluationSpace Q))) := by
    ext y
    constructor
    · intro hy
      subst hy
      intro i hi
      simp
    · intro hy
      apply _root_.funext
      intro i
      have hyi : y i ∈ ({x i} : Set (EvaluationSpace Q)) := hy i (by simp)
      simpa using hyi
  haveI : IsProbabilityMeasure (uniformEvaluationProbabilityMeasure Q) :=
    uniformEvaluationProbabilityMeasure_isProbabilityMeasure Q
  haveI : SigmaFinite (uniformEvaluationProbabilityMeasure Q) := by
    infer_instance
  have h_prob :
      (Measure.pi (fun _ : Fin M => uniformEvaluationProbabilityMeasure Q))
        (Set.pi Set.univ (fun i : Fin M => ({x i} : Set (EvaluationSpace Q)))) =
          (((Fintype.card (EvaluationSpace Q) : ENNReal)⁻¹) ^ M) := by
    simpa [uniformEvaluationProbabilityMeasure, Finset.prod_const] using
      (Measure.pi_pi (μ := fun _ : Fin M => uniformEvaluationProbabilityMeasure Q)
        (s := fun i : Fin M => ({x i} : Set (EvaluationSpace Q))))
  rw [jointRandomizedWitnessEvaluationProbabilityMeasure_eq_pi_uniform
      H w Q h h_card h_eval_uniform h_disjoint h_card_eq, h_singleton]
  exact h_prob

lemma jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton_witness_independent
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (x : JointEvaluationSpace p e Q M) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h {x} =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h {x} := by
  simpa using congrArg (fun μ => μ {x})
    (jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent
      H w w' Q h h_card h_eval_uniform h_disjoint)

lemma jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton_uniform
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (h_card : (galoisClosure Q).card ≤ h)
    (h_eval_uniform : evaluationMeasure Q h = uniformEvaluationMeasure Q)
    (h_disjoint : ∀ q ∈ Q, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e)))
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p h) = Fintype.card (EvaluationSpace Q))
    (x y : JointEvaluationSpace p e Q M) :
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h {x} =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h {y} := by
  calc
    jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h {x}
      = (((Fintype.card (EvaluationSpace Q) : ENNReal)⁻¹) ^ M) := by
          exact jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton
            H w Q h h_card h_eval_uniform h_disjoint h_card_eq x
    _ = jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h {y} := by
          symm
          exact jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton
            H w' Q h h_card h_eval_uniform h_disjoint h_card_eq y

/-! ## Legacy Ambient-Space Joint Distribution Helpers

The lemmas below are preserved for backward compatibility. They operate on the
full ambient `EvaluationSpace` rather than the corrected `EvaluationRange` used
by the main theorem path. New code should use `witness_independence_of_card_mul_le`
and other `EvaluationRange`-based theorems from `Prob.Uniform`.

These lemmas require explicit equality hypotheses like
`evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F` rather than
using the corrected range formulation directly.
-/

namespace LegacyAmbient

/-- Legacy ambient-space form of Lemma 1 (Extension field evaluation) for joint distribution:
    the M-witness evaluation distribution is uniform over the current modeled
    `EvaluationSpace` product and independent of all witness polynomials, assuming
    the direct ambient equality
    `evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F`.

    **Note:** This is a structural statement; the full measure-theoretic proof
    would require product measure infrastructure.

    Deprecated: Use `witness_independence_of_card_mul_le` with the corrected
    `EvaluationRange` formulation. -/
theorem lemma1_joint_distribution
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
    evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F →
    -- The joint distribution is the product of uniform distributions
    -- and is independent of the witnesses
    ∀ (w' : Fin M → Polynomial (ZMod p)),
      jointRandomizedWitnessEvaluationMeasure H w qs.Q_F hdeg =
      jointRandomizedWitnessEvaluationMeasure H w' qs.Q_F hdeg := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 h_eval_uniform
    w'
  exact jointRandomizedWitnessEvaluationMeasure_witness_independent H w w' qs.Q_F hdeg
    (galoisClosure_card_le_h qs h_bound) h_eval_uniform qs.h_Q_F_disjoint

/-- Probability-level version of Lemma 1 (Extension field evaluation) for joint distribution: the normalized
    M-witness evaluation law is independent of the witness family. -/
theorem lemma1_joint_distribution_probability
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
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F →
    ∀ (w' : Fin M → Polynomial (ZMod p)),
      jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' qs.Q_F hdeg := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 h_eval_uniform
    w'
  exact jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent
    H w w' qs.Q_F hdeg (galoisClosure_card_le_h qs h_bound)
      h_eval_uniform qs.h_Q_F_disjoint

/-- Probability-level form of Lemma 1 (Extension field evaluation): the normalized joint witness-evaluation
    law is exactly the product of uniform factor laws. -/
theorem lemma1_joint_distribution_probability_eq_pi_uniform
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0)
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p hdeg) = Fintype.card (EvaluationSpace qs.Q_F)) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F →
      jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg =
        Measure.pi (fun _ : Fin M => uniformEvaluationProbabilityMeasure qs.Q_F) := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 h_eval_uniform
  exact jointRandomizedWitnessEvaluationProbabilityMeasure_eq_pi_uniform
    H w qs.Q_F hdeg (galoisClosure_card_le_h qs h_bound)
      h_eval_uniform qs.h_Q_F_disjoint h_card_eq

/-- Probability-level marginal form of Lemma 1 (Extension field evaluation): every coordinate of the
    normalized joint witness-evaluation law is uniformly distributed. -/
theorem lemma1_joint_distribution_probability_map_eval_eq_uniform
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0)
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p hdeg) = Fintype.card (EvaluationSpace qs.Q_F)) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F →
    ∀ (i : Fin M),
      Measure.map (Function.eval i)
          (jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg) =
        uniformEvaluationProbabilityMeasure qs.Q_F := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 h_eval_uniform i
  exact jointRandomizedWitnessEvaluationProbabilityMeasure_map_eval_eq_uniform
    H w qs.Q_F hdeg (galoisClosure_card_le_h qs h_bound)
      h_eval_uniform qs.h_Q_F_disjoint h_card_eq i

/-- Probability-level point-mass form of Lemma 1 (Extension field evaluation): every joint evaluation tuple
    has the same normalized probability. -/
theorem lemma1_joint_distribution_probability_apply_singleton
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0)
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p hdeg) = Fintype.card (EvaluationSpace qs.Q_F)) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F →
    ∀ (x : JointEvaluationSpace p e qs.Q_F M),
      jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg {x} =
        (((Fintype.card (EvaluationSpace qs.Q_F) : ENNReal)⁻¹) ^ M) := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 h_eval_uniform x
  exact jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton
    H w qs.Q_F hdeg (galoisClosure_card_le_h qs h_bound)
      h_eval_uniform qs.h_Q_F_disjoint h_card_eq x

/-- Probability-level point-mass witness-independence form of Lemma 1 (Extension field evaluation): every
    singleton event has the same probability for any two witness families. -/
theorem lemma1_joint_distribution_probability_apply_singleton_witness_independent
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w w' : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F →
    ∀ (x : JointEvaluationSpace p e qs.Q_F M),
      jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg {x} =
        jointRandomizedWitnessEvaluationProbabilityMeasure H w' qs.Q_F hdeg {x} := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 h_eval_uniform x
  exact jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton_witness_independent
    H w w' qs.Q_F hdeg (galoisClosure_card_le_h qs h_bound)
      h_eval_uniform qs.h_Q_F_disjoint x

/-- Probability-level uniform singleton-mass form of Lemma 1 (Extension field evaluation): under the exact
    cardinality hypothesis, any two witness families assign the same mass to any
    two singleton joint evaluation events. -/
theorem lemma1_joint_distribution_probability_apply_singleton_uniform
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w w' : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (_h_H_nonempty : H.Nonempty)
    (_h_h_pos : hdeg > 0)
    (h_card_eq : Fintype.card (PolynomialsDegreeLt p hdeg) = Fintype.card (EvaluationSpace qs.Q_F)) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    evaluationMeasure qs.Q_F hdeg = uniformEvaluationMeasure qs.Q_F →
    ∀ (x y : JointEvaluationSpace p e qs.Q_F M),
      jointRandomizedWitnessEvaluationProbabilityMeasure H w qs.Q_F hdeg {x} =
        jointRandomizedWitnessEvaluationProbabilityMeasure H w' qs.Q_F hdeg {y} := by
  intro measurableSpace1 discreteSpace1 measurableSpace2 discreteSpace2 h_eval_uniform x y
  exact jointRandomizedWitnessEvaluationProbabilityMeasure_apply_singleton_uniform
    H w w' qs.Q_F hdeg (galoisClosure_card_le_h qs h_bound)
      h_eval_uniform qs.h_Q_F_disjoint h_card_eq x y

end LegacyAmbient

end JointDistribution

/-! ## Legacy Statement Structure

The following structure is provided for backward compatibility with theorems
that used the old `EvaluationsUniformStatement` name.
-/

/-- Backward-compatible alias for `EvaluationsUniform`. -/
abbrev EvaluationsUniformStatement
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] : Prop :=
  EvaluationsUniform H w Q h

/-- Backward-compatible alias for `EvaluationsIndependent`. -/
abbrev EvaluationsIndependentStatement
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] : Prop :=
  EvaluationsIndependent H Q h

/-- Multi-witness uniformity statement (backward compatible). -/
def MultiWitnessEvaluationUniform
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D) : Prop :=
  ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
  ∀ (i : Fin M), EvaluationsUniform H (w i) qs.Q_F hdeg
    ∧ EvaluationsIndependent H qs.Q_F hdeg

/-- Legacy theorem name for backward compatibility.
    This is now an alias for `lemma1_extension_field_evaluation`. -/
theorem extension_field_evaluation
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    MultiWitnessEvaluationUniform p e H hdeg M w n_F n_D qs := by
  intro _ _ _ _ i
  exact
    lemma1_extension_field_evaluation p e H hdeg M w n_F n_D qs
      h_bound h_H_nonempty h_h_pos i

/-- Legacy theorem name for backward compatibility.
    This is now an alias for `lemma1_single_witness`. -/
theorem uniform_distribution_eval
    (p : ℕ) [Fact p.Prime] (e : ℕ) [he : Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (w : Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D)
    (h_bound : e * n_F + n_D ≤ hdeg)
    (h_H_nonempty : H.Nonempty)
    (h_h_pos : hdeg > 0) :
    ∀ [MeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p hdeg)]
    [MeasurableSpace (EvaluationSpace qs.Q_F)]
    [DiscreteMeasurableSpace (EvaluationSpace qs.Q_F)],
    EvaluationsUniform H w qs.Q_F hdeg ∧
    EvaluationsIndependent H qs.Q_F hdeg := by
  intro _ _ _ _
  exact
    lemma1_single_witness p e H hdeg w n_F n_D qs
      h_bound h_H_nonempty h_h_pos

end ZkStarks
