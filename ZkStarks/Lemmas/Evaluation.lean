module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import ZkStarks.Basics
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import ZkStarks.Prob.ProductMeasure
public import ZkStarks.Prob.Uniform
public section
@[expose] section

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

/-- The masking budget `e * n_F + n_D` from Equation (1). -/
-- span: paper=e:size:S
def protocol1MaskingBudget (extensionDegree n_F n_D : ℕ) : ℕ :=
  extensionDegree * n_F + n_D

/-- Choosing `h` to be the Protocol 1 masking budget satisfies Equation (1). -/
lemma protocol1MaskingBudget_le
    (extensionDegree n_F n_D : ℕ) :
    extensionDegree * n_F + n_D ≤
      protocol1MaskingBudget extensionDegree n_F n_D := by
  rfl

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
-- span: paper=lem:evaluation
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
      randomizedWitnessEvaluationCountingMeasure H w1 qs.Q_F hdeg =
      randomizedWitnessEvaluationCountingMeasure H w2 qs.Q_F hdeg := by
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
corrected range model.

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
def jointRandomizedWitnessEvaluationCountingMeasure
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
    (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h))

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
  ((card : ENNReal)⁻¹) • jointRandomizedWitnessEvaluationCountingMeasure H w Q h

lemma jointRandomizedWitnessEvaluationCountingMeasure_eq_pi
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    jointRandomizedWitnessEvaluationCountingMeasure H w Q h =
      Measure.pi (fun i : Fin M => randomizedWitnessEvaluationCountingMeasure H (w i) Q h) := by
  have h_meas :
      ∀ i : Fin M,
        AEMeasurable
          (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)
          (uniformPolynomialCountingMeasure p h) := by
    intro i
    exact AEMeasurable.of_discrete
  have h_sigma :
      ∀ i : Fin M,
        SigmaFinite
          ((uniformPolynomialCountingMeasure p h).map
            (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)) := by
    intro i
    have : IsFiniteMeasure (uniformPolynomialCountingMeasure p h) := by
      dsimp [uniformPolynomialCountingMeasure]
      infer_instance
    have : IsFiniteMeasure
        ((uniformPolynomialCountingMeasure p h).map
          (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)) := by
      exact Measure.isFiniteMeasure_map (uniformPolynomialCountingMeasure p h) _
    infer_instance
  let : ∀ i : Fin M,
      SigmaFinite
        ((uniformPolynomialCountingMeasure p h).map
          (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w i) Q r.val)) := h_sigma
  dsimp only [jointRandomizedWitnessEvaluationCountingMeasure,
    jointRandomizedWitnessEvaluationFun, randomizedWitnessEvaluationCountingMeasure,
    JointEvaluationSpace]
  exact Measure.pi_map_pi
    (μ := fun _ : Fin M => uniformPolynomialCountingMeasure p h)
    (f := fun i (r : PolynomialsDegreeLt p h) => randomizedWitnessEvaluationFun H (w i) Q r.val)
    h_meas

lemma jointRandomizedWitnessEvaluationCountingMeasure_congr
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w w' : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (hμ : ∀ i : Fin M,
      randomizedWitnessEvaluationCountingMeasure H (w i) Q h =
        randomizedWitnessEvaluationCountingMeasure H (w' i) Q h) :
    jointRandomizedWitnessEvaluationCountingMeasure H w Q h =
      jointRandomizedWitnessEvaluationCountingMeasure H w' Q h := by
  rw [jointRandomizedWitnessEvaluationCountingMeasure_eq_pi, jointRandomizedWitnessEvaluationCountingMeasure_eq_pi]
  exact congrArg Measure.pi (funext hμ)

lemma jointRandomizedWitnessEvaluationCountingMeasure_map_eval
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)]
    (i : Fin M) :
    Measure.map (Function.eval i) (jointRandomizedWitnessEvaluationCountingMeasure H w Q h) =
      ((∏ j ∈ Finset.univ.erase i,
          randomizedWitnessEvaluationCountingMeasure H (w j) Q h Set.univ) : ℝ≥0∞) •
        randomizedWitnessEvaluationCountingMeasure H (w i) Q h := by
  classical
  let μ : Fin M → Measure (EvaluationSpace Q) :=
    fun j => randomizedWitnessEvaluationCountingMeasure H (w j) Q h
  have : IsFiniteMeasure (uniformPolynomialCountingMeasure p h) := by
    dsimp [uniformPolynomialCountingMeasure]
    infer_instance
  have : ∀ j : Fin M, IsFiniteMeasure (μ j) := by
    intro j
    change IsFiniteMeasure
      (Measure.map
        (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H (w j) Q r.val)
        (uniformPolynomialCountingMeasure p h))
    exact Measure.isFiniteMeasure_map (uniformPolynomialCountingMeasure p h) _
  have : ∀ j : Fin M, SigmaFinite (μ j) := by
    intro j
    infer_instance
  rw [jointRandomizedWitnessEvaluationCountingMeasure_eq_pi]
  simpa [JointEvaluationSpace] using
    (Measure.pi_map_eval (μ := μ) i)

lemma uniformEvaluationProbabilityMeasure_isProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (Q : Finset (GaloisField p e))
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    IsProbabilityMeasure (uniformEvaluationProbabilityMeasure Q) := by
  constructor
  rw [uniformEvaluationProbabilityMeasure, smul_apply]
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
  rw [uniformEvaluationProbabilityMeasure, smul_apply]
  simp

lemma randomizedWitnessEvaluationCountingMeasure_univ
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    randomizedWitnessEvaluationCountingMeasure H w Q h Set.univ =
      Fintype.card (PolynomialsDegreeLt p h) := by
  rw [randomizedWitnessEvaluationCountingMeasure,
    Measure.map_apply_of_aemeasurable (AEMeasurable.of_discrete : AEMeasurable _ _)
      MeasurableSet.univ]
  simp [uniformPolynomialCountingMeasure]

lemma jointRandomizedWitnessEvaluationCountingMeasure_univ
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)]
    (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] :
    jointRandomizedWitnessEvaluationCountingMeasure H w Q h Set.univ =
      Fintype.card (Fin M → PolynomialsDegreeLt p h) := by
  rw [jointRandomizedWitnessEvaluationCountingMeasure,
    Measure.map_apply_of_aemeasurable (AEMeasurable.of_discrete : AEMeasurable _ _)
      MeasurableSet.univ, Set.preimage_univ]
  have : IsFiniteMeasure (uniformPolynomialCountingMeasure p h) := by
    dsimp [uniformPolynomialCountingMeasure]
    infer_instance
  have : SigmaFinite (uniformPolynomialCountingMeasure p h) := by
    infer_instance
  have : ∀ i : Fin M, SigmaFinite (uniformPolynomialCountingMeasure p h) := by
    intro i
    infer_instance
  rw [Measure.pi_univ]
  simp [uniformPolynomialCountingMeasure]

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
  rw [jointRandomizedWitnessEvaluationProbabilityMeasure, smul_apply,
    jointRandomizedWitnessEvaluationCountingMeasure_univ]
  have h_card_pos : 0 < Fintype.card (Fin M → PolynomialsDegreeLt p h) :=
    Fintype.card_pos_iff.mpr inferInstance
  have h_card_ne_top :
      ((Fintype.card (Fin M → PolynomialsDegreeLt p h) : ℕ) : ENNReal) ≠ ⊤ := by
    simp
  simpa using ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.ne_of_gt h_card_pos) h_card_ne_top

/-- Joint witness-independence using the corrected range model and the exact
    degree-reduction target, rather than the old ambient full-space uniformity
    bridge. -/
lemma jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_degreeReduction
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
    jointRandomizedWitnessEvaluationCountingMeasure H w Q h =
      jointRandomizedWitnessEvaluationCountingMeasure H w' Q h := by
  apply jointRandomizedWitnessEvaluationCountingMeasure_congr H w w' Q h
  intro i
  exact Prob.witness_independence_of_degreeReduction H (w i) (w' i) Q h h_reduce h_disjoint

/-- Joint witness-independence from the concrete paper-shaped degree budget
    `e * |Q| ≤ h`, using the minpoly-product degree-reduction theorem in
    `Prob.Uniform`. -/
lemma jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_card_mul_le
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
    jointRandomizedWitnessEvaluationCountingMeasure H w Q h =
      jointRandomizedWitnessEvaluationCountingMeasure H w' Q h := by
  exact jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_degreeReduction
    H w w' Q h (Prob.evaluationRangeDegreeReduction_of_card_mul_le Q h h_card) h_disjoint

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
  exact jointRandomizedWitnessEvaluationCountingMeasure_witness_independent_of_degreeReduction
    H w w' Q h h_reduce h_disjoint

/-- Normalized joint witness-independence from the concrete paper-shaped degree
    budget `e * |Q| ≤ h`. -/
-- span: paper=lem:evaluation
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

/-! ## Mixed extension and base-field queries -/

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

/-- A base-field polynomial that vanishes on every Frobenius conjugate of the
full Lagrange witness query set. Extension-field DEEP queries use minimal
polynomials, while embedded base-field FRI queries use linear factors. -/
def lagrangeFullWitnessMixedQueryVanishingProduct
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) : Polynomial (ZMod p) :=
  galoisClosureMinpolyProduct Q_F *
    galoisClosureMinpolyProduct (Q_F.image fun z => g * z) *
      vanishingPoly Q_D

lemma lagrangeFullWitnessMixedQueryVanishingProduct_monic
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullWitnessMixedQueryVanishingProduct
      (p := p) (e := e) g Q_F Q_D).Monic := by
  exact ((galoisClosureMinpolyProduct_monic Q_F).mul
    (galoisClosureMinpolyProduct_monic (Q_F.image fun z => g * z))).mul
      vanishingPoly.monic

lemma lagrangeFullWitnessMixedQueryVanishingProduct_degree_le
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p)) :
    (lagrangeFullWitnessMixedQueryVanishingProduct
      (p := p) (e := e) g Q_F Q_D).degree ≤
        e * Q_F.card + e * Q_F.card + Q_D.card := by
  unfold lagrangeFullWitnessMixedQueryVanishingProduct
  calc
    ((galoisClosureMinpolyProduct Q_F *
        galoisClosureMinpolyProduct (Q_F.image fun z => g * z)) *
        vanishingPoly Q_D).degree
        ≤ (galoisClosureMinpolyProduct Q_F).degree +
            (galoisClosureMinpolyProduct (Q_F.image fun z => g * z)).degree +
              (vanishingPoly Q_D).degree := by
          exact (Polynomial.degree_mul_le _ _).trans
            (add_le_add (Polynomial.degree_mul_le _ _) le_rfl)
    _ ≤ (e * Q_F.card : WithBot ℕ) +
          (e * (Q_F.image fun z => g * z).card : WithBot ℕ) + Q_D.card := by
          exact add_le_add
            (add_le_add (galoisClosureMinpolyProduct_degree_le Q_F)
              (galoisClosureMinpolyProduct_degree_le (Q_F.image fun z => g * z)))
            (by rw [vanishingPoly.degree_eq_card])
    _ ≤ (e * Q_F.card : WithBot ℕ) + e * Q_F.card + Q_D.card := by
          exact add_le_add
            (add_le_add le_rfl (by
              exact_mod_cast Nat.mul_le_mul_left e (Finset.card_image_le)))
            le_rfl

lemma lagrangeFullWitnessMixedQueryVanishingProduct_eval₂_eq_zero
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    (q : galoisClosure
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D)) :
    (lagrangeFullWitnessMixedQueryVanishingProduct
      (p := p) (e := e) g Q_F Q_D).eval₂
        (algebraMap (ZMod p) (GaloisField p e)) q = 0 := by
  rcases q with ⟨q, hq⟩
  simp only [galoisClosure, galoisOrbit, lagrangeFullWitnessQuerySet,
    Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨x, hx, i, _hi, rfl⟩
  rw [lagrangeFullWitnessMixedQueryVanishingProduct,
    Polynomial.eval₂_mul, Polynomial.eval₂_mul]
  rcases hx with (hxF | hxShifted) | ⟨a, haQD, rfl⟩
  · apply mul_eq_zero_of_left
    apply mul_eq_zero_of_left
    rw [galoisClosureMinpolyProduct, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero hxF (minpoly_eval₂_frobenius_pow_eq_zero x i)
  · apply mul_eq_zero_of_left
    apply mul_eq_zero_of_right
    rw [galoisClosureMinpolyProduct, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_image.mpr hxShifted)
      (minpoly_eval₂_frobenius_pow_eq_zero x i)
  · apply mul_eq_zero_of_right
    change (vanishingPoly Q_D).eval₂
        (algebraMap (ZMod p) (GaloisField p e))
        ((algebraMap (ZMod p) (GaloisField p e)) a ^ p ^ i) = 0
    rw [algebraMap_zmod_pow_pow_eq_self (p := p) (e := e) a i]
    rw [vanishingPoly, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero haQD (by simp)

/-- Degree reduction for the full Lagrange witness query set under Equation
(17) from the paper. -/
lemma lagrangeFullWitnessQuerySet_degreeReduction
    (g : GaloisField p e)
    (Q_F : Finset (GaloisField p e))
    (Q_D : Finset (ZMod p))
    {n_F n_D h : ℕ}
    (h_Q_F_card : Q_F.card ≤ n_F)
    (h_Q_D_card : Q_D.card ≤ n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) :
    EvaluationRangeDegreeReduction
      (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D) h := by
  have h_query_budget :
      e * Q_F.card + e * Q_F.card + Q_D.card ≤ h := by
    calc
      e * Q_F.card + e * Q_F.card + Q_D.card
          ≤ 2 * (e * n_F + n_D) := by
            nlinarith [Nat.mul_le_mul_left e h_Q_F_card]
      _ ≤ h := h_budget
  have h_degree :
      (lagrangeFullWitnessMixedQueryVanishingProduct
        (p := p) (e := e) g Q_F Q_D).degree ≤ (h : WithBot ℕ) := by
    exact (lagrangeFullWitnessMixedQueryVanishingProduct_degree_le
      (p := p) (e := e) g Q_F Q_D).trans (by exact_mod_cast h_query_budget)
  exact evaluationRangeDegreeReduction_of_base_vanishing
    (lagrangeFullWitnessQuerySet (p := p) (e := e) g Q_F Q_D) h
    (lagrangeFullWitnessMixedQueryVanishingProduct_monic
      (p := p) (e := e) g Q_F Q_D)
    h_degree
    (lagrangeFullWitnessMixedQueryVanishingProduct_eval₂_eq_zero
      (p := p) (e := e) g Q_F Q_D)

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

end ZkStarks
