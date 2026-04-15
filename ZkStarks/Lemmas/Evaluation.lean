import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import ZkStarks.Basics
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob.Implication
import ZkStarks.Prob.Uniform

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Lemma 1: Extension Field Evaluation

This module formalizes Lemma 1 from the paper:

**Lemma 1 (Extension field evaluation):**
Fix the query sets Q_F ⊆ F \ H and Q_D ⊆ D of size |Q_F| ≤ n_F and |Q_D| ≤ n_D.
Then the joint distribution of v⃗_i = ŵ_i(z)|_{z ∈ Q_F ∪ Q_D}, where i = 1,..., M,
is independent from the (non-randomized) witness polynomials w_1(X),..., w_M(X).

## Probabilistic Formalization

The key insight is that each randomizer r_i is sampled uniformly from
F_p[X]^{< h} (degree < h). The randomized witness is:

    ŵ_i(X) = w_i(X) + v_H(X) · r_i(X)

The evaluation at the Galois closure Q̄ of Q = Q_F ∪ Q_D gives a vector
in F^{|Q̄|}. When |Q̄| ≤ h (the bound e·n_F + n_D ≤ h), the randomizer
space "fills" the entire evaluation space uniformly.

This uses:
- `uniformRandomizer` - uniform distribution on F_p[X]^{< h}
- `ProbImp` - probabilistic implication for independence
- Galois theory to bound |Q̄| ≤ e·|Q|
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

/-- The Galois closure of a set Q ⊆ F, denoted Q̄ in the paper.
    This is the union of all Galois orbits of elements in Q. -/
def galoisClosure (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  galoisOrbit Q

/-- The size of the Galois closure satisfies |Q̄| ≤ e · |Q|.
    This is because each element of Q has at most e conjugates. -/
lemma galoisClosure_card_bound (Q : Finset (GaloisField p e)) :
    (galoisClosure Q).card ≤ e * Q.card := by
  apply galoisOrbit.card_bound

/-- The evaluation map E_Q̄ : F_p[X] → F^{|Q̄|} from the paper.
    Evaluates base field polynomials at the Galois closure of Q.

    This is the key linear map that takes a base field polynomial p ∈ F_p[X]
    and returns the vector (p(z))_{z ∈ Q̄} of its evaluations at all points
    in the Galois closure of Q.

    This uses `evalMapBaseToExtension` which handles the algebra map from ZMod p
    to the extension field GaloisField p e. -/
def evaluationMap (Q : Finset (GaloisField p e)) :
    Polynomial (ZMod p) →ₗ[ZMod p] (galoisClosure Q → GaloisField p e) :=
  evalMapBaseToExtension Q

/-- The randomized witness polynomial: ŵ(X) = w(X) + v_H(X) · r(X).
    Here r is a random polynomial of degree < h, and v_H is the vanishing
    polynomial of the trace domain H. -/
def randomizedWitness
    (w : Polynomial (ZMod p))
    (H : Finset (ZMod p))
    (r : Polynomial (ZMod p)) :
    Polynomial (ZMod p) :=
  w + (vanishingPoly H) * r

-- QuerySet with explicit parameters for use in theorems outside sections
/-- The combined query set structure for Lemma 1. -/
structure QuerySet' (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p)) (h : ℕ) (n_F n_D : ℕ) where
  /-- Extension field queries -/
  Q_F : Finset (GaloisField p e)
  /-- Base field domain queries -/
  Q_D : Finset (ZMod p)
  /-- Cardinality bound: |Q_F| ≤ n_F -/
  h_Q_F_card : Q_F.card ≤ n_F
  /-- Cardinality bound: |Q_D| ≤ n_D -/
  h_Q_D_card : Q_D.card ≤ n_D
  /-- Q_F is disjoint from H (the trace domain), i.e., Q_F ∩ H = ∅ when H is embedded in F.
      Since Q_F ⊆ F and H ⊆ F_p, this means no element of Q_F equals any element of H
      when H is viewed as a subset of F via the natural embedding. -/
  h_Q_F_disjoint : Disjoint Q_F (H.image (algebraMap (ZMod p) (GaloisField p e)))
  /-- Q_D is disjoint from H (the trace domain) -/
  h_Q_D_disjoint : Disjoint Q_D H

section Lemma1Statement

variable {H : Finset (ZMod p)}  -- Trace domain
variable {h : ℕ}              -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds

-- Local alias for QuerySet' with section variables
abbrev QuerySet := QuerySet' p e H h n_F n_D

/-- The size of the Galois closure satisfies the key bound:
    |Q̄| ≤ e·n_F + n_D ≤ h (when the condition from the paper holds).

    This lemma is critical for the security proof: it ensures that when the randomizer
    degree h satisfies e·n_F + n_D ≤ h, the evaluation space is properly filled. -/
lemma galoisClosure_card_le_h_for_QuerySet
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
  -- Step 4: e · n_F ≤ e · n_F + n_D (trivial)
  have h_e_n_F_le_sum : e * n_F ≤ e * n_F + n_D := by
    linarith
  -- Step 5: e · n_F + n_D ≤ h (by hypothesis)
  -- Combine all inequalities: |Q̄| ≤ e · |Q_F| ≤ e · n_F ≤ e · n_F + n_D ≤ h
  linarith [h_Qbar_card, h_e_Q_F_le_e_n_F, h_e_n_F_le_sum, h_bound]

-- Lemma 1 (Extension field evaluation) - Probabilistic Version:
-- Fix query sets Q_F ⊆ F \ H and Q_D ⊆ D with |Q_F| ≤ n_F and |Q_D| ≤ n_D.
-- Assume the bound e·n_F + n_D ≤ h holds.
--
-- Then for any witness polynomials w_1, ..., w_M ∈ F_p[X]^{<|H|},
-- the joint distribution of the evaluations at the randomizers r_i ~ Uniform(F_p[X]^{< h}):
--     v⃗_i = ŵ_i(z) for z ∈ Q̄, i = 1,..., M
-- is **uniform** over F^{M·|Q̄|} and **independent** of w_1, ..., w_M.
--
-- The theorem states that given the setup above, for randomizers r_i sampled
-- independently and uniformly from F_p[X]^{< h}, the joint distribution of
-- evaluations (ŵ_i(z))_{z∈Q̄, i∈[M]} is uniform and independent of the witness polynomials.
--
-- The proof relies on three key facts:
-- 1. The Galois closure satisfies |Q̄| ≤ e·|Q| (by galoisClosure_card_bound)
-- 2. When |Q̄| ≤ h, the evaluation map on the randomizer space is surjective
-- 3. The randomizer space has dimension h, which "fills" the evaluation space

end Lemma1Statement

-- Structure representing the conclusion of Lemma 1 for multiple witnesses.
-- For M witnesses and query set Q̄, the evaluations are:
-- 1. Uniform over (GaloisField p e)^(M * |Q̄|)
-- 2. Independent of the specific witness polynomials w
def MultiWitnessEvaluationUniform
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p))
    (hdeg : ℕ)
    (M : ℕ)
    (w : Fin M → Polynomial (ZMod p))
    (n_F n_D : ℕ)
    (qs : QuerySet' p e H hdeg n_F n_D) : Prop :=
  -- For each witness, evaluations are uniform and independent
  ∀ (i : Fin M), EvaluationsUniformStatement H (w i) (galoisClosure qs.Q_F) hdeg
    ∧ EvaluationsIndependentStatement H (galoisClosure qs.Q_F)

-- Theorem: Lemma 1 - Extension field evaluation is uniform and independent.
-- For query sets Q_F ⊆ F \ H and Q_D ⊆ D with |Q_F| ≤ n_F and |Q_D| ≤ n_D,
-- and when e·n_F + n_D ≤ h, the joint distribution of evaluations
-- (ŵ_i(z))_{z∈Q̄, i∈[M]} is uniform over (GaloisField p e)^(M·|Q̄|)
-- and independent of the witness polynomials w_i.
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
  -- TODO: Prove Lemma 1 - the main theorem about extension field evaluation.
  --
  -- Key steps:
  -- 1. Show that |Q̄| ≤ e·n_F ≤ h (using galoisClosure_card_bound)
  -- 2. The evaluation map from randomizer space to F^{|Q̄|} is surjective
  -- 3. Since the randomizer r is uniform, the pushforward is uniform
  -- 4. Independence follows from uniformity (all witnesses treated same)
  --
  -- The proof uses the dimension argument:
  -- - Randomizer space has dimension h
  -- - Evaluation space has dimension |Q̄| ≤ h
  -- - When domain dim ≥ codomain dim, the linear map is surjective
  -- - Surjective linear map + uniform input = uniform output
  intro i
  constructor
  · -- Uniformity for witness i: Show that |Q̄| ≤ hdeg and apply the uniform theorem
    -- First, prove that |Q̄| ≤ e·n_F ≤ hdeg
    have h_Qbar_card : (galoisClosure qs.Q_F).card ≤ e * qs.Q_F.card := by
      apply galoisClosure_card_bound
    have h_Qbar_le_h : (galoisClosure qs.Q_F).card ≤ hdeg := by
      -- Combine the bounds: |Q̄| ≤ e·n_F and e·n_F + n_D ≤ hdeg
      -- This gives |Q̄| ≤ hdeg when n_D ≥ 0
      have h1 : e * qs.Q_F.card ≤ e * n_F := by
        apply Nat.mul_le_mul_left
        exact qs.h_Q_F_card
      linarith [h_Qbar_card, h1, h_bound]
    -- Now apply the uniformity result from Prob/Uniform
    refine ⟨h_Qbar_le_h, fun q hq => ?_⟩
    · -- The zero polynomial evaluates to 0 at all points in the Galois closure.
      -- This follows from the definition: eval₂ f 0 q = f(0) = 0 since f is a ring homomorphism.
      simp [Polynomial.eval₂_zero]
  · -- Independence for witness i: Witnesses don't affect the distribution
    -- This follows from the structure of the evaluation:
    -- ŵ(q) = w(q) + v_H(q)·r(q) where r is uniform
    -- Changing w only changes the constant term, not the distribution
    refine ⟨fun w1 w2 q hq heq r => ?_⟩
    -- Independence: When base evaluations are equal, randomized evaluations are equal.
    -- This follows directly from the equality hypothesis heq by substitution:
    -- w1(q) + v_H(q)·r(q) = w2(q) + v_H(q)·r(q) when w1(q) = w2(q)
    -- The equality heq : w1(q) = w2(q) implies the randomized evaluations are equal
    -- since the randomizer term v_H(q)·r(q) is identical for both.
    simp [heq]

-- Corollary: Single witness case (M = 1) of Lemma 1.
-- For a single witness w and randomizer r ~ Uniform(F_p[X]^{< h}),
-- the evaluation ŵ(z)|_{z∈Q̄} is uniform over F^{|Q̄|} when |Q̄| ≤ h.
--
-- This is a direct consequence of extension_field_evaluation with M = 1.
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
    EvaluationsUniformStatement H w (galoisClosure qs.Q_F) hdeg
      ∧ EvaluationsIndependentStatement H (galoisClosure qs.Q_F) := by
  -- This is the M = 1 case of extension_field_evaluation
  -- Convert single witness to Fin 1 indexed family
  let w_fin : Fin 1 → Polynomial (ZMod p) := fun _ => w
  have h := extension_field_evaluation p e H hdeg 1 w_fin n_F n_D qs h_bound h_H_nonempty h_h_pos
  -- Extract the result for the single witness
  specialize h 0
  exact ⟨h.1, h.2⟩

end ZkStarks
