module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Lagrange
public import ZkStarks.Lemmas.AIRSemantics
public import ZkStarks.Lemmas.ResidueDecomposition
public section
@[expose] section

noncomputable section
open scoped BigOperators
open Polynomial MvPolynomial

namespace ZkStarks

/-! # AIR constraint polynomials, satisfaction, and the quotient identity

This module ties the semantic constraint evaluators used by Protocol 3 (IOP
for AIR using DEEP-ALI) to the paper's multivariate constraint polynomials
`P_i(X, X_1, ..., X_M, Y_1, ..., Y_M)`, defines what it means for a
(randomized) trace to satisfy the AIR, proves the overall quotient identity
`overallConstraint = Z_H * q`, and derives the paper's quotient-degree budget
from those definitions. -/

variable {p : ℕ} [Fact p.Prime]

section ConstraintPolynomial

variable {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {M : ℕ}

/-- The variable index set for an AIR constraint polynomial `P_i`:
`X` (the selector), the current-row witness variables `X_1, ..., X_M`, and the
next-row witness variables `Y_1, ..., Y_M`. -/
-- span: paper=prot:deep_ali
inductive AIRConstraintVar (M : ℕ)
  | selector : AIRConstraintVar M
  | currentWitness : Fin M → AIRConstraintVar M
  | nextWitness : Fin M → AIRConstraintVar M

/-- A constraint polynomial in the paper's polynomial form:
`P_i ∈ K[X, X_1, ..., X_M, Y_1, ..., Y_M]`. -/
abbrev AIRConstraintPoly (K : Type*) [Field K] (M : ℕ) : Type _ :=
  MvPolynomial (AIRConstraintVar M) K

/-- The point evaluation of a constraint polynomial, in the argument order used
by `AIRConstraintEvaluator.eval`: the ambient point, the selector value, the
current-row witness values, and the shifted (next-row) witness values. -/
def airConstraintPolyEval
    (P : AIRConstraintPoly K M)
    (_x : K)
    (sv : K)
    (w w' : WitnessValueVector K M) :
    K :=
  MvPolynomial.aeval
    (R := K) (σ := AIRConstraintVar M) (S₁ := K)
    (fun v =>
      match v with
      | AIRConstraintVar.selector => sv
      | AIRConstraintVar.currentWitness i => w i
      | AIRConstraintVar.nextWitness i => w' i)
    P

/-- The evaluator tied to a constraint polynomial evaluates precisely the
polynomial `P_i` at the selector and witness values. -/
lemma airConstraintPolyEval_eq
    (P : AIRConstraintPoly K M)
    (x : K)
    (sv : K)
    (w w' : WitnessValueVector K M) :
    airConstraintPolyEval (K := K) P x sv w w' =
      MvPolynomial.eval₂ (algebraMap K K)
        (fun v =>
          match v with
          | AIRConstraintVar.selector => sv
          | AIRConstraintVar.currentWitness i => w i
          | AIRConstraintVar.nextWitness i => w' i)
        P :=
  MvPolynomial.aeval_def _ _

/-- Degree rules for one AIR constraint polynomial, matching the paper.

The paper's constraint polynomials `P_i` have total degree at most `d_AIR`
(the degree of the AIR) and degree at most `1` in the selector variable `X`.
The reduced degree `d = d_AIR - 1` is the parameter `air.reducedDegree` of
Protocol 3 (IOP for AIR using DEEP-ALI). -/
structure AIRConstraintDegreeRules (P : AIRConstraintPoly K M) (d_air : ℕ) : Prop where
  /-- `P_i` has total degree at most `d_AIR`. -/
  total_degree : P.totalDegree ≤ d_air
  /-- The selector variable `X` occurs with degree at most `1`. -/
  selector_degree : P.degreeOf AIRConstraintVar.selector ≤ 1

/-- Protocol 3 (IOP for AIR using DEEP-ALI) selector polynomials come from the
indicator of the constraint enforcement domain, a coset of a subgroup of `H`.
The selector for a singleton/coset indicator on a domain of size `|H|` is the
Lagrange indicator and has degree at most `|H| - 1`. This records the paper's
selector degree rule for one constraint's selector polynomial. -/
structure AIRSelectorDegreeRules (s : Polynomial (ZMod p)) (H_card : ℕ) : Prop where
  /-- The selector has degree at most `|H| - 1`. -/
  selector_degree : s.natDegree ≤ H_card - 1

/-- The tie between a semantic `AIRConstraintEvaluator` and a concrete
constraint polynomial: the evaluator is the point evaluation of `P`. This is
what makes the evaluator "the polynomial form used by the paper" rather than an
arbitrary function. -/
structure AIRConstraintEvaluatorTied (e : AIRConstraintEvaluator K M)
    (P : AIRConstraintPoly K M) : Prop where
  /-- The evaluator equals the constraint-polynomial evaluation everywhere. -/
  eval_eq : ∀ (x : K) (sv : K) (w w' : WitnessValueVector K M),
    e.eval x sv w w' = airConstraintPolyEval (K := K) P x sv w w'

/-- The single-variable constraint polynomial `P(s(X), ŵ_1(X), ..., ŵ_M(X),
ŵ_1(g·X), ..., ŵ_M(g·X)) ∈ K[X]` obtained by algebra-mapping each witness and
selector polynomial into `K[X]`, shifting, and substituting. -/
def airSubstitutedConstraintPoly
    (g : ZMod p)
    (P : AIRConstraintPoly K M)
    (sel : Polynomial K)
    (w : Fin M → Polynomial K) :
    Polynomial K :=
  MvPolynomial.aeval
    (R := K) (σ := AIRConstraintVar M) (S₁ := Polynomial K)
    (fun v =>
      match v with
      | AIRConstraintVar.selector => sel
      | AIRConstraintVar.currentWitness i => w i
      | AIRConstraintVar.nextWitness i =>
          (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X))
    P

/-- Evaluation of the substituted constraint polynomial at a point recovers the
evaluator's point value: the constraint polynomial evaluated at the selector
and witness values. -/
lemma airSubstitutedConstraintPoly_eval
    (g : ZMod p)
    (P : AIRConstraintPoly K M)
    (sel : Polynomial K)
    (w : Fin M → Polynomial K)
    (x : K) :
    (airSubstitutedConstraintPoly (K := K) g P sel w).eval x =
      airConstraintPolyEval (K := K) P x
        (sel.eval x)
        (fun i => (w i).eval x)
        (fun i => (w i).eval (algebraMap (ZMod p) K g * x)) := by
  classical
  rw [airSubstitutedConstraintPoly, airConstraintPolyEval]
  -- `Polynomial.eval x` is `Polynomial.aeval x`, a `K`-algebra hom.
  have hcomp := MvPolynomial.comp_aeval_apply
    (R := K) (σ := AIRConstraintVar M) (S₁ := Polynomial K) (B := K)
    (φ := Polynomial.aeval x)
    (f := fun v =>
      match v with
      | AIRConstraintVar.selector => sel
      | AIRConstraintVar.currentWitness i => w i
      | AIRConstraintVar.nextWitness i =>
          (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X))
    P
  -- `Polynomial.eval x` of an `aeval` equals `aeval` of the pointwise evaluations.
  have heval : (MvPolynomial.aeval
      (R := K) (σ := AIRConstraintVar M) (S₁ := Polynomial K)
      (fun v =>
        match v with
        | AIRConstraintVar.selector => sel
        | AIRConstraintVar.currentWitness i => w i
        | AIRConstraintVar.nextWitness i =>
            (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X))
      P).eval x =
    (Polynomial.aeval x) (MvPolynomial.aeval
      (R := K) (σ := AIRConstraintVar M) (S₁ := Polynomial K)
      (fun v =>
        match v with
        | AIRConstraintVar.selector => sel
        | AIRConstraintVar.currentWitness i => w i
        | AIRConstraintVar.nextWitness i =>
            (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X))
      P) := by
    rfl
  rw [heval, hcomp]
  -- Pointwise: evaluating the substituted variables agrees with the claim.
  refine congrArg (fun φ => (MvPolynomial.aeval φ P : K)) ?_
  funext v
  cases v with
  | selector => simp [Polynomial.aeval_def]
  | currentWitness i => simp [Polynomial.aeval_def]
  | nextWitness i =>
      simp [Polynomial.aeval_def, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]

end ConstraintPolynomial

section OverallConstraint

variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
variable {M C : ℕ}

/-- The overall constraint polynomial for Protocol 3 (IOP for AIR using
DEEP-ALI), as a single-variable polynomial over `K`:

  `Σ_i λ^{i} · P_i(s_i(X), ŵ_1(X), ..., ŵ_M(X), ŵ_1(g·X), ..., ŵ_M(g·X))`.

The witness polynomials are base-field polynomials mapped into `K[X]`; the
selector polynomials are base-field selector polynomials likewise mapped. -/
def airOverallConstraintPoly
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (w : Fin M → Polynomial (ZMod p)) :
    Polynomial K :=
  ∑ i : Fin C,
    Polynomial.C (challenges.lambda ^ i.1) *
      airSubstitutedConstraintPoly (K := K) g (constraintPoly i)
        ((air.selector i).map (algebraMap (ZMod p) K))
        (fun j => (w j).map (algebraMap (ZMod p) K))

omit [DecidableEq K] in
/-- Evaluation of the overall constraint polynomial recovers the semantic
overall-constraint value `overallConstraintAt` when each evaluator is tied to
its constraint polynomial. -/
lemma airOverallConstraintPoly_eval
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (h_tied : ∀ i : Fin C,
      AIRConstraintEvaluatorTied (K := K) (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (x : K) :
    (airOverallConstraintPoly (K := K) air g challenges constraintPoly w).eval x =
      overallConstraintAt (K := K) air g challenges w x := by
  rw [airOverallConstraintPoly, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  rw [airSubstitutedConstraintPoly_eval]
  have hmap_eval : ∀ (f : Polynomial (ZMod p)) (y : K),
      (f.map (algebraMap (ZMod p) K)).eval y =
        f.eval₂ (algebraMap (ZMod p) K) y :=
    fun f y => Polynomial.eval_map (algebraMap (ZMod p) K) y
  have hsel : ((air.selector i).map (algebraMap (ZMod p) K)).eval x =
      selectorEval (K := K) air i x := hmap_eval _ _
  have hwit : (fun j => ((w j).map (algebraMap (ZMod p) K)).eval x) =
      witnessEvalAt (K := K) w x := funext fun j => hmap_eval _ _
  have hshift : (fun j => ((w j).map (algebraMap (ZMod p) K)).eval
        (algebraMap (ZMod p) K g * x)) =
      shiftedWitnessEvalAt (K := K) g w x := funext fun j => hmap_eval _ _
  rw [hsel, hwit, hshift]
  exact ((h_tied i).eval_eq x _ _ _).symm

/-- Every AIR constraint vanishes on the embedded trace domain. Satisfaction
is independent of the verifier's random batching challenge. -/
def airTraceSatisfiesOnH
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p))
    (H : Finset (ZMod p)) : Prop :=
  ∀ (i : Fin C) (x : embeddedTraceDomain (K := K) H),
    (air.constraint i).eval x.1 (selectorEval air i x.1)
      (witnessEvalAt w x.1) (shiftedWitnessEvalAt g w x.1) = 0

/-- Satisfaction implies vanishing of every verifier-chosen constraint batch.
The converse for one fixed challenge would allow cancellation. -/
lemma airOverallConstraintPoly_vanishes_onH
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (h_tied : ∀ i : Fin C,
      AIRConstraintEvaluatorTied (K := K) (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (H : Finset (ZMod p))
    (hw : airTraceSatisfiesOnH (K := K) air g w H) :
    ∀ x : embeddedTraceDomain (K := K) H,
      (airOverallConstraintPoly (K := K) air g challenges constraintPoly w).eval x.1 = 0 := by
  intro x
  rw [airOverallConstraintPoly_eval (K := K) air g challenges constraintPoly h_tied w x.1]
  unfold overallConstraintAt
  apply Finset.sum_eq_zero
  intro i _
  rw [hw i x, mul_zero]

end OverallConstraint

section QuotientIdentity

variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
variable {M C : ℕ}

omit [DecidableEq K] in
/-- A polynomial over a field that vanishes on a finite set is divisible by the
vanishing polynomial of that set. This is the polynomial form of "every root
contributes a linear factor", and is the engine behind the paper's
"satisfiability over `H` is equivalent to divisibility by `Z_H`". -/
lemma vanishingPoly_dvd_of_forall_eval_eq_zero
    {S : Finset K}
    (F : Polynomial K)
    (h : ∀ s ∈ S, F.eval s = 0) :
    vanishingPoly S ∣ F := by
  classical
  rw [vanishingPoly]
  apply Finset.prod_dvd_of_coprime
  · intro s₁ hs₁ s₂ hs₂ hne
    exact isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero_of_ne hne).isUnit)
  · intro s hs
    exact dvd_iff_isRoot.mpr (h s hs)

/-- The overall quotient witness derived from AIR satisfaction.

Each constraint vanishes on the trace domain, so every batched constraint
polynomial is divisible by the trace-domain vanishing polynomial. This witness
exposes the resulting quotient and its polynomial identity. -/
structure AIRDerivedQuotient
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (w : Fin M → Polynomial (ZMod p)) where
  /-- The quotient polynomial `q(X)`. -/
  quotient : Polynomial K
  /-- The proven quotient identity `Z_H * q = overallConstraint`, as an
      equality of polynomials over `K`. -/
  h_quotient_identity :
    vanishingPoly (embeddedTraceDomain (K := K) H) * quotient =
      airOverallConstraintPoly (K := K) air g challenges constraintPoly w

/-- Construct the derived quotient witness from AIR satisfaction: the overall
constraint vanishes on the embedded trace domain, hence is divisible by the
trace vanishing polynomial; the quotient is the derived quotient. -/
def AIRDerivedQuotient.ofSatisfaction
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (h_tied : ∀ i : Fin C,
      AIRConstraintEvaluatorTied (K := K) (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (h_satisfies : airTraceSatisfiesOnH (K := K) air g w H) :
    AIRDerivedQuotient (K := K) air H g challenges constraintPoly w where
  quotient :=
    airOverallConstraintPoly (K := K) air g challenges constraintPoly w /
      vanishingPoly (embeddedTraceDomain (K := K) H)
  h_quotient_identity := by
    have hne : vanishingPoly (embeddedTraceDomain (K := K) H) ≠ 0 :=
      vanishingPoly.monic.ne_zero
    apply EuclideanDomain.mul_div_cancel' hne
    apply vanishingPoly_dvd_of_forall_eval_eq_zero
    intro s hs
    exact airOverallConstraintPoly_vanishes_onH air g challenges constraintPoly
      h_tied w H h_satisfies ⟨s, hs⟩

/-- The pointwise quotient identity used throughout the semantics layer follows
from the derived quotient witness: for every ambient point `x`,
`overallConstraint(x) = Z_H(x) * q(x)`. This is no longer an assumption. -/
lemma AIRDerivedQuotient.overall_constraint_eq
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (h_tied : ∀ i : Fin C,
      AIRConstraintEvaluatorTied (K := K) (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (dq : AIRDerivedQuotient (K := K) air H g challenges constraintPoly w)
    (x : K) :
    overallConstraintAt (K := K) air g challenges w x =
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval x * dq.quotient.eval x := by
  rw [← airOverallConstraintPoly_eval (K := K) air g challenges constraintPoly
    h_tied w x, ← dq.h_quotient_identity, Polynomial.eval_mul]

/-- Construct the semantic witness from a derived quotient. Residue classes
of its coefficients supply the components and prove their decomposition. -/
def AIRQuotientWitness.ofDerivedQuotient
    {M C : ℕ}
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (h_tied : ∀ i : Fin C,
      AIRConstraintEvaluatorTied (K := K) (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (dq : AIRDerivedQuotient (K := K) air H g challenges constraintPoly w)
    (h_d_pos : 0 < air.reducedDegree) :
    AIRQuotientWitness (K := K) air H g w challenges where
  quotient := dq.quotient
  components := residueComponents air.reducedDegree dq.quotient
  h_overall_constraint :=
    fun x => AIRDerivedQuotient.overall_constraint_eq
      (K := K) air H g challenges constraintPoly h_tied w dq x
  h_decomposition := (residueComponents_decomposition air.reducedDegree h_d_pos dq.quotient).symm

/-- Compute both the AIR quotient and its FFT-style components from an
AIR-satisfying witness, without supplied quotient or decomposition identities. -/
def AIRQuotientWitness.ofSatisfaction
    {M C : ℕ} (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p)) (g : ZMod p) (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (hw : airTraceSatisfiesOnH air g w H) (h_d_pos : 0 < air.reducedDegree) :
    AIRQuotientWitness (K := K) air H g w challenges :=
  AIRQuotientWitness.ofDerivedQuotient air H g challenges constraintPoly h_tied w
    (AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied w hw) h_d_pos

end QuotientIdentity

section ConstraintDegreeBounds

variable {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {M : ℕ}

/-- The variable-assignment polynomials inside `airSubstitutedConstraintPoly`
each have natural degree at most a uniform witness budget `Bw`, given the
selector degree rule and the randomized-witness budget `deg ŵ_j ≤ Bw`. -/
lemma airSubstitutedConstraintPoly_var_natDegree_le
    (g : ZMod p)
    (sel : Polynomial K)
    (w : Fin M → Polynomial K)
    {Bsel Bw : ℕ}
    (h_sel : sel.natDegree ≤ Bsel)
    (h_w : ∀ j : Fin M, (w j).natDegree ≤ Bw)
    (h_budget : Bsel ≤ Bw) :
    ∀ v : AIRConstraintVar M,
      (match v with
        | AIRConstraintVar.selector => sel
        | AIRConstraintVar.currentWitness i => w i
        | AIRConstraintVar.nextWitness i =>
            (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X)
        : Polynomial K).natDegree ≤ Bw := by
  intro v
  cases v with
  | selector => exact h_sel.trans h_budget
  | currentWitness i => exact h_w i
  | nextWitness i =>
      have hshift : (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X).natDegree ≤ 1 := by
        calc (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X).natDegree
            ≤ (Polynomial.C (algebraMap (ZMod p) K g)).natDegree +
              Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X.le
          _ = 1 := zero_add 1
      calc ((w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X)).natDegree
          ≤ (w i).natDegree *
            (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (w i).natDegree * 1 := Nat.mul_le_mul_left _ hshift
        _ = (w i).natDegree := mul_one _
        _ ≤ Bw := h_w i

/-- The substitution of bounded-degree variable polynomials into one monomial
has natural degree at most the monomial degree times the variable budget. -/
lemma airSubstitutedConstraintPoly_monomial_natDegree_le
    (g : ZMod p)
    (sel : Polynomial K)
    (w : Fin M → Polynomial K)
    {Bsel Bw : ℕ}
    (h_sel : sel.natDegree ≤ Bsel)
    (h_w : ∀ j : Fin M, (w j).natDegree ≤ Bw)
    (h_budget : Bsel ≤ Bw)
    (m : AIRConstraintVar M →₀ ℕ)
    (c : K) :
    (MvPolynomial.aeval
        (R := K) (σ := AIRConstraintVar M) (S₁ := Polynomial K)
        (fun v =>
          match v with
          | AIRConstraintVar.selector => sel
          | AIRConstraintVar.currentWitness i => w i
          | AIRConstraintVar.nextWitness i =>
              (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X))
        (MvPolynomial.monomial m c)).natDegree ≤ (m.sum fun _ e => e) * Bw := by
  classical
  have hvar := airSubstitutedConstraintPoly_var_natDegree_le
    (K := K) g sel w h_sel h_w h_budget
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
  apply le_trans Polynomial.natDegree_mul_le
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  -- `aeval` of `m.prod (fun n e => X n ^ e)` is the product of substituted powers.
  rw [map_finsuppProd]
  simp only [map_pow, MvPolynomial.aeval_X]
  rw [Finsupp.prod]
  apply le_trans (Polynomial.natDegree_prod_le m.support _)
  apply le_trans (Finset.sum_le_sum fun n _ => Polynomial.natDegree_pow_le)
  calc ∑ n ∈ m.support, m n * (match n with
          | AIRConstraintVar.selector => sel
          | AIRConstraintVar.currentWitness i => w i
          | AIRConstraintVar.nextWitness i =>
              (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X)
            : Polynomial K).natDegree
      ≤ ∑ n ∈ m.support, m n * Bw :=
        Finset.sum_le_sum fun n _ => Nat.mul_le_mul_left _ (hvar n)
    _ = (∑ n ∈ m.support, m n) * Bw := (Finset.sum_mul _ _ _).symm
    _ = (m.sum fun _ e => e) * Bw := by rw [Finsupp.sum]

/-- The substituted constraint polynomial has natural degree at most the
constraint polynomial's total degree times the variable budget. This is the
single-constraint form of the paper's degree accounting behind Protocol 3
(IOP for AIR using DEEP-ALI). -/
lemma airSubstitutedConstraintPoly_natDegree_le
    (g : ZMod p)
    (P : AIRConstraintPoly K M)
    (sel : Polynomial K)
    (w : Fin M → Polynomial K)
    {Bsel Bw : ℕ}
    (h_sel : sel.natDegree ≤ Bsel)
    (h_w : ∀ j : Fin M, (w j).natDegree ≤ Bw)
    (h_budget : Bsel ≤ Bw) :
    (airSubstitutedConstraintPoly (K := K) g P sel w).natDegree ≤
      P.totalDegree * Bw := by
  classical
  rw [airSubstitutedConstraintPoly]
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  apply le_trans (Polynomial.natDegree_sum_le _ _)
  apply (Finset.fold_max_le _).mpr
  refine ⟨Nat.zero_le _, ?_⟩
  intro m hm
  rw [Function.comp_apply]
  apply le_trans (airSubstitutedConstraintPoly_monomial_natDegree_le
    (K := K) g sel w h_sel h_w h_budget m (P.coeff m))
  exact Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hm)

end ConstraintDegreeBounds

section OverallConstraintDegreeBound

variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
variable {M C : ℕ}

/-- The embedded trace-domain vanishing polynomial has natural degree `|H|`. -/
lemma embeddedTraceDomain_vanishingPoly_natDegree
    (H : Finset (ZMod p)) :
    (vanishingPoly (embeddedTraceDomain (K := K) H)).natDegree =
      (embeddedTraceDomain (K := K) H).card := by
  have hmonic := vanishingPoly.monic (S := embeddedTraceDomain (K := K) H)
  have hne : vanishingPoly (embeddedTraceDomain (K := K) H) ≠ 0 := hmonic.ne_zero
  have hdeg := vanishingPoly.degree_eq_card (S := embeddedTraceDomain (K := K) H)
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact WithBot.coe_eq_coe.mp hdeg

omit [DecidableEq K] in
/-- The overall constraint polynomial of Protocol 3 (IOP for AIR using
DEEP-ALI) has natural degree at most `d_air · Bw` when every constraint
polynomial satisfies the total-degree rule `total_degree ≤ d_air` and the
selectors and randomized witnesses obey the budgets `deg s_i ≤ Bsel ≤ Bw` and
`deg ŵ_j ≤ Bw`. This is the constraint-degree rule check of the paper. -/
lemma airOverallConstraintPoly_natDegree_le
    (air : AIRConstraintSystem p K M C)
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (w : Fin M → Polynomial (ZMod p))
    {d_air Bsel Bw : ℕ}
    (h_rules : ∀ i : Fin C,
      (constraintPoly i).totalDegree ≤ d_air)
    (h_sel : ∀ i : Fin C, (air.selector i).natDegree ≤ Bsel)
    (h_w : ∀ j : Fin M, (w j).natDegree ≤ Bw)
    (h_budget : Bsel ≤ Bw) :
    (airOverallConstraintPoly (K := K) air g challenges constraintPoly w).natDegree ≤
      d_air * Bw := by
  classical
  rw [airOverallConstraintPoly]
  apply le_trans (Polynomial.natDegree_sum_le _ _)
  apply (Finset.fold_max_le _).mpr
  refine ⟨Nat.zero_le _, ?_⟩
  intro i _
  rw [Function.comp_apply]
  apply le_trans Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_C, zero_add]
  apply le_trans (airSubstitutedConstraintPoly_natDegree_le (K := K) g
    (constraintPoly i)
    ((air.selector i).map (algebraMap (ZMod p) K))
    (fun j => (w j).map (algebraMap (ZMod p) K))
    ?hselmap ?hwmap h_budget)
  · exact Nat.mul_le_mul_right _ (h_rules i)
  case hselmap =>
    rw [Polynomial.natDegree_map (algebraMap (ZMod p) K)]
    exact h_sel i
  case hwmap =>
    intro j
    rw [Polynomial.natDegree_map (algebraMap (ZMod p) K)]
    exact h_w j

/-- The derived quotient has the paper's Protocol 3 (IOP for AIR using
DEEP-ALI) quotient-degree budget: from `Z_H · q = overallConstraint` with
`deg Z_H = |H|` it follows that

  `deg q ≤ d_air · Bw - |H|`,

so with `Bsel ≤ Bw = |H| + hdeg - 1` the quotient degree is at most
`d_air · (|H| + hdeg - 1) - |H|`. -/
lemma AIRDerivedQuotient.quotient_natDegree_le
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (w : Fin M → Polynomial (ZMod p))
    {d_air Bsel Bw : ℕ}
    (h_rules : ∀ i : Fin C,
      (constraintPoly i).totalDegree ≤ d_air)
    (h_sel : ∀ i : Fin C, (air.selector i).natDegree ≤ Bsel)
    (h_w : ∀ j : Fin M, (w j).natDegree ≤ Bw)
    (h_budget : Bsel ≤ Bw)
    (dq : AIRDerivedQuotient (K := K) air H g challenges constraintPoly w) :
    dq.quotient.natDegree ≤ d_air * Bw - H.card := by
  classical
  have hbound := airOverallConstraintPoly_natDegree_le
    (K := K) air g challenges constraintPoly w h_rules h_sel h_w h_budget
  have hZdeg := embeddedTraceDomain_vanishingPoly_natDegree (K := K) H
  have hcard : (embeddedTraceDomain (K := K) H).card = H.card :=
    Finset.card_image_of_injective _ (RingHom.injective (algebraMap (ZMod p) K))
  set F := airOverallConstraintPoly (K := K) air g challenges constraintPoly w
  set Z := vanishingPoly (embeddedTraceDomain (K := K) H)
  have h_id : Z * dq.quotient = F := dq.h_quotient_identity
  by_cases hF : F = 0
  · have hq : dq.quotient = 0 := by
      have hZne : Z ≠ 0 := vanishingPoly.monic.ne_zero
      exact (mul_eq_zero.mp (h_id.trans hF)).resolve_left hZne
    rw [hq, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have hZne : Z ≠ 0 := vanishingPoly.monic.ne_zero
    have hqne : dq.quotient ≠ 0 := by
      intro hq0
      exact hF (by rw [← h_id, hq0, mul_zero])
    have hmul := congrArg Polynomial.natDegree h_id
    rw [Polynomial.natDegree_mul hZne hqne, hZdeg, hcard] at hmul
    have hFdeg : F.natDegree ≤ d_air * Bw := hbound
    omega

/-- The paper's Protocol 3 (IOP for AIR using DEEP-ALI) quotient-degree bound
in its stated form: with `d_air = d + 1` (so `d` is the reduced degree) and the
randomized-witness budget `deg ŵ_j < |H| + hdeg` with `1 ≤ hdeg`, the quotient
satisfies

  `deg q < d · |H| + (d + 1) · hdeg`,

matching the budget `q ∈ F[X]^{< d·|H| + (d+1)·h}` of the paper. -/
lemma AIRDerivedQuotient.quotient_degree_lt_paper_budget
    (air : AIRConstraintSystem p K M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (challenges : AIRChallenges K)
    (constraintPoly : Fin C → AIRConstraintPoly K M)
    (w : Fin M → Polynomial (ZMod p))
    (hdeg : ℕ)
    {d : ℕ}
    (h_rules : ∀ i : Fin C,
      (constraintPoly i).totalDegree ≤ d + 1)
    (h_sel : ∀ i : Fin C, (air.selector i).natDegree ≤ H.card - 1)
    (h_w : ∀ j : Fin M, (w j).natDegree < H.card + hdeg)
    (h_hdeg : 1 ≤ hdeg)
    (dq : AIRDerivedQuotient (K := K) air H g challenges constraintPoly w) :
    dq.quotient.natDegree < d * H.card + (d + 1) * hdeg := by
  classical
  have h_w' : ∀ j : Fin M, (w j).natDegree ≤ H.card + hdeg - 1 :=
    fun j => Nat.le_sub_one_of_lt (h_w j)
  have h_budget : H.card - 1 ≤ H.card + hdeg - 1 :=
    Nat.sub_le_sub_right (Nat.le_add_right _ _) 1
  have hFbound := airOverallConstraintPoly_natDegree_le
    (K := K) air g challenges constraintPoly w h_rules h_sel h_w' h_budget
  -- Key expansion: `(d+1)·(|H|+h-1) + 1 ≤ d·|H| + (d+1)·h + |H|` for `h ≥ 1`.
  have hexp : (d + 1) * (H.card + hdeg - 1) + 1 ≤
      d * H.card + (d + 1) * hdeg + H.card := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show hdeg ≠ 0 by omega)
    have hsub : H.card + k.succ - 1 = H.card + k := by omega
    rw [hsub, Nat.succ_eq_add_one]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega
  set F := airOverallConstraintPoly (K := K) air g challenges constraintPoly w
  set Z := vanishingPoly (embeddedTraceDomain (K := K) H)
  have h_id : Z * dq.quotient = F := dq.h_quotient_identity
  by_cases hF : F = 0
  · have hq0 : dq.quotient = 0 :=
      (mul_eq_zero.mp (h_id.trans hF)).resolve_left vanishingPoly.monic.ne_zero
    rw [hq0, Polynomial.natDegree_zero]
    have h1 : 1 ≤ (d + 1) * hdeg :=
      calc 1 = 1 * 1 := (Nat.one_mul 1).symm
        _ ≤ (d + 1) * hdeg :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le d)) h_hdeg
    omega
  · have hZne : Z ≠ 0 := vanishingPoly.monic.ne_zero
    have hqne : dq.quotient ≠ 0 := by
      intro hq0
      exact hF (by rw [← h_id, hq0, mul_zero])
    have hZdeg := embeddedTraceDomain_vanishingPoly_natDegree (K := K) H
    have hcard : (embeddedTraceDomain (K := K) H).card = H.card :=
      Finset.card_image_of_injective _ (RingHom.injective (algebraMap (ZMod p) K))
    have hmul := congrArg Polynomial.natDegree h_id
    rw [Polynomial.natDegree_mul hZne hqne, hZdeg, hcard] at hmul
    -- `H.card + deg q = deg F ≤ (d+1)·(|H|+h-1)`; combine with the expansion.
    omega

end OverallConstraintDegreeBound

section SelectorDegreeRules

/-- The paper's selector polynomial for a constraint is the indicator of the
constraint's enforcement domain (a coset of a subgroup of the trace domain).
Represent it as the Lagrange interpolant of a `0`/`1` indicator function over
the trace domain. This gives the two ingredients Protocol 3 (IOP for AIR using
DEEP-ALI) relies on:

* the degree rule `deg s_i ≤ |H| - 1` (`selector_indicator_natDegree_le`), and
* the indicator property `s_i(x) = 1` exactly on the enforcement domain
  (`selector_indicator_eval`). -/
def airSelectorIndicator
    (H : Finset (ZMod p))
    (enforced : ZMod p → Prop) [DecidablePred enforced] :
    Polynomial (ZMod p) :=
  Lagrange.interpolate H (fun x => x)
    (fun x => if enforced x then (1 : ZMod p) else 0)

/-- The selector obtained as a Lagrange indicator satisfies the paper's degree
rule `deg s ≤ |H| - 1`. -/
lemma airSelectorIndicator_natDegree_le
    (H : Finset (ZMod p))
    (enforced : ZMod p → Prop) [DecidablePred enforced] :
    (airSelectorIndicator H enforced).natDegree ≤ H.card - 1 := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp [airSelectorIndicator]
  · have hinj : Set.InjOn (fun x : ZMod p => x) H := fun _ _ _ _ h => h
    have hdeg := Lagrange.degree_interpolate_lt
      (s := H) (v := fun x : ZMod p => x)
      (r := fun x => if enforced x then (1 : ZMod p) else 0) hinj
    rcases eq_or_ne (airSelectorIndicator H enforced) 0 with h0 | h0
    · rw [h0, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have hnz : airSelectorIndicator H enforced ≠ 0 := h0
      unfold airSelectorIndicator at hdeg hnz ⊢
      rw [Polynomial.degree_eq_natDegree hnz] at hdeg
      exact Nat.le_pred_of_lt (WithBot.coe_lt_coe.mp hdeg)

/-- The Lagrange indicator evaluates to `1` on enforced trace points and `0`
elsewhere in the trace domain. -/
lemma airSelectorIndicator_eval
    (H : Finset (ZMod p))
    (enforced : ZMod p → Prop) [DecidablePred enforced]
    {x : ZMod p} (hx : x ∈ H) :
    (airSelectorIndicator H enforced).eval x =
      if enforced x then (1 : ZMod p) else 0 := by
  classical
  exact Lagrange.eval_interpolate_at_node
    (s := H) (v := fun x : ZMod p => x)
    (r := fun x => if enforced x then (1 : ZMod p) else 0)
    (fun _ _ _ _ h => h) hx

/-- A selector that is the Lagrange indicator of an enforced subset satisfies
the selector degree rule of Protocol 3 (IOP for AIR using DEEP-ALI). -/
lemma airSelectorDegreeRules_of_indicator
    (H : Finset (ZMod p))
    (enforced : ZMod p → Prop) [DecidablePred enforced] :
    AIRSelectorDegreeRules (airSelectorIndicator H enforced) H.card :=
  ⟨airSelectorIndicator_natDegree_le H enforced⟩

end SelectorDegreeRules

end ZkStarks
