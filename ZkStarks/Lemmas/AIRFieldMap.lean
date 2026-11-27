module
public import ZkStarks.Lemmas.AIRSatisfaction
public section
@[expose] section

noncomputable section
open scoped BigOperators Classical
open Polynomial

namespace ZkStarks

variable {p : ℕ} [Fact p.Prime]
variable {F K : Type*} [Field F] [Field K]
variable [Algebra (ZMod p) F] [Algebra (ZMod p) K] [Algebra F K]
variable {M C : ℕ}

/-- Extend the constraint polynomials to an analysis field. The selectors and
reduced degree stay those of the protocol-field AIR. -/
def mappedAIR
    (air : AIRConstraintSystem p F M C) (P : Fin C → AIRConstraintPoly F M) :
    AIRConstraintSystem p K M C where
  selector := air.selector
  constraint i := ⟨airConstraintPolyEval ((P i).map (algebraMap F K))⟩
  reducedDegree := air.reducedDegree

lemma mappedAIR_constraint_tied
    (air : AIRConstraintSystem p F M C) (P : Fin C → AIRConstraintPoly F M) (i : Fin C) :
    AIRConstraintEvaluatorTied ((mappedAIR (K := K) air P).constraint i)
      ((P i).map (algebraMap F K)) := ⟨fun _ _ _ _ => rfl⟩

variable [IsScalarTower (ZMod p) F K]

/-- AIR substitution commutes with mapping polynomial coefficients to the
analysis field, including the base-field trace shift. -/
lemma airSubstitutedConstraintPoly_map
    (g : ZMod p) (P : AIRConstraintPoly F M) (sel : Polynomial F)
    (w : Fin M → Polynomial F) :
    (airSubstitutedConstraintPoly g P sel w).map (algebraMap F K) =
      airSubstitutedConstraintPoly g (P.map (algebraMap F K))
        (sel.map (algebraMap F K)) (fun i => (w i).map (algebraMap F K)) := by
  let varsF : AIRConstraintVar M → Polynomial F := fun v => match v with
    | .selector => sel
    | .currentWitness i => w i
    | .nextWitness i => (w i).comp (Polynomial.C (algebraMap (ZMod p) F g) * Polynomial.X)
  let varsK : AIRConstraintVar M → Polynomial K := fun v => match v with
    | .selector => sel.map (algebraMap F K)
    | .currentWitness i => (w i).map (algebraMap F K)
    | .nextWitness i => (w i).map (algebraMap F K) |>.comp
        (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X)
  change (Polynomial.mapRingHom (algebraMap F K)) (MvPolynomial.aeval varsF P) =
    MvPolynomial.aeval varsK (P.map (algebraMap F K))
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  apply MvPolynomial.eval₂Hom_congr
  · ext a
    simp
  · funext v
    cases v <;> simp [varsF, varsK, Polynomial.map_comp,
      IsScalarTower.algebraMap_apply (ZMod p) F K]
  · rfl

section Trace

variable [DecidableEq F] [DecidableEq K]

omit [DecidableEq F] [DecidableEq K] in
lemma airOverallConstraintPoly_map
    (air : AIRConstraintSystem p F M C) (g : ZMod p) (challenges : AIRChallenges F)
    (P : Fin C → AIRConstraintPoly F M) (w : Fin M → Polynomial (ZMod p)) :
    (airOverallConstraintPoly air g challenges P w).map (algebraMap F K) =
      airOverallConstraintPoly (mappedAIR (K := K) air P) g
        ⟨algebraMap F K challenges.lambda⟩ (fun i => (P i).map (algebraMap F K)) w := by
  simp only [airOverallConstraintPoly, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, map_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [airSubstitutedConstraintPoly_map]
  congr 2
  · simp only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq (ZMod p) F K, mappedAIR]
  · funext j
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq (ZMod p) F K]

lemma embeddedTraceDomain_vanishingPoly_map (H : Finset (ZMod p)) :
    (vanishingPoly (embeddedTraceDomain (K := F) H)).map (algebraMap F K) =
      vanishingPoly (embeddedTraceDomain (K := K) H) := by
  classical
  simp only [vanishingPoly, embeddedTraceDomain, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [Finset.prod_image (by intro a _ b _ h; exact (RingHom.injective (algebraMap (ZMod p) F)) h),
    Finset.prod_image (by intro a _ b _ h; exact (RingHom.injective (algebraMap (ZMod p) K)) h)]
  apply Finset.prod_congr rfl
  intro a _
  change Polynomial.X - Polynomial.C (algebraMap F K (algebraMap (ZMod p) F a)) =
    Polynomial.X - Polynomial.C (algebraMap (ZMod p) K a)
  rw [IsScalarTower.algebraMap_apply (ZMod p) F K a]

/-- Map a computed protocol-field quotient and its residue components into
the analysis field. The polynomial quotient identity is essential here;
pointwise equality over the finite protocol field would not suffice. -/
def AIRQuotientWitness.mapDerived
    (air : AIRConstraintSystem p F M C) (H : Finset (ZMod p)) (g : ZMod p)
    (challenges : AIRChallenges F) (P : Fin C → AIRConstraintPoly F M)
    (w : Fin M → Polynomial (ZMod p))
    (dq : AIRDerivedQuotient air H g challenges P w) (hd : 0 < air.reducedDegree) :
    AIRQuotientWitness (mappedAIR (K := K) air P) H g w ⟨algebraMap F K challenges.lambda⟩ where
  quotient := dq.quotient.map (algebraMap F K)
  components i := (residueComponents air.reducedDegree dq.quotient i).map (algebraMap F K)
  h_overall_constraint x := by
    rw [← airOverallConstraintPoly_eval (mappedAIR (K := K) air P) g
      ⟨algebraMap F K challenges.lambda⟩ (fun i => (P i).map (algebraMap F K))
      (mappedAIR_constraint_tied air P) w x]
    have h := congrArg (Polynomial.map (algebraMap F K)) dq.h_quotient_identity
    rw [Polynomial.map_mul, embeddedTraceDomain_vanishingPoly_map,
      airOverallConstraintPoly_map] at h
    rw [← h, Polynomial.eval_mul]
  h_decomposition := by
    change dq.quotient.map (algebraMap F K) =
      ∑ j : Fin air.reducedDegree, Polynomial.X ^ j.val *
        ((residueComponents air.reducedDegree dq.quotient j).map (algebraMap F K)).comp
          (Polynomial.X ^ air.reducedDegree)
    conv_lhs => rw [← residueComponents_decomposition air.reducedDegree hd dq.quotient]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_comp]

end Trace

/-- A total decoder for analysis-field values. On actual protocol-field
values, injectivity proves that it recovers the original value. -/
def protocolFieldDecoder (F K : Type*) [Field F] [Field K] [Algebra F K] : K → F :=
  Function.invFun (algebraMap F K)

lemma protocolFieldDecoder_algebraMap (x : F) :
    protocolFieldDecoder F K (algebraMap F K x) = x :=
  Function.leftInverse_invFun (RingHom.injective (algebraMap F K)) x

end ZkStarks
