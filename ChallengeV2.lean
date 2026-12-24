module
public import Mathlib
public section
@[expose] section

/-! # V2 challenge for Adding Zero-Knowledge to Small-Field STARKs

The challenge and the library elaborate separately. Each target has the same
qualified name on both sides. All sampling laws and public hypotheses are
specified here over Mathlib.
-/

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory

namespace ZkStarks

noncomputable instance boundedPolynomialFintype {F : Type*} [Semiring F] [Fintype F] (h : ℕ) :
    Fintype (Polynomial.degreeLT F h) :=
  Fintype.ofEquiv (Fin h → F) (Polynomial.degreeLTEquiv F h).toEquiv.symm

def vanishingPoly {F : Type*} [Field F] (S : Finset F) : Polynomial F :=
  S.prod (fun s => (X - C s))

section
variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

def galoisOrbit (Q : Finset (GaloisField p e)) : Finset (GaloisField p e) :=
  Q.biUnion (fun x => (Finset.range e).image (fun i => x ^ (p ^ i)))

instance instFintypeGaloisField_zkStarks : Fintype (GaloisField p e) :=
  Fintype.ofFinite (GaloisField p e)

noncomputable instance instLinearOrderGaloisField_zkStarks : LinearOrder (GaloisField p e) :=
  letI := Fintype.equivFin (GaloisField p e)
  LinearOrder.lift' (Fintype.equivFin (GaloisField p e)).toEmbedding
    (Fintype.equivFin (GaloisField p e)).injective

/-! ## Lemma 1. Uniformity on the attainable range and joint witness independence -/

namespace Prob

def PolynomialsDegreeLt (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
  { poly : Polynomial (ZMod p) // poly.degree < h }

def PolynomialsDegreeLt.equivDegreeLT {p : ℕ} [Fact p.Prime] {h : ℕ} :
    PolynomialsDegreeLt p h ≃ Polynomial.degreeLT (ZMod p) h where
  toFun q := ⟨q.val, Polynomial.mem_degreeLT.mpr q.property⟩
  invFun q := ⟨q.val, Polynomial.mem_degreeLT.mp q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def PolynomialsDegreeLt.equivFun {p : ℕ} [Fact p.Prime] {h : ℕ} :
    PolynomialsDegreeLt p h ≃ (Fin h → ZMod p) :=
  PolynomialsDegreeLt.equivDegreeLT.trans (Polynomial.degreeLTEquiv (ZMod p) h).toEquiv

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : Fintype (PolynomialsDegreeLt p h) :=
  Fintype.ofEquiv (Fin h → ZMod p) (PolynomialsDegreeLt.equivFun).symm

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : Nonempty (PolynomialsDegreeLt p h) :=
  ⟨⟨0, by simp⟩⟩

instance {h : ℕ} : MeasurableSpace (PolynomialsDegreeLt p h) := ⊤

instance {p : ℕ} [Fact p.Prime] {h : ℕ} : DiscreteMeasurableSpace (PolynomialsDegreeLt p h) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

def uniformPolynomialCountingMeasure
    (p : ℕ) [Fact p.Prime] (h : ℕ) [MeasurableSpace (PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)] : Measure (PolynomialsDegreeLt p h) :=
  Measure.count

def galoisClosure {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) := galoisOrbit Q

def EvaluationSpace (Q : Finset (GaloisField p e)) := galoisClosure Q → GaloisField p e

instance {Q : Finset (GaloisField p e)} : MeasurableSpace (EvaluationSpace Q) := ⊤

instance {Q : Finset (GaloisField p e)} : DiscreteMeasurableSpace (EvaluationSpace Q) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

def evaluationFun (Q : Finset (GaloisField p e)) : Polynomial (ZMod p) → EvaluationSpace Q :=
  fun r q => r.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q

def restrictedEvaluationMap (Q : Finset (GaloisField p e)) (h : ℕ) :
    PolynomialsDegreeLt p h → EvaluationSpace Q :=
  fun r => evaluationFun Q r.val

def EvaluationRange (Q : Finset (GaloisField p e)) (h : ℕ) : Type :=
  Set.range (restrictedEvaluationMap Q h)

instance {Q : Finset (GaloisField p e)} {h : ℕ} : Fintype (EvaluationRange Q h) :=
  inferInstanceAs (Fintype (Set.range (restrictedEvaluationMap Q h)))

instance {Q : Finset (GaloisField p e)} {h : ℕ} : MeasurableSpace (EvaluationRange Q h) := ⊤

instance {Q : Finset (GaloisField p e)} {h : ℕ} : DiscreteMeasurableSpace (EvaluationRange Q h) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

def EvaluationRange.inclusion (Q : Finset (GaloisField p e)) (h : ℕ) :
    EvaluationRange Q h → EvaluationSpace Q := fun y => y.1

-- The library elaborates the three normalizations in separate modules.
-- Name their scalar tower proofs explicitly to preserve the same dependencies.
set_option linter.auxLemma false in
local instance (priority := high) evaluationProbabilityMeasure._proof_1 :
    @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ Algebra.toSMul instSMulOfMul Algebra.toSMul := IsScalarTower.right

def uniformEvaluationRangeProbabilityMeasure (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (EvaluationRange Q h)]
    [DiscreteMeasurableSpace (EvaluationRange Q h)] : Measure (EvaluationRange Q h) :=
  ((Fintype.card (EvaluationRange Q h) : ENNReal)⁻¹) • Measure.count

/-- Mask the witness by adding a random multiple of the trace vanishing polynomial. -/
def randomizedWitnessEval {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p)) (w r : Polynomial (ZMod p))
    (q : GaloisField p e) : GaloisField p e :=
  let v_H := vanishingPoly H
  let w_eval := w.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q
  let v_H_eval := v_H.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q
  let r_eval := r.eval₂ (algebraMap (ZMod p) (GaloisField p e)) q
  w_eval + v_H_eval * r_eval

def randomizedWitnessEvaluationFun (H : Finset (ZMod p)) (w : Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) : Polynomial (ZMod p) → EvaluationSpace Q :=
  fun r q => randomizedWitnessEval H w r q

def randomizedWitnessEvaluationProbabilityMeasure (H : Finset (ZMod p))
    (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)] [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] : Measure (EvaluationSpace Q) :=
  Measure.map (fun r : PolynomialsDegreeLt p h => randomizedWitnessEvaluationFun H w Q r.val)
    (((Fintype.card (PolynomialsDegreeLt p h) : ENNReal)⁻¹) • Measure.count)

end Prob

open Prob

structure QuerySet' (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (H : Finset (ZMod p)) (h : ℕ) (n_F n_D : ℕ) where
  Q_F : Finset (GaloisField p e)
  Q_D : Finset (ZMod p)
  h_Q_F_card : Q_F.card ≤ n_F
  h_Q_D_card : Q_D.card ≤ n_D
  h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ H.image (algebraMap (ZMod p) (GaloisField p e))
  h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H

def toyWitnessQuerySet
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
    (qs : QuerySet' p e H hdeg n_F n_D) : Finset (GaloisField p e) :=
  qs.Q_F ∪ qs.Q_D.image (algebraMap (ZMod p) (GaloisField p e))

section
variable {M : ℕ}

def JointEvaluationSpace
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q : Finset (GaloisField p e)) (M : ℕ) : Type :=
  Fin M → EvaluationSpace Q

instance
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] {Q : Finset (GaloisField p e)} {M : ℕ}
    [MeasurableSpace (EvaluationSpace Q)] : MeasurableSpace (JointEvaluationSpace p e Q M) :=
  inferInstanceAs (MeasurableSpace (Fin M → EvaluationSpace Q))

def jointRandomizedWitnessEvaluationFun
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p))
    (Q : Finset (GaloisField p e)) :
    (Fin M → PolynomialsDegreeLt p h) → JointEvaluationSpace p e Q M :=
  fun r i => randomizedWitnessEvaluationFun H (w i) Q (r i).val

def jointRandomizedWitnessEvaluationCountingMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)] [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] : Measure (JointEvaluationSpace p e Q M) :=
  Measure.map (jointRandomizedWitnessEvaluationFun (h := h) H w Q)
    (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h))

set_option linter.auxLemma false in
local instance (priority := high) jointRandomizedWitnessEvaluationProbabilityMeasure._proof_1 :
    @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ Algebra.toSMul instSMulOfMul Algebra.toSMul := IsScalarTower.right

def jointRandomizedWitnessEvaluationProbabilityMeasure
    {p : ℕ} [Fact p.Prime] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
    (w : Fin M → Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
    [MeasurableSpace (PolynomialsDegreeLt p h)] [DiscreteMeasurableSpace (PolynomialsDegreeLt p h)]
    [MeasurableSpace (EvaluationSpace Q)]
    [DiscreteMeasurableSpace (EvaluationSpace Q)] : Measure (JointEvaluationSpace p e Q M) :=
  let card := Fintype.card (Fin M → PolynomialsDegreeLt p h)
  ((card : ENNReal)⁻¹) • jointRandomizedWitnessEvaluationCountingMeasure H w Q h

end

/-- Lemma 1 for the mixed query set. Base-field FRI queries cost one mask
degree each; extension-field DEEP queries cost at most the extension degree.
Every column is uniform on the evaluation image, and the joint law is
independent of the entire witness family. -/
theorem lemma1_extension_field_evaluation
    {H : Finset (ZMod p)} {h M n_F n_D : ℕ}
    (qs : QuerySet' p e H h n_F n_D) (hbudget : e * n_F + n_D ≤ h)
    (w w' : Fin M → Polynomial (ZMod p)) :
    (∀ i, randomizedWitnessEvaluationProbabilityMeasure H (w i) (toyWitnessQuerySet qs) h =
      Measure.map (EvaluationRange.inclusion (toyWitnessQuerySet qs) h)
        (uniformEvaluationRangeProbabilityMeasure (toyWitnessQuerySet qs) h)) ∧
    jointRandomizedWitnessEvaluationProbabilityMeasure H w (toyWitnessQuerySet qs) h =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w' (toyWitnessQuerySet qs) h := by
  sorry

/-! ## Lemma 2. The joint law of the mask openings and the masked batch -/

section
variable {H : Finset (ZMod p)} {hdeg : ℕ}

structure MaskBatchTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_D : Finset (ZMod p)) where
  /-- The mask values `R(z)` for `z ∈ Q_D`, embedded in the extension field. -/
  mask_evals : Q_D → GaloisField p e
  /-- The batched polynomial `h(X)`. -/
  batch_poly : Polynomial (GaloisField p e)

noncomputable instance maskBatchTranscriptMeasurableSpace
    {Q_D : Finset (ZMod p)} : MeasurableSpace (MaskBatchTranscript p e Q_D) :=
  ⊤

abbrev ExtensionMaskPolynomialSource
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (N : ℕ) : Type :=
  Polynomial.degreeLT (GaloisField p e) N

instance extensionMaskPolynomialSourceMeasurableSpace
    {N : ℕ} : MeasurableSpace (ExtensionMaskPolynomialSource p e N) :=
  ⊤

def extensionMaskPolynomialSourceProbabilityMeasure
    (N : ℕ) : Measure (ExtensionMaskPolynomialSource p e N) :=
  (Fintype.card (ExtensionMaskPolynomialSource p e N) : ENNReal)⁻¹ • Measure.count

def paperMaskBatchTranscriptMap
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) → MaskBatchTranscript p e Q_D :=
  fun R =>
    { mask_evals := fun z => R.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1)
      batch_poly := R.val + batchPart }

def paperMaskBatchTranscriptProbabilityMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) : Measure (MaskBatchTranscript p e Q_D) :=
  Measure.map
    (paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart)
    (extensionMaskPolynomialSourceProbabilityMeasure
      (p := p) (e := e) (H.card + hdeg - 1))

section
variable {F I : Type*} [Field F] [Fintype I] {m : ℕ}

def protocol2FamilyQuotient (f : Polynomial F) (z : F) : Polynomial F :=
  f /ₘ (Polynomial.X - Polynomial.C z)

/-- Each batch claim selects its own oracle and evaluation point. A fixed
enumeration assigns distinct batching powers, starting at one. -/
def protocol2ClaimBatch (lambda : F) (family : I → Fin m) (points : I → F)
    (polynomials : Fin m → Polynomial F) : Polynomial F :=
  ∑ j, lambda ^ ((Fintype.equivFin I j).val + 1) •
    protocol2FamilyQuotient (polynomials (family j)) (points j)

/-- Interpolate each oracle on its own required query set. Shifted witness
claims and powered FFT claims need not belong to every oracle's domain. -/
def protocol2ClaimSurrogates (Q : Fin m → Finset F)
    (values : (i : Fin m) → Q i → F) (i : Fin m) : Polynomial F :=
  Lagrange.interpolate (Finset.univ : Finset (Q i)) Subtype.val (values i)

end

end
end

section
variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type*} [Fintype I]

/-- Lemma 2 for the full batch with claim-specific oracle indices and points. -/
theorem protocol2ClaimMaskLaw_eq
    (Q_D : Finset (ZMod p)) (lambda : GaloisField p e)
    (family : I → Fin m) (points : I → GaloisField p e)
    (polynomials polynomials' : Fin m → Polynomial (GaloisField p e))
    (hdegree : ∀ i, (polynomials i).degree < H.card + hdeg)
    (hdegree' : ∀ i, (polynomials' i).degree < H.card + hdeg)
    (hsafe : ∀ (x : Q_D) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points j)
    (hdeep : ∀ j, (polynomials (family j)).eval (points j) =
      (polynomials' (family j)).eval (points j))
    (hfri : ∀ i (x : Q_D),
      (polynomials i).eval (algebraMap (ZMod p) (GaloisField p e) x.val) =
        (polynomials' i).eval (algebraMap (ZMod p) (GaloisField p e) x.val)) :
    paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
        (protocol2ClaimBatch lambda family points polynomials) =
      paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
        (protocol2ClaimBatch lambda family points polynomials') := by
  sorry

end

/-! ## Protocol 3. AIR satisfaction and the quotient computed by the prover

The supporting lemmas below are Comparator targets as well. They supply
proof fields in the definitions of the prover and simulator.
-/

section
variable {p : ℕ} [Fact p.Prime]

abbrev WitnessValueVector (K : Type*) (M : ℕ) := Fin M → K

structure AIRConstraintEvaluator (K : Type*) [Field K] (M : ℕ) where
  eval : K → K → WitnessValueVector K M → WitnessValueVector K M → K

structure AIRConstraintSystem
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
    (M C : ℕ) where
  selector : Fin C → Polynomial (ZMod p)
  constraint : Fin C → AIRConstraintEvaluator K M
  reducedDegree : ℕ

structure AIRChallenges (K : Type*) where
  lambda : K

section AmbientField
variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]

def embedBasePoint (x : ZMod p) : K := algebraMap (ZMod p) K x

def witnessEvalAt {M : ℕ} (w : Fin M → Polynomial (ZMod p)) (x : K) : WitnessValueVector K M :=
  fun i => (w i).eval₂ (algebraMap (ZMod p) K) x

def shiftedWitnessEvalAt {M : ℕ} (g : ZMod p) (w : Fin M → Polynomial (ZMod p))
    (x : K) : WitnessValueVector K M :=
  witnessEvalAt (K := K) w ((embedBasePoint (K := K) g) * x)

def selectorEval {M C : ℕ} (air : AIRConstraintSystem p K M C) (i : Fin C) (x : K) : K :=
  (air.selector i).eval₂ (algebraMap (ZMod p) K) x

def overallConstraintAt
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (g : ZMod p) (challenges : AIRChallenges K)
    (w : Fin M → Polynomial (ZMod p)) (x : K) : K :=
  ∑ i : Fin C,
    challenges.lambda ^ i.1 * (air.constraint i).eval x
        (selectorEval air i x) (witnessEvalAt w x)
        (shiftedWitnessEvalAt (K := K) g w x)

def embeddedTraceDomain (H : Finset (ZMod p)) : Finset K :=
  H.image (embedBasePoint (K := K))

def airEnvelopePolynomial (d_air : ℕ) (Q1 : Finset K) (Q2 Q3 : Finset (ZMod p)) : Polynomial K :=
  (∏ w ∈ Q1, (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) *
    (∏ x ∈ Q2, (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := K) x))) *
    (∏ x ∈ Q3, (Polynomial.X - Polynomial.C (embedBasePoint (K := K) x)))

structure AIRQuotientWitness
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
    (w : Fin M → Polynomial (ZMod p)) (challenges : AIRChallenges K) where
  quotient : Polynomial K
  components : Fin air.reducedDegree → Polynomial K
  h_overall_constraint : ∀ x : K,
      overallConstraintAt (K := K) air g challenges w x =
        (vanishingPoly (embeddedTraceDomain (K := K) H)).eval x * quotient.eval x
  h_decomposition :
    quotient = ∑ j : Fin air.reducedDegree,
        Polynomial.X ^ j.1 * (components j).comp (Polynomial.X ^ air.reducedDegree)

structure AIRDeepQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  shifted_witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

structure AIRFRIQueryValues (K : Type*) [Field K] (M d : ℕ) where
  witness_values : WitnessValueVector K M
  quotient_values : Fin d → K

structure AIRLayerTwoQueryTranscript (K : Type*) [Field K] (M d : ℕ)
    (Q_F : Finset K) (Q_D : Finset (ZMod p)) where
  deep_values : Q_F → AIRDeepQueryValues K M d
  fri_values : Q_D → AIRFRIQueryValues K M d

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

end AmbientField

section
variable {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {M : ℕ}

inductive AIRConstraintVar (M : ℕ)
  | selector : AIRConstraintVar M
  | currentWitness : Fin M → AIRConstraintVar M
  | nextWitness : Fin M → AIRConstraintVar M

abbrev AIRConstraintPoly (K : Type*) [Field K] (M : ℕ) : Type _ :=
  MvPolynomial (AIRConstraintVar M) K

def airConstraintPolyEval (P : AIRConstraintPoly K M) (_x : K) (sv : K)
    (w w' : WitnessValueVector K M) : K :=
  MvPolynomial.aeval (R := K) (σ := AIRConstraintVar M) (S₁ := K)
    (fun v => match v with
      | AIRConstraintVar.selector => sv
      | AIRConstraintVar.currentWitness i => w i
      | AIRConstraintVar.nextWitness i => w' i) P

structure AIRConstraintEvaluatorTied (e : AIRConstraintEvaluator K M)
    (P : AIRConstraintPoly K M) : Prop where
  eval_eq : ∀ (x : K) (sv : K) (w w' : WitnessValueVector K M),
    e.eval x sv w w' = airConstraintPolyEval (K := K) P x sv w w'

def airSubstitutedConstraintPoly
    (g : ZMod p) (P : AIRConstraintPoly K M) (sel : Polynomial K)
    (w : Fin M → Polynomial K) : Polynomial K :=
  MvPolynomial.aeval (R := K) (σ := AIRConstraintVar M) (S₁ := Polynomial K)
    (fun v => match v with
      | AIRConstraintVar.selector => sel
      | AIRConstraintVar.currentWitness i => w i
      | AIRConstraintVar.nextWitness i =>
          (w i).comp (Polynomial.C (algebraMap (ZMod p) K g) * Polynomial.X)) P

end

section
variable {F : Type*} [Field F]

/-- Split coefficients according to their exponent modulo `d`. This constructs
the FFT-style quotient components for any polynomial. -/
def residueComponents (d : ℕ) (q : Polynomial F) (i : Fin d) : Polynomial F :=
  q.sum fun k a => if k % d = i.val then Polynomial.monomial (k / d) a else 0

theorem residueComponents_decomposition (d : ℕ) (hd : 0 < d) (q : Polynomial F) :
    ∑ i : Fin d, Polynomial.X ^ i.val * (residueComponents d q i).comp (Polynomial.X ^ d) = q := by
  sorry

end

section
variable {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
variable {M C : ℕ}

def airOverallConstraintPoly
    (air : AIRConstraintSystem p K M C) (g : ZMod p)
    (challenges : AIRChallenges K) (constraintPoly : Fin C → AIRConstraintPoly K M)
    (w : Fin M → Polynomial (ZMod p)) : Polynomial K :=
  ∑ i : Fin C,
    Polynomial.C (challenges.lambda ^ i.1) *
      airSubstitutedConstraintPoly (K := K) g (constraintPoly i)
        ((air.selector i).map (algebraMap (ZMod p) K)) (fun j => (w j).map (algebraMap (ZMod p) K))

/-- Every AIR constraint vanishes on the embedded trace domain. Satisfaction
is independent of the verifier's random batching challenge. -/
def airTraceSatisfiesOnH
    (air : AIRConstraintSystem p K M C) (g : ZMod p) (w : Fin M → Polynomial (ZMod p))
    (H : Finset (ZMod p)) : Prop :=
  ∀ (i : Fin C) (x : embeddedTraceDomain (K := K) H),
    (air.constraint i).eval x.1 (selectorEval air i x.1)
      (witnessEvalAt w x.1) (shiftedWitnessEvalAt g w x.1) = 0

lemma airOverallConstraintPoly_vanishes_onH
    (air : AIRConstraintSystem p K M C) (g : ZMod p)
    (challenges : AIRChallenges K) (constraintPoly : Fin C → AIRConstraintPoly K M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (H : Finset (ZMod p))
    (hw : airTraceSatisfiesOnH (K := K) air g w H) : ∀ x : embeddedTraceDomain (K := K) H,
      (airOverallConstraintPoly air g challenges constraintPoly w).eval x.1 = 0 := by sorry

omit [DecidableEq K] in
lemma vanishingPoly_dvd_of_forall_eval_eq_zero
    {S : Finset K} (F : Polynomial K)
    (h : ∀ s ∈ S, F.eval s = 0) : vanishingPoly S ∣ F := by
  simpa [vanishingPoly] using Finset.prod_dvd_of_coprime
    (fun s₁ hs₁ s₂ hs₂ hne => isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero_of_ne hne).isUnit))
    (fun s hs => dvd_iff_isRoot.mpr (h s hs))

omit [DecidableEq K] in
lemma vanishingPoly.monic {S : Finset K} : (vanishingPoly S).Monic :=
  Lagrange.nodal_monic (s := S) (v := id)

structure AIRDerivedQuotient
    {M C : ℕ} (air : AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
    (challenges : AIRChallenges K) (constraintPoly : Fin C → AIRConstraintPoly K M)
    (w : Fin M → Polynomial (ZMod p)) where
  quotient : Polynomial K
  h_quotient_identity :
    vanishingPoly (embeddedTraceDomain (K := K) H) * quotient =
      airOverallConstraintPoly (K := K) air g challenges constraintPoly w

variable (air : AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
variable (challenges : AIRChallenges K) (constraintPoly : Fin C → AIRConstraintPoly K M)
variable (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
variable (w : Fin M → Polynomial (ZMod p))

-- Match the field instance used before Mathlib imports the local-ring hierarchy.
attribute [local instance high] Field.instIsLocalRing

def AIRDerivedQuotient.ofSatisfaction
    (h_satisfies : airTraceSatisfiesOnH (K := K) air g w H) :
    AIRDerivedQuotient (K := K) air H g challenges constraintPoly w where
  quotient :=
    airOverallConstraintPoly (K := K) air g challenges constraintPoly w /
      vanishingPoly (embeddedTraceDomain (K := K) H)
  h_quotient_identity :=
    EuclideanDomain.mul_div_cancel' vanishingPoly.monic.ne_zero
      (vanishingPoly_dvd_of_forall_eval_eq_zero
        (S := embeddedTraceDomain (K := K) H) _ (fun s hs =>
          airOverallConstraintPoly_vanishes_onH air g challenges constraintPoly
            h_tied w H h_satisfies ⟨s, hs⟩))

variable (dq : AIRDerivedQuotient air H g challenges constraintPoly w)

include h_tied in
lemma AIRDerivedQuotient.overall_constraint_eq (x : K) :
    overallConstraintAt (K := K) air g challenges w x =
      (vanishingPoly (embeddedTraceDomain (K := K) H)).eval x * dq.quotient.eval x := by
  sorry

def AIRQuotientWitness.ofDerivedQuotient
    (h_d_pos : 0 < air.reducedDegree) : AIRQuotientWitness (K := K) air H g w challenges where
  quotient := dq.quotient
  components := residueComponents air.reducedDegree dq.quotient
  h_overall_constraint :=
    fun x => AIRDerivedQuotient.overall_constraint_eq
      (K := K) air H g challenges constraintPoly h_tied w dq x
  h_decomposition := (residueComponents_decomposition air.reducedDegree h_d_pos dq.quotient).symm

def AIRQuotientWitness.ofSatisfaction
    (hw : airTraceSatisfiesOnH air g w H) (h_d_pos : 0 < air.reducedDegree) :
    AIRQuotientWitness (K := K) air H g w challenges :=
  AIRQuotientWitness.ofDerivedQuotient air H g challenges constraintPoly h_tied w
    (AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied w hw) h_d_pos

end
end

namespace FiniteLaw
variable {A : Type*}

def uniform [Fintype A] [Nonempty A] : PMF A :=
  PMF.ofFintype (fun _ => (Fintype.card A : ℝ≥0∞)⁻¹) (by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))

end FiniteLaw

open Prob

def witnessMaskPMF (p h M : ℕ) [Fact p.Prime] : PMF (Fin M → PolynomialsDegreeLt p h) :=
  FiniteLaw.uniform

section
variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h M C : ℕ}

/-- The prover's full randomized witness polynomials, before any evaluation. -/
def canonicalAIRRandomizedWitness
    (H : Finset (ZMod p)) (w : Fin M → Polynomial (ZMod p))
    (r : Fin M → PolynomialsDegreeLt p h) : Fin M → Polynomial (ZMod p) :=
  fun i => w i + vanishingPoly H * (r i).val

omit [Fact (e > 0)] in
lemma canonicalAIRRandomizedWitness_satisfies
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : H.image (g * ·) = H)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (r : Fin M → PolynomialsDegreeLt p h) :
    airTraceSatisfiesOnH air g (canonicalAIRRandomizedWitness H w r) H := by
  sorry

/-- The Protocol 1 oracle family, fixed by the witness masks before queries. -/
def protocol1OraclePolynomials (w : Fin M → Polynomial (ZMod p))
    (r : Fin M → PolynomialsDegreeLt p h) : Fin M → Polynomial (GaloisField p e) :=
  fun i => (canonicalAIRRandomizedWitness H w r i).map (algebraMap (ZMod p) (GaloisField p e))

namespace FFTIdeal

abbrev Source (p h M : ℕ) [Fact p.Prime] := Fin M → PolynomialsDegreeLt p h

/-- Compute the quotient and its residue components from the same randomized
witness polynomials used for every opening. -/
def quotientWitness
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hd : 0 < air.reducedDegree) (s : Source p h M) :
    AIRQuotientWitness air H g (canonicalAIRRandomizedWitness H w s) challenges :=
  AIRQuotientWitness.ofSatisfaction air H g challenges P htied
    (canonicalAIRRandomizedWitness H w s)
    (canonicalAIRRandomizedWitness_satisfies air g hH w hw s) hd

def observe
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hd : 0 < air.reducedDegree) (QF : Finset (GaloisField p e)) (QD : Finset (ZMod p))
    (s : Source p h M) : AIRLayerTwoQueryTranscript (GaloisField p e) M air.reducedDegree QF QD :=
  layerTwoQueryTranscriptMap air H g (canonicalAIRRandomizedWitness H w s) challenges
    (quotientWitness air g hH challenges P htied w hw hd s) QF QD

end FFTIdeal
end

/-! ## Lemma 3. The envelope, uniform residues and the joint opening law -/

section
variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

abbrev AIRProtocolField (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] :=
  GaloisField p e

def deepQueryTranslate (g : ZMod p) (Q_F : Finset (AIRProtocolField p e)) :
    Finset (AIRProtocolField p e) :=
  Q_F.image (fun z => (algebraMap (ZMod p) (AIRProtocolField p e) g) * z)

def airQ1 (g : ZMod p) (Q_F : Finset (AIRProtocolField p e)) : Finset (AIRProtocolField p e) :=
  galoisOrbit (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)

def airQ2 (g : ZMod p) (d_air : ℕ) (Q_D : Finset (ZMod p)) : Finset (ZMod p) :=
  Q_D ∪ Q_D.image (fun x => (g ^ d_air) * x)

def airQ3 (Q_D : Finset (ZMod p)) : Finset (ZMod p) := Q_D

def protocolEnvelopePolynomial
    (g : ZMod p) (d_air : ℕ) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) : Polynomial (AIRProtocolField p e) :=
  airEnvelopePolynomial d_air (airQ1 g Q_F) (airQ2 g d_air Q_D) (airQ3 Q_D)

lemma protocolEnvelopePolynomial_monic
    (g : ZMod p) {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).Monic := by
  sorry

lemma protocolEnvelopePolynomial_lifts
    (g : ZMod p) (d_air : ℕ) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) : protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D ∈
      Polynomial.lifts (algebraMap (ZMod p) (GaloisField p e)) := by
  sorry

noncomputable def baseFieldEnvelopePolynomialAux
    (g : ZMod p) (d_air : ℕ) (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) : { q : Polynomial (ZMod p) //
      q.map (algebraMap (ZMod p) (GaloisField p e)) =
        protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D ∧
      q.natDegree =
        (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree ∧
      q.Monic } :=
  ⟨Classical.choose
      (Polynomial.lifts_and_natDegree_eq_and_monic
        (protocolEnvelopePolynomial_lifts (p := p) (e := e) g d_air Q_F Q_D)
        (protocolEnvelopePolynomial_monic (p := p) (e := e) g h_d_pos Q_F Q_D)),
    Classical.choose_spec
      (Polynomial.lifts_and_natDegree_eq_and_monic
        (protocolEnvelopePolynomial_lifts (p := p) (e := e) g d_air Q_F Q_D)
        (protocolEnvelopePolynomial_monic (p := p) (e := e) g h_d_pos Q_F Q_D))⟩

noncomputable def baseFieldEnvelopePolynomial
    (g : ZMod p) (d_air : ℕ) (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) : Polynomial (ZMod p) :=
  (baseFieldEnvelopePolynomialAux (p := p) (e := e) g d_air h_d_pos Q_F Q_D).1

lemma baseFieldEnvelopePolynomial_monic
    (g : ZMod p) (d_air : ℕ) (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d_air h_d_pos Q_F Q_D).Monic :=
  (baseFieldEnvelopePolynomialAux (p := p) (e := e) g d_air h_d_pos Q_F Q_D).2.2.2

end

namespace Residue

variable {p e M c d h nF nD : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {g : ZMod p}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

/-- Only the subgroup and coset properties used in the proof. -/
structure Domain (H D : Finset (ZMod p)) (g : ZMod p) (d : ℕ) : Prop where
  positive : 0 < d
  nonzero : g ≠ 0
  trace : H.image (g * ·) = H
  domain : D.image (g * ·) = D
  powers : ∀ a ∈ H, a ^ d ∈ H
  disjoint : Disjoint H D

/-- The support sizes can be smaller than the numbers of draws. -/
structure Queries (H D : Finset (ZMod p)) (d : ℕ) (Q : Finset F)
    (T : Finset (ZMod p)) (nF nD : ℕ) : Prop where
  deep : ∀ z ∈ Q, z ∉ D.image ι ∧ z ^ d ∉ D.image ι ∧
    ∀ a ∈ H, z ^ d ≠ ι (a ^ d)
  fri : T ⊆ D
  h_nF : Q.card ≤ nF
  h_nD : T.card ≤ nD

variable {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)}
section
variable (dom : Domain H D g d) (qs : Queries H D d Q T nF nD)

include dom qs in
lemma coprime : IsCoprime (vanishingPoly H)
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d dom.positive Q T) := by
  sorry

end

variable {A : (ZMod p)[X]}

-- The quotient-ring enumeration has its own primality witness in Prob.Residues.
set_option linter.auxLemma false in
local instance (priority := high) finite._proof_1 : NeZero p := NeZero.of_gt'

abbrev finite (hm : A.Monic) : Fintype (AdjoinRoot A) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm

/-- A single Bézout coefficient inverts the trace polynomial simultaneously
at every component factor, including the nonreduced factor at zero. -/
def inverse (hv : IsCoprime (vanishingPoly H) A) := Classical.choose hv

def representative (hm : A.Monic) (r : Fin M → AdjoinRoot A) (i : Fin M) :=
  AdjoinRoot.modByMonicHom hm (r i)

variable (air : AIRConstraintSystem p (GaloisField p e) M c) (g : ZMod p)
variable (a : AIRChallenges (GaloisField p e)) (P : Fin c → AIRConstraintPoly (GaloisField p e) M)

def recover (hm : A.Monic) (hv : IsCoprime (vanishingPoly H) A)
    (r : Fin M → AdjoinRoot A) (y : F) (i : Fin air.reducedDegree) : F :=
  (((inverse hv).map ι * airOverallConstraintPoly air g a P (representative hm r)) %ₘ
    (X ^ air.reducedDegree - C y)).coeff i.val

def decode (hm : A.Monic) (hv : IsCoprime (vanishingPoly H) A) (r : Fin M → AdjoinRoot A) :
    AIRLayerTwoQueryTranscript F M air.reducedDegree Q T where
  deep_values z :=
    { witness_values := witnessEvalAt (representative hm r) z.val
      shifted_witness_values := shiftedWitnessEvalAt g (representative hm r) z.val
      quotient_values := recover air g a P hm hv r (z.val ^ air.reducedDegree) }
  fri_values x :=
    { witness_values := witnessEvalAt (representative hm r) (ι x.val)
      quotient_values := recover air g a P hm hv r (ι x.val) }

variable (dom : Domain H D g air.reducedDegree)
variable (qs : Queries H D air.reducedDegree Q T nF nD)

/-- Lemma 3, as a normalized joint law on the actual openings. The simulator
uses only public data and uniform residues, with no satisfaction assumption
on its representatives. -/
theorem openings (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → (ZMod p)[X]) (hw : airTraceSatisfiesOnH air g w H)
    (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
    let m := baseFieldEnvelopePolynomial_monic (p := p) (e := e) g air.reducedDegree dom.positive Q T
    letI := finite m
    (witnessMaskPMF p h M).map
      (FFTIdeal.observe air g dom.trace a P htied w hw dom.positive Q T) =
      FiniteLaw.uniform.map (decode (Q := Q) (T := T) air g a P m (coprime dom qs)) := by
  sorry

end Residue

/-! ## Theorem 6. Protocol 3 with a randomized FRI continuation -/

namespace AIRBatch

/-- Both witness shifts and every quotient component occur in the batch. -/
abbrev Claim (M d nF : ℕ) := (Fin M × Fin nF × Bool) ⊕ (Fin d × Fin nF)

def family {M d nF : ℕ} : Claim M d nF → Fin (M + d)
  | .inl (i, _, _) => Fin.castAdd d i
  | .inr (i, _) => Fin.natAdd M i

def point {F : Type*} [Field F] {M d nF : ℕ}
    (g : F) (quotientPower : ℕ) (points : Fin nF → F) : Claim M d nF → F
  | .inl (_, j, shifted) => if shifted then g * points j else points j
  | .inr (_, j) => points j ^ quotientPower

end AIRBatch

namespace FFTBatch

variable {p e : ℕ} [Fact p.Prime]
variable {M d : ℕ} {QF : Finset (GaloisField p e)} {QD : Finset (ZMod p)}

def nodeSet {A F : Type*} [Fintype A] [DecidableEq F] (point : A → F) : Finset F :=
  Finset.univ.image point

def nodeAt {A F : Type*} [Fintype A] [DecidableEq F] (point : A → F)
    (z : nodeSet point) : A :=
  Classical.choose (Finset.mem_image.mp z.property)

def witnessPoint (g : ZMod p) : (QF × Bool) ⊕ QD → GaloisField p e
  | .inl (z, shifted) => if shifted then algebraMap (ZMod p) (GaloisField p e) g * z.val else z.val
  | .inr x => algebraMap (ZMod p) (GaloisField p e) x.val

def quotientPoint (d : ℕ) : QF ⊕ QD → GaloisField p e
  | .inl z => z.val ^ d
  | .inr x => algebraMap (ZMod p) (GaloisField p e) x.val

def witnessValue (v : AIRLayerTwoQueryTranscript (GaloisField p e) M d QF QD)
    (i : Fin M) : (QF × Bool) ⊕ QD → GaloisField p e
  | .inl (z, shifted) => if shifted then (v.deep_values z).shifted_witness_values i
      else (v.deep_values z).witness_values i
  | .inr x => (v.fri_values x).witness_values i

def quotientValue (v : AIRLayerTwoQueryTranscript (GaloisField p e) M d QF QD)
    (i : Fin d) : QF ⊕ QD → GaloisField p e
  | .inl z => (v.deep_values z).quotient_values i
  | .inr x => (v.fri_values x).quotient_values i

def querySets (g : ZMod p) (d : ℕ) (QF : Finset (GaloisField p e)) (QD : Finset (ZMod p)) :
    Fin (M + d) → Finset (GaloisField p e) :=
  Fin.addCases (fun _ => nodeSet (witnessPoint (QF := QF) (QD := QD) g))
    (fun _ => nodeSet (quotientPoint (QF := QF) (QD := QD) d))

def values (g : ZMod p) (v : AIRLayerTwoQueryTranscript (GaloisField p e) M d QF QD) :
    (i : Fin (M + d)) → querySets g d QF QD i → GaloisField p e :=
  Fin.addCases
    (fun i z => witnessValue v i (nodeAt (witnessPoint g)
      ⟨z.val, by simpa only [querySets, Fin.addCases_left] using z.property⟩))
    (fun i z => quotientValue v i (nodeAt (quotientPoint d)
      ⟨z.val, by simpa only [querySets, Fin.addCases_right] using z.property⟩))

end FFTBatch

namespace IdealOraclePMF

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type*} [Fintype I]

def batchLaw (QD : Finset (ZMod p)) (batch : Polynomial (GaloisField p e)) :
    PMF (MaskBatchTranscript p e QD) :=
  FiniteLaw.uniform.map (paperMaskBatchTranscriptMap (H := H) (hdeg := hdeg) QD batch)

variable {S Early Coins : Type*} {V : Early → Coins → Type*}
variable {J : Early → Coins → Type*} [∀ a c, Fintype (J a c)]

abbrev View (QD : Early → Coins → Finset (ZMod p)) (V : Early → Coins → Type*) :=
  Σ a : Early, Σ c : Coins, V a c × MaskBatchTranscript p e (QD a c)

/-- Run the honest protocol from a fixed witness source `s`. -/
def honestFromSource
    (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : ∀ a c, J a c → Fin m) (points : ∀ a c, J a c → GaloisField p e)
    (early : PMF Early) (coins : Early → PMF Coins)
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e))
    (s : S) :
    PMF (View (p := p) (e := e) QD V) :=
  early.bind fun a =>
    (FiniteLaw.uniform (A := ExtensionMaskPolynomialSource p e (H.card + hdeg - 1))).bind fun R =>
      (coins a).map fun c => ⟨a, ⟨c, (observe a c s,
        paperMaskBatchTranscriptMap (H := H) (hdeg := hdeg) (QD a c)
          (protocol2ClaimBatch (lambda a c) (family a c) (points a c) (polynomials a s)) R)⟩⟩

/-- Presample the independent verifier choices, sample the opening law, and
construct the surrogate family before simulating the full masked batch. -/
def simulatorLaw
    (Q : Early → Coins → Fin m → Finset (GaloisField p e))
    (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : ∀ a c, J a c → Fin m) (points : ∀ a c, J a c → GaloisField p e)
    (early : PMF Early) (coins : Early → PMF Coins) (openings : ∀ a c, PMF (V a c))
    (values : ∀ a c, V a c → (i : Fin m) → Q a c i → GaloisField p e) :
    PMF (View (p := p) (e := e) QD V) :=
  early.bind fun a => (coins a).bind fun c => (openings a c).bind fun v =>
    (batchLaw (H := H) (hdeg := hdeg) (QD a c)
      (protocol2ClaimBatch (lambda a c) (family a c) (points a c)
        (protocol2ClaimSurrogates (Q a c) (values a c v)))).map fun batch => ⟨a, ⟨c, (v, batch)⟩⟩

end IdealOraclePMF

namespace FFTIdeal

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h M C : ℕ}

def batchFreedom (d h : ℕ) : ℕ := ((d + 1) * h) ⌈/⌉ d

def polynomials
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hd : 0 < air.reducedDegree) (s : Source p h M) :
    Fin (M + air.reducedDegree) → Polynomial (GaloisField p e) :=
  Fin.append (protocol1OraclePolynomials (H := H) w s)
    (quotientWitness air g hH challenges P htied w hw hd s).components

variable {Coins : Type*}
variable {D : Finset (ZMod p)} {n_F n_D : ℕ}
variable (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
variable (QF : GaloisField p e → Coins → Finset (GaloisField p e))
variable (QD : GaloisField p e → Coins → Finset (ZMod p))
variable (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
variable (dom : Residue.Domain H D g air.reducedDegree)
variable (qs : ∀ a c, Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)

abbrev View := IdealOraclePMF.View (p := p) (e := e) QD
  (fun a c => AIRLayerTwoQueryTranscript (GaloisField p e) M air.reducedDegree (QF a c) (QD a c))

def openingPMF
    (a : GaloisField p e) (c : Coins) :
    PMF (AIRLayerTwoQueryTranscript (GaloisField p e) M air.reducedDegree (QF a c) (QD a c)) := by
  let m := baseFieldEnvelopePolynomial_monic (e := e) g air.reducedDegree dom.positive (QF a c) (QD a c)
  letI := Residue.finite m
  exact FiniteLaw.uniform.map (Residue.decode air g ⟨a⟩ P m (Residue.coprime dom (qs a c)))

def honestFromMasks
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (points : ∀ a c, Fin n_F → QF a c) (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p h M) :
    PMF (View air QF QD) :=
  IdealOraclePMF.honestFromSource (H := H) (hdeg := batchFreedom air.reducedDegree h)
    QD lambda (fun _ _ => AIRBatch.family)
    (fun a c => AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) air.reducedDegree
      (fun j => (points a c j).val))
    early coins
    (fun a c => observe air g dom.trace ⟨a⟩ P htied w hw dom.positive (QF a c) (QD a c))
    (fun a => polynomials air g dom.trace ⟨a⟩ P htied w hw dom.positive) s

def honestLaw
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (points : ∀ a c, Fin n_F → QF a c) (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H) :
    PMF (View air QF QD) :=
  (witnessMaskPMF p h M).bind
    (honestFromMasks (h := h) air g QF QD P dom htied points lambda early coins w hw)

def simulatorLaw
    (points : ∀ a c, Fin n_F → QF a c) (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins) : PMF (View air QF QD) :=
  IdealOraclePMF.simulatorLaw (H := H) (hdeg := batchFreedom air.reducedDegree h)
    (fun a c => FFTBatch.querySets g air.reducedDegree (QF a c) (QD a c)) QD lambda
    (fun _ _ => AIRBatch.family)
    (fun a c => AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) air.reducedDegree
      (fun j => (points a c j).val)) early coins
    (openingPMF air g QF QD P dom qs) (fun _ _ => FFTBatch.values g)

end FFTIdeal

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {h M C n_F n_D : ℕ}

theorem theorem6_protocol3_hvzk
    {Coins Next : Type*}
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
    (QF : GaloisField p e → Coins → Finset (GaloisField p e))
    (QD : GaloisField p e → Coins → Finset (ZMod p))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (hrules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
    (hsel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (dom : Residue.Domain H D g air.reducedDegree)
    (qs : ∀ a c, Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)
    (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (points : ∀ a c, Fin n_F → QF a c)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (continuation : FFTIdeal.View air QF QD → PMF Next) :
    (FFTIdeal.honestLaw (h := h) air g QF QD P dom htied points lambda early coins w hw).bind
        continuation =
      (FFTIdeal.simulatorLaw (h := h) air g QF QD P dom qs points lambda early coins).bind
        continuation := by
  sorry

end ZkStarks
