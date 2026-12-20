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

end ZkStarks
