module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import ZkStarks.Prob.Uniform
public import ZkStarks.Lemmas.Evaluation
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal
open Polynomial MeasureTheory ProbabilityTheory
open ZkStarks.Prob

namespace ZkStarks

/-! # Lemma 2 (Decoupling Lemma)

This module formalizes Lemma 2 (Decoupling Lemma) from the paper:

**Lemma 2 (Decoupling Lemma), current modeled form:**
Fix Q_F and Q_D as in Lemma 1 (Extension field evaluation), and fix λ ∈ F
in Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]).
Given the values ŵ_i(z)|_{z ∈ Q_F ∪ Q_D}, i = 1,..., M,
the joint distribution of R(z)|_{z ∈ Q_D} and the batch polynomial h(X)
is independent of ŵ_1(X), ..., ŵ_M(X).

## Key Insight

The mask polynomial R(X) in Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
acts as a perfect isolator
in the information-theoretic sense. It statistically separates the transcript
following the commitment of R(X) from everything that has happened before.

The Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) batch polynomial
has the shape:
    h(X) = R(X) + B_λ(X)
where `B_λ(X)` is the deterministic λ-batched DEEP quotient expression built
from the already claimed witness evaluations.

Given the evaluation values ŵ_i(z), the values h(z) are determined at the
query points. The API below states the result with the mask-polynomial source
law, the mask-plus-batch transcript pushforward, and a source equivalence.
Deterministic FRI and batching transcript maps are handled by the pushforward
theorem at the end of this file.

The intended paper argument is:
1. The ŵ_i(X) are determined by their values and the witness polynomials
2. R(X) is uniform and independent
3. The batching randomness λ creates a random linear combination where
the R(X) term "stirs" the distribution to be uniform
4. The explicit source translation equivalence is the bounded polynomial
translation proved below: if two batch parts differ by a bounded polynomial
vanishing on the opened mask coordinates, translating `R` by that difference
preserves the pre-FRI transcript law.
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

section DecouplingStatement

variable {H : Finset (ZMod p)}  -- Trace domain
variable {hdeg : ℕ}           -- Randomization degree
variable {n_F n_D : ℕ}        -- Query count bounds

/-- Protocol 2 batch polynomial formed from the witness polynomials and its
mask. The measure-based transcript map below supplies the paper's DEEP quotient
batch part and proves the distributional statement. -/
def batchPolynomial
    (p : ℕ) [Fact p.Prime] (e : ℕ) [_he : Fact (e > 0)]
    (M : ℕ)
    (lambda : GaloisField p e)
    (w_hat : Fin M → Polynomial (ZMod p))
    (R : Polynomial (ZMod p)) :
    Polynomial (GaloisField p e) :=
  -- Σᵢ₌₁^M λⁱ · ŵ_i(X) + λ^{M+1} · R(X)
  let witnessPart := ∑ i : Fin M, (lambda ^ (i.1 + 1)) • (w_hat i).map (algebraMap (ZMod p) (GaloisField p e))
  let maskPart := (lambda ^ (M + 1)) • R.map (algebraMap (ZMod p) (GaloisField p e))
  witnessPart + maskPart


end DecouplingStatement

/-- Transcript fragment controlled by Lemma 2 (Decoupling Lemma): mask evaluations on `Q_D`
and the batched polynomial `h(X)`.

This is the pre-FRI object whose distribution is meant to be independent of
the witness polynomials after masking. Deterministic FRI transcript maps can
then be applied to this object using the generic pushforward theorem below. -/
-- span: paper=prot:batchFRI
structure MaskBatchTranscript
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_D : Finset (ZMod p)) where
  /-- The mask values `R(z)` for `z ∈ Q_D`, embedded in the extension field. -/
  mask_evals : Q_D → GaloisField p e
  /-- The batched polynomial `h(X)`. -/
  batch_poly : Polynomial (GaloisField p e)

noncomputable instance maskBatchTranscriptMeasurableSpace
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (MaskBatchTranscript p e Q_D) :=
  ⊤

noncomputable instance maskBatchTranscriptDiscreteMeasurableSpace
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (MaskBatchTranscript p e Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

section PaperMaskBatchMeasures

variable {H : Finset (ZMod p)}
variable {hdeg : ℕ}
variable {Q_D : Finset (ZMod p)}

/-- Paper-correct Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
mask source over the extension field.

The paper samples `R(X) ∈ F[X]^{< |H| + h - 1}` for the batching step. This is
the source with exactly the paper's masking budget: enough extension-field
freedom to absorb changes in the extension-field batched witness part, without
the extra coefficient of `F[X]^{< |H| + h}`. -/
abbrev ExtensionMaskPolynomialSource
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] (N : ℕ) : Type :=
  Polynomial.degreeLT (GaloisField p e) N

instance extensionMaskPolynomialSourceMeasurableSpace
    {N : ℕ} :
    MeasurableSpace (ExtensionMaskPolynomialSource p e N) :=
  ⊤

instance extensionMaskPolynomialSourceDiscrete
    {N : ℕ} :
    DiscreteMeasurableSpace (ExtensionMaskPolynomialSource p e N) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

instance extensionMaskPolynomialSourceInhabited
    {N : ℕ} :
    Inhabited (ExtensionMaskPolynomialSource p e N) :=
  ⟨0⟩

instance extensionMaskPolynomialSourceFintype
    {N : ℕ} :
    Fintype (ExtensionMaskPolynomialSource p e N) :=
  Fintype.ofEquiv (Fin N → GaloisField p e)
    (Polynomial.degreeLTEquiv (GaloisField p e) N).toEquiv.symm

/-- Counting source law for the paper-correct extension-field mask polynomial. -/
def extensionMaskPolynomialSourceCountingMeasure
    (N : ℕ) :
    Measure (ExtensionMaskPolynomialSource p e N) :=
  Measure.count

/-- Normalized source law for the paper-correct extension-field mask polynomial. -/
def extensionMaskPolynomialSourceProbabilityMeasure
    (N : ℕ) :
    Measure (ExtensionMaskPolynomialSource p e N) :=
  (Fintype.card (ExtensionMaskPolynomialSource p e N) : ENNReal)⁻¹ • Measure.count

/-- Translation by a bounded extension-field polynomial is a source equivalence. -/
def extensionMaskSourceTranslate
    {N : ℕ}
    (delta : ExtensionMaskPolynomialSource p e N) :
    ExtensionMaskPolynomialSource p e N ≃ ExtensionMaskPolynomialSource p e N where
  toFun R := R + delta
  invFun R := R - delta
  left_inv R := by
    ext x
    simp [sub_eq_add_neg, add_assoc]
  right_inv R := by
    ext x
    simp [sub_eq_add_neg, add_assoc]

/-- Counting paper-correct extension mask law is invariant under translation. -/
lemma extensionMaskPolynomialSourceCountingMeasure_map_translate
    {N : ℕ}
    (delta : ExtensionMaskPolynomialSource p e N) :
    Measure.map (extensionMaskSourceTranslate (p := p) (e := e) delta)
        (extensionMaskPolynomialSourceCountingMeasure (p := p) (e := e) N) =
      extensionMaskPolynomialSourceCountingMeasure (p := p) (e := e) N := by
  rw [extensionMaskPolynomialSourceCountingMeasure]
  exact map_count_eq_of_equiv (extensionMaskSourceTranslate (p := p) (e := e) delta)

/-- Normalized paper-correct extension mask law is invariant under translation. -/
lemma extensionMaskPolynomialSourceProbabilityMeasure_map_translate
    {N : ℕ}
    (delta : ExtensionMaskPolynomialSource p e N) :
    Measure.map (extensionMaskSourceTranslate (p := p) (e := e) delta)
        (extensionMaskPolynomialSourceProbabilityMeasure (p := p) (e := e) N) =
      extensionMaskPolynomialSourceProbabilityMeasure (p := p) (e := e) N := by
  rw [extensionMaskPolynomialSourceProbabilityMeasure,
    Measure.map_smul _ (Measurable.of_discrete.aemeasurable)]
  rw [map_count_eq_of_equiv (extensionMaskSourceTranslate (p := p) (e := e) delta)]

/-- Paper-correct pre-FRI map for Lemma 2 (Decoupling Lemma).

The argument only needs the witness-dependent part of Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
as a deterministic polynomial `batchPart`.
The sampled mask contributes both its `Q_D` openings and the masked batch
polynomial `R + batchPart`. -/
-- span: paper=prot:batchFRI
def paperMaskBatchTranscriptMap
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) → MaskBatchTranscript p e Q_D :=
  fun R =>
    { mask_evals := fun z => R.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1)
      batch_poly := R.val + batchPart }

/-- Counting pre-FRI law for the paper-correct Lemma 2 (Decoupling Lemma) model. -/
def paperMaskBatchTranscriptCountingMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    Measure (MaskBatchTranscript p e Q_D) :=
  Measure.map
    (paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart)
    (extensionMaskPolynomialSourceCountingMeasure (p := p) (e := e) (H.card + hdeg - 1))

/-- Normalized pre-FRI law for the paper-correct Lemma 2 (Decoupling Lemma) model. -/
def paperMaskBatchTranscriptProbabilityMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e)) :
    Measure (MaskBatchTranscript p e Q_D) :=
  Measure.map
    (paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart)
    (extensionMaskPolynomialSourceProbabilityMeasure
      (p := p) (e := e) (H.card + hdeg - 1))

/-! ### Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) DEEP quotient formula -/

/-- Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) DEEP quotient
data for the witness family `w_hat`.

For each witness polynomial and each claimed `Q_F` point, the quotient
polynomial is characterized by the paper equation
`(X - z_j) * q_{i,j}(X) = ŵ_i(X) - v_i(z_j)`.
The `points` and `values` parameters are shared between honest/simulator
instances when applying Lemma 2 (Decoupling Lemma). -/
-- span: paper=prot:batchFRI
structure Protocol2DeepQuotientData
    {m M : ℕ}
    (points : Fin m → GaloisField p e)
    (values : Fin M → Fin m → GaloisField p e)
    (w_hat : Fin M → Polynomial (ZMod p)) where
  /-- DEEP quotient polynomials `(ŵ_i(X)-v_i(z_j))/(X-z_j)`. -/
  quotients : Fin M → Fin m → Polynomial (GaloisField p e)
  /-- Defining quotient equation from Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]). -/
  h_quotient : ∀ i j,
    (Polynomial.X - Polynomial.C (points j)) * quotients i j =
      (w_hat i).map (algebraMap (ZMod p) (GaloisField p e)) -
        Polynomial.C (values i j)

/-- Deterministic witness-dependent batch part in Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]),
excluding the mask polynomial `R`.

This is the second term in the paper equation
`h(X) = R(X) + Σ_i λ^{|Q_F|(i-1)} Σ_j λ^j q_{i,j}(X)`.
Lean uses zero-based indices, so the inner exponent is `j + 1`. -/
def protocol2DeepQuotientBatchPart
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat) :
    Polynomial (GaloisField p e) :=
  ∑ i : Fin M,
    (lambda ^ (m * i.1)) •
      (∑ j : Fin m, (lambda ^ (j.1 + 1)) • data.quotients i j)

/-- Evaluation of one Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
DEEP quotient is determined by the witness value at the evaluation point and
the claimed value at the corresponding `Q_F` point. -/
lemma protocol2DeepQuotient_eval_eq_of_witness_eval_eq
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (i : Fin M) (j : Fin m) (x : GaloisField p e)
    (h_x_ne : x ≠ points j)
    (h_witness_eval :
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x) :
    (data.quotients i j).eval x = (data'.quotients i j).eval x := by
  have _he_used := he
  have h1 := congrArg (fun P : Polynomial (GaloisField p e) => P.eval x)
    (data.h_quotient i j)
  have h2 := congrArg (fun P : Polynomial (GaloisField p e) => P.eval x)
    (data'.h_quotient i j)
  have hden : x - points j ≠ 0 := sub_ne_zero.mpr h_x_ne
  apply mul_left_cancel₀ hden
  calc
    (x - points j) * (data.quotients i j).eval x
        = (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x -
            values i j := by
            simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_map, mul_comm, mul_left_comm,
              mul_assoc] using h1
    _ = (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e)) x -
            values i j := by rw [h_witness_eval]
    _ = (x - points j) * (data'.quotients i j).eval x := by
            simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_map, mul_comm, mul_left_comm,
              mul_assoc] using h2.symm

/-- The Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) batch part has
the same value on `Q_D` for two witness families that agree on `Q_D`, provided
the DEEP query points are disjoint from `Q_D`. -/
lemma protocol2DeepQuotientBatchPart_eval_eq_of_qd_agreement
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1))
    (x : Q_D) :
    (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data).eval
        (algebraMap (ZMod p) (GaloisField p e) x.1) =
      (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data').eval
        (algebraMap (ZMod p) (GaloisField p e) x.1) := by
  have _he_used := he
  simp [protocol2DeepQuotientBatchPart, Polynomial.eval_finsetSum, Polynomial.eval_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact protocol2DeepQuotient_eval_eq_of_witness_eval_eq
    (p := p) (e := e) data data' i j
    (algebraMap (ZMod p) (GaloisField p e) x.1)
    (h_qd_disjoint x j) (h_qd_witness_eval i x)

omit he in
/-- A polynomial of natural degree `< n` belongs to the degree-`< n` mask
source. This packages the `WithBot`/natural-degree coercion used when deriving
membership in `Polynomial.degreeLT`. -/
lemma mem_extensionMaskPolynomialSource_of_natDegree_lt
    {N : ℕ}
    (q : Polynomial (GaloisField p e))
    (hq : q.natDegree < N) :
    q ∈ Polynomial.degreeLT (GaloisField p e) N := by
  rw [mem_degreeLT]
  by_cases h0 : q = 0
  · subst h0
    rw [degree_zero]
    exact WithBot.bot_lt_coe N
  · rw [degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr hq

omit he in
/-- The difference of two degree-`< n` extension-field polynomials has natural
degree `< n`, hence lies in the degree-`< n` mask source. -/
lemma natDegree_sub_lt_of_mem_degreeLT
    {N : ℕ}
    (hN : 0 < N)
    {q q' : Polynomial (GaloisField p e)}
    (hq : q ∈ Polynomial.degreeLT (GaloisField p e) N)
    (hq' : q' ∈ Polynomial.degreeLT (GaloisField p e) N) :
    (q - q').natDegree < N := by
  have hmem : q - q' ∈ Polynomial.degreeLT (GaloisField p e) N :=
    (Polynomial.degreeLT (GaloisField p e) N).sub_mem hq hq'
  have hdeg := mem_degreeLT.mp hmem
  by_cases h0 : q - q' = 0
  · rw [h0, natDegree_zero]
    exact hN
  · rw [degree_eq_natDegree h0] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

/-- Pointwise source-translation identity behind Lemma 2 (Decoupling Lemma).

If `delta = batchPart - batchPart'` is a bounded mask-source polynomial and
`delta` vanishes on `Q_D`, then translating the mask by `delta` preserves the
opened mask values and changes `R + batchPart'` into `R + batchPart`. -/
lemma paperMaskBatchTranscriptMap_translate
    (Q_D : Finset (ZMod p))
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg - 1))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0)
    (R : ExtensionMaskPolynomialSource p e (H.card + hdeg - 1)) :
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart R =
      paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart' (extensionMaskSourceTranslate (p := p) (e := e) delta R) := by
  apply congrArg₂ (MaskBatchTranscript.mk (p := p) (e := e) (Q_D := Q_D))
  · funext z
    simp [extensionMaskSourceTranslate, h_delta_eval z]
  · simp [extensionMaskSourceTranslate, h_delta_poly,
      sub_eq_add_neg, add_comm, add_left_comm]

/-- Measure-level Lemma 2 (Decoupling Lemma), counting version.

This is the explicit source-translation theorem requested by the paper proof:
when two deterministic Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
batch parts differ by a bounded polynomial that vanishes on the
opened `Q_D` mask positions, the joint law of `R|_{Q_D}` and `R + batchPart`
is identical. -/
theorem paperMaskBatchTranscriptCountingMeasure_eq_of_bounded_vanishing_difference
    (Q_D : Finset (ZMod p))
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg - 1))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0) :
    paperMaskBatchTranscriptCountingMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart =
      paperMaskBatchTranscriptCountingMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart' := by
  let f :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart
  let g :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart'
  let T := extensionMaskSourceTranslate (p := p) (e := e) delta
  have hf : f = fun R => g (T R) := by
    funext R
    exact paperMaskBatchTranscriptMap_translate
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart batchPart' delta h_delta_poly h_delta_eval R
  calc
    paperMaskBatchTranscriptCountingMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart
        = Measure.map (fun R => g (T R))
            (extensionMaskPolynomialSourceCountingMeasure
              (p := p) (e := e) (H.card + hdeg - 1)) := by
            rw [paperMaskBatchTranscriptCountingMeasure]
            change Measure.map f
                (extensionMaskPolynomialSourceCountingMeasure
                  (p := p) (e := e) (H.card + hdeg - 1)) =
              Measure.map (fun R => g (T R))
                (extensionMaskPolynomialSourceCountingMeasure
                  (p := p) (e := e) (H.card + hdeg - 1))
            rw [hf]
    _ = Measure.map (g ∘ T)
          (extensionMaskPolynomialSourceCountingMeasure
            (p := p) (e := e) (H.card + hdeg - 1)) := by
          rfl
    _ = Measure.map g
          (Measure.map T
            (extensionMaskPolynomialSourceCountingMeasure
              (p := p) (e := e) (H.card + hdeg - 1))) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    _ = paperMaskBatchTranscriptCountingMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          Q_D batchPart' := by
          rw [extensionMaskPolynomialSourceCountingMeasure_map_translate
            (p := p) (e := e) delta]
          rfl

/-- Measure-level Lemma 2 (Decoupling Lemma), normalized probability version. -/
theorem paperMaskBatchTranscriptProbabilityMeasure_eq_of_bounded_vanishing_difference
    (Q_D : Finset (ZMod p))
    (batchPart batchPart' : Polynomial (GaloisField p e))
    (delta : ExtensionMaskPolynomialSource p e (H.card + hdeg - 1))
    (h_delta_poly : delta.val = batchPart - batchPart')
    (h_delta_eval : ∀ z : Q_D,
      delta.val.eval (algebraMap (ZMod p) (GaloisField p e) z.1) = 0) :
    paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart =
      paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart' := by
  let f :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart
  let g :=
    paperMaskBatchTranscriptMap (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart'
  let T := extensionMaskSourceTranslate (p := p) (e := e) delta
  have hf : f = fun R => g (T R) := by
    funext R
    exact paperMaskBatchTranscriptMap_translate
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      Q_D batchPart batchPart' delta h_delta_poly h_delta_eval R
  calc
    paperMaskBatchTranscriptProbabilityMeasure
        (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D batchPart
        = Measure.map (fun R => g (T R))
            (extensionMaskPolynomialSourceProbabilityMeasure
              (p := p) (e := e) (H.card + hdeg - 1)) := by
            rw [paperMaskBatchTranscriptProbabilityMeasure]
            change Measure.map f
                (extensionMaskPolynomialSourceProbabilityMeasure
                  (p := p) (e := e) (H.card + hdeg - 1)) =
              Measure.map (fun R => g (T R))
                (extensionMaskPolynomialSourceProbabilityMeasure
                  (p := p) (e := e) (H.card + hdeg - 1))
            rw [hf]
    _ = Measure.map (g ∘ T)
          (extensionMaskPolynomialSourceProbabilityMeasure
            (p := p) (e := e) (H.card + hdeg - 1)) := by
          rfl
    _ = Measure.map g
          (Measure.map T
            (extensionMaskPolynomialSourceProbabilityMeasure
              (p := p) (e := e) (H.card + hdeg - 1))) := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    _ = paperMaskBatchTranscriptProbabilityMeasure
          (p := p) (e := e) (H := H) (hdeg := hdeg)
          Q_D batchPart' := by
          rw [extensionMaskPolynomialSourceProbabilityMeasure_map_translate
            (p := p) (e := e) delta]
          rfl

/-- Bounded source element witnessing that two Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
batch parts differ inside the mask source.

The degree side of this certificate is the concrete Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) batching-degree
obligation. Once supplied, the vanishing-on-`Q_D` part follows from the quotient
equations and witness-value agreement. -/
structure Protocol2BatchDifferenceCertificate
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat') where
  /-- The bounded difference polynomial in the mask source. -/
  delta : ExtensionMaskPolynomialSource p e (H.card + hdeg - 1)
  /-- It is exactly the difference of the two Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) batch parts. -/
  h_delta_poly :
    delta.val =
      protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data -
        protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data'

/-! ### Derived Protocol 2 batch-difference certificate

The certificate above can be built directly from the Protocol 2 (FRI batch
evaluation proof with zk [BSCR+19]) inputs: the difference polynomial is
`batchPart - batchPart'`, the identity is definitional, and the degree bound
follows from the paper's degree budget `deg ŵ_i < |H| + h` together with
`|Q_F| ≤ m`. -/

omit he in
/-- Degree bound for one DEEP quotient: from
`(X - z_j) * q_{i,j} = ŵ_i - C (v_i(z_j))` and `deg ŵ_i < |H| + h` it follows
that `deg q_{i,j} < |H| + h - 1`. The `1 ≤ H.card + hdeg` side condition only
picks the harmless truncated-subtraction normal form. -/
lemma protocol2DeepQuotient_natDegree_lt
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat : Fin M → Polynomial (ZMod p)}
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (h_w_deg : ∀ i, (w_hat i).natDegree < H.card + hdeg)
    (h_budget_pos : 2 ≤ H.card + hdeg)
    (i : Fin M) (j : Fin m) :
    (data.quotients i j).natDegree < H.card + hdeg - 1 := by
  have hmap_deg : ((w_hat i).map (algebraMap (ZMod p) (GaloisField p e))).natDegree =
      (w_hat i).natDegree :=
    natDegree_map (algebraMap (ZMod p) (GaloisField p e))
  have h_rhs_lt : ((w_hat i).map (algebraMap (ZMod p) (GaloisField p e)) -
      C (values i j)).natDegree < H.card + hdeg := by
    have hC : (C (values i j) : Polynomial (GaloisField p e)).natDegree ≤ 0 :=
      (natDegree_C (values i j)).le
    have hle : ((w_hat i).map (algebraMap (ZMod p) (GaloisField p e)) -
        C (values i j)).natDegree ≤ (w_hat i).natDegree := by
      have h := natDegree_sub_le
        ((w_hat i).map (algebraMap (ZMod p) (GaloisField p e)))
        (C (values i j))
      rw [hmap_deg] at h
      exact h.trans (max_le (le_refl _) (hC.trans (Nat.zero_le _)))
    exact lt_of_le_of_lt hle (h_w_deg i)
  have h_XC : (X - C (points j) :
      Polynomial (GaloisField p e)).natDegree = 1 := natDegree_X_sub_C _
  have h_XC_ne : (X - C (points j) :
      Polynomial (GaloisField p e)) ≠ 0 := X_sub_C_ne_zero _
  have h_eq := data.h_quotient i j
  by_cases hq0 : data.quotients i j = 0
  · -- If the quotient is zero, its degree bound is immediate.
    rw [hq0, natDegree_zero]
    exact Nat.sub_pos_iff_lt.mpr h_budget_pos
  · have h_mul := congrArg natDegree h_eq
    rw [natDegree_mul h_XC_ne hq0, h_XC] at h_mul
    -- `1 + deg q_{i,j} = deg (ŵ_i - C v) < |H| + h`, so `deg q_{i,j} < |H| + h - 1`
    have h1 : (data.quotients i j).natDegree + 1 < H.card + hdeg := by
      rw [add_comm]
      exact h_mul ▸ h_rhs_lt
    -- From `deg q + 1 < |H| + h` and `2 ≤ |H| + h`, conclude `deg q < |H| + h - 1`.
    have hbudget : 2 ≤ H.card + hdeg := h_budget_pos
    omega

omit he in
/-- Degree bound for the deterministic Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
batch part: the λ-batched sum of DEEP quotients has degree `< |H| + h - 1`. -/
lemma protocol2DeepQuotientBatchPart_natDegree_lt
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (h_w_deg : ∀ i, (w_hat i).natDegree < H.card + hdeg)
    (h_budget_pos : 2 ≤ H.card + hdeg) :
    (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data).natDegree <
      H.card + hdeg - 1 := by
  have hpos : 0 < H.card + hdeg - 1 :=
    Nat.sub_pos_iff_lt.mpr h_budget_pos
  rw [protocol2DeepQuotientBatchPart]
  apply lt_of_le_of_lt (natDegree_sum_le _ _)
  rw [Finset.fold_max_lt]
  refine ⟨hpos, ?_⟩
  intro i _
  rw [Function.comp_apply]
  apply lt_of_le_of_lt (natDegree_smul_le _ _)
  apply lt_of_le_of_lt (natDegree_sum_le _ _)
  rw [Finset.fold_max_lt]
  refine ⟨hpos, ?_⟩
  intro j _
  rw [Function.comp_apply]
  apply lt_of_le_of_lt (natDegree_smul_le _ _)
  exact protocol2DeepQuotient_natDegree_lt
    (p := p) (e := e) (H := H) (hdeg := hdeg)
    data h_w_deg h_budget_pos i j

/-- The derived Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
batch-difference certificate.

Callers no longer need to supply `Protocol2BatchDifferenceCertificate`: the
difference polynomial is `batchPart - batchPart'`, the identity holds by
definition, and the mask-space bound is proved from the witness degree
budget. -/
def protocol2BatchDifferenceCertificate
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (h_w_deg : ∀ i, (w_hat i).natDegree < H.card + hdeg)
    (h_w_deg' : ∀ i, (w_hat' i).natDegree < H.card + hdeg)
    (h_budget_pos : 2 ≤ H.card + hdeg) :
    Protocol2BatchDifferenceCertificate
      (p := p) (e := e) (H := H) (hdeg := hdeg) lambda data data' := by
  refine ⟨⟨protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data -
      protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data', ?_⟩, rfl⟩
  apply mem_extensionMaskPolynomialSource_of_natDegree_lt
  apply natDegree_sub_lt_of_mem_degreeLT (Nat.sub_pos_iff_lt.mpr h_budget_pos)
  · apply mem_extensionMaskPolynomialSource_of_natDegree_lt
    exact protocol2DeepQuotientBatchPart_natDegree_lt
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      lambda data h_w_deg h_budget_pos
  · apply mem_extensionMaskPolynomialSource_of_natDegree_lt
    exact protocol2DeepQuotientBatchPart_natDegree_lt
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      lambda data' h_w_deg' h_budget_pos

/-- Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) instantiation of
Lemma 2 (Decoupling Lemma), counting version.

Given two witness families with the same claimed `Q_F` values and the same
`Q_D` values, and given the concrete bounded-degree difference certificate for
their DEEP quotient batch parts, the pre-FRI mask+batch laws are equal. -/
theorem paperMaskBatchTranscriptCountingMeasure_eq_of_protocol2_deep_quotient_agreement
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (cert : Protocol2BatchDifferenceCertificate
      (p := p) (e := e) (H := H) (hdeg := hdeg) lambda data data')
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1)) :
    paperMaskBatchTranscriptCountingMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data) =
      paperMaskBatchTranscriptCountingMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data') := by
  refine paperMaskBatchTranscriptCountingMeasure_eq_of_bounded_vanishing_difference
    (p := p) (e := e) (H := H) (hdeg := hdeg)
    Q_D
    (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data)
    (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data')
    cert.delta cert.h_delta_poly ?_
  intro x
  rw [cert.h_delta_poly, Polynomial.eval_sub]
  rw [protocol2DeepQuotientBatchPart_eval_eq_of_qd_agreement
    (p := p) (e := e) (Q_D := Q_D) lambda data data'
    h_qd_disjoint h_qd_witness_eval x]
  simp

/-- Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) instantiation of
Lemma 2 (Decoupling Lemma), normalized probability version. -/
-- span: paper=lem:decoupling
theorem paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (cert : Protocol2BatchDifferenceCertificate
      (p := p) (e := e) (H := H) (hdeg := hdeg) lambda data data')
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1)) :
    paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data) =
      paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data') := by
  refine paperMaskBatchTranscriptProbabilityMeasure_eq_of_bounded_vanishing_difference
    (p := p) (e := e) (H := H) (hdeg := hdeg)
    Q_D
    (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data)
    (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data')
    cert.delta cert.h_delta_poly ?_
  intro x
  rw [cert.h_delta_poly, Polynomial.eval_sub]
  rw [protocol2DeepQuotientBatchPart_eval_eq_of_qd_agreement
    (p := p) (e := e) (Q_D := Q_D) lambda data data'
    h_qd_disjoint h_qd_witness_eval x]
  simp

/-- Certificate-free Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
form of Lemma 2 (Decoupling Lemma), counting version.

The batch-difference certificate is derived from the witness degree budget by
`protocol2BatchDifferenceCertificate`; callers only supply the DEEP quotient
data, the `Q_D`-disjointness of the DEEP points, and the agreement of the
witness families on `Q_D`. -/
theorem paperMaskBatchTranscriptCountingMeasure_eq_of_protocol2_inputs
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (h_w_deg : ∀ i, (w_hat i).natDegree < H.card + hdeg)
    (h_w_deg' : ∀ i, (w_hat' i).natDegree < H.card + hdeg)
    (h_budget_pos : 2 ≤ H.card + hdeg)
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1)) :
    paperMaskBatchTranscriptCountingMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data) =
      paperMaskBatchTranscriptCountingMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data') := by
  exact paperMaskBatchTranscriptCountingMeasure_eq_of_protocol2_deep_quotient_agreement
    (p := p) (e := e) (H := H) (hdeg := hdeg) (Q_D := Q_D)
    lambda data data'
    (protocol2BatchDifferenceCertificate
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      lambda data data' h_w_deg h_w_deg' h_budget_pos)
    h_qd_disjoint h_qd_witness_eval

/-- Certificate-free Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
form of Lemma 2 (Decoupling Lemma), normalized probability version. -/
-- span: paper=lem:decoupling
theorem paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_inputs
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (h_w_deg : ∀ i, (w_hat i).natDegree < H.card + hdeg)
    (h_w_deg' : ∀ i, (w_hat' i).natDegree < H.card + hdeg)
    (h_budget_pos : 2 ≤ H.card + hdeg)
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1)) :
    paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data) =
      paperMaskBatchTranscriptProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data') := by
  exact paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement
    (p := p) (e := e) (H := H) (hdeg := hdeg) (Q_D := Q_D)
    lambda data data'
    (protocol2BatchDifferenceCertificate
      (p := p) (e := e) (H := H) (hdeg := hdeg)
      lambda data data' h_w_deg h_w_deg' h_budget_pos)
    h_qd_disjoint h_qd_witness_eval

end PaperMaskBatchMeasures

section DeterministicTranscriptPushforward

variable {PreTranscript Transcript : Type*}
variable [MeasurableSpace PreTranscript] [MeasurableSpace Transcript]

/-- Transcript distribution obtained by applying a deterministic protocol layer to an
already-modeled pre-transcript distribution.

For the paper's ZK argument, FRI is used this way: once the batched polynomial/pre-FRI
state has a witness-independent law, any deterministic FRI transcript map preserves that
witness-independence by pushforward. -/
def deterministicTranscriptMeasure
    (transcriptMap : PreTranscript → Transcript)
    (μ : Measure PreTranscript) :
    Measure Transcript :=
  Measure.map transcriptMap μ

/-- Deterministic transcript maps preserve equality of input distributions. -/
theorem deterministicTranscriptMeasure_eq_of_eq
    (transcriptMap : PreTranscript → Transcript)
    {μ₁ μ₂ : Measure PreTranscript}
    (hμ : μ₁ = μ₂) :
    deterministicTranscriptMeasure transcriptMap μ₁ =
      deterministicTranscriptMeasure transcriptMap μ₂ := by
  rw [hμ]

/-- Honest transcript measure for a deterministic layer above a modeled pre-transcript. -/
def deterministicHonestTranscriptMeasure
    (transcriptMap : PreTranscript → Transcript)
    (μ_honest : Measure PreTranscript) :
    Measure Transcript :=
  deterministicTranscriptMeasure transcriptMap μ_honest

/-- Simulator transcript measure for a deterministic layer above a modeled pre-transcript. -/
def deterministicSimulatorTranscriptMeasure
    (transcriptMap : PreTranscript → Transcript)
    (μ_simulator : Measure PreTranscript) :
    Measure Transcript :=
  deterministicTranscriptMeasure transcriptMap μ_simulator

/-- Generic ZK pushforward step: if the modeled pre-FRI honest and simulator
distributions are equal, then every deterministic FRI/batching transcript map has equal
honest and simulator output distributions. -/
-- span: paper=lem:decoupling
theorem deterministic_simulator_correct_of_pretranscript_eq
    (transcriptMap : PreTranscript → Transcript)
    {μ_honest μ_simulator : Measure PreTranscript}
    (hμ : μ_honest = μ_simulator) :
    deterministicHonestTranscriptMeasure transcriptMap μ_honest =
      deterministicSimulatorTranscriptMeasure transcriptMap μ_simulator := by
  exact deterministicTranscriptMeasure_eq_of_eq transcriptMap hμ

end DeterministicTranscriptPushforward

section Protocol2FRIView

variable {H : Finset (ZMod p)}
variable {hdeg : ℕ}
variable {M : ℕ}
variable {Q_D : Finset (ZMod p)}

/-! ### The Protocol 2 FRI verifier view

Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) continues from the
batched polynomial `h(X) = R(X) + batchPart` with the decomposition
`h(X) = h_0(X) + X^{h-1} · h_1(X)` and a FRI interaction on
`h_0(X), h_1(X)`. We model the verifier's view as the opened mask values
`R(z)|_{z ∈ Q_D}` together with the two FRI component messages `h_0, h_1`.

The FRI layer is entirely deterministic given the batched polynomial `h(X)`:
any admissible decomposition of `h(X)` into `h_0, h_1` (the paper notes the
decomposition is not unique, but any choice is admissible) yields the same
view law for two witness families whose pre-FRI transcripts agree. Hence the
full verifier view is witness-independent. -/

/-- The Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) FRI verifier
view: the opened mask values on `Q_D` and the two FRI component messages
`h_0(X), h_1(X) ∈ F[X]^{< |H|}`. -/
-- span: paper=prot:batchFRI
structure Protocol2FRIView
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (Q_D : Finset (ZMod p)) where
  /-- The mask values `R(z)` for `z ∈ Q_D`, embedded in the extension field. -/
  mask_evals : Q_D → GaloisField p e
  /-- The first FRI component message `h_0(X)`. -/
  h0 : Polynomial (GaloisField p e)
  /-- The second FRI component message `h_1(X)`. -/
  h1 : Polynomial (GaloisField p e)

noncomputable instance protocol2FRIViewMeasurableSpace
    {Q_D : Finset (ZMod p)} :
    MeasurableSpace (Protocol2FRIView p e Q_D) :=
  ⊤

noncomputable instance protocol2FRIViewDiscreteMeasurableSpace
    {Q_D : Finset (ZMod p)} :
    DiscreteMeasurableSpace (Protocol2FRIView p e Q_D) where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- A deterministic Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
FRI decomposition: from the batched polynomial `h(X)`, produce the component
messages `h_0(X), h_1(X)` subject to `h(X) = h_0(X) + X^{h-1} · h_1(X)`.

The paper allows any admissible decomposition; this structure packages one
such deterministic choice together with its defining identity. -/
structure Protocol2FRIDecomposition
    (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)]
    (hdeg : ℕ) where
  /-- The first component `h_0(X)` extracted from a batched polynomial. -/
  h0 : Polynomial (GaloisField p e) → Polynomial (GaloisField p e)
  /-- The second component `h_1(X)` extracted from a batched polynomial. -/
  h1 : Polynomial (GaloisField p e) → Polynomial (GaloisField p e)
  /-- The decomposition identity `h(X) = h_0(X) + X^{hdeg-1} · h_1(X)`. -/
  h_decomp : ∀ h : Polynomial (GaloisField p e),
    h = h0 h + Polynomial.X ^ (hdeg - 1) * h1 h

/-- The deterministic Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
transcript map: from the pre-FRI mask+batch transcript to the FRI verifier
view, using a fixed FRI decomposition. -/
def protocol2FRITranscriptMap
    (Q_D : Finset (ZMod p))
    (decomp : Protocol2FRIDecomposition p e hdeg) :
    MaskBatchTranscript p e Q_D → Protocol2FRIView p e Q_D :=
  fun t =>
    { mask_evals := t.mask_evals
      h0 := decomp.h0 t.batch_poly
      h1 := decomp.h1 t.batch_poly }

/-- Normalized Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) FRI
verifier-view law induced by the mask source. -/
def protocol2FRIViewProbabilityMeasure
    (Q_D : Finset (ZMod p))
    (batchPart : Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e hdeg) :
    Measure (Protocol2FRIView p e Q_D) :=
  Measure.map
    (protocol2FRITranscriptMap (p := p) (e := e) (hdeg := hdeg) Q_D decomp)
    (paperMaskBatchTranscriptProbabilityMeasure
      (p := p) (e := e) (H := H) (hdeg := hdeg) Q_D batchPart)

/-- Full-verifier-view form of Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
Lemma 2 (Decoupling Lemma), normalized probability version. -/
-- span: paper=lem:decoupling
theorem protocol2FRIViewProbabilityMeasure_eq_of_protocol2_inputs
    {m M : ℕ}
    {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)}
    (lambda : GaloisField p e)
    (data : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat)
    (data' : Protocol2DeepQuotientData
      (p := p) (e := e) (m := m) (M := M) points values w_hat')
    (decomp : Protocol2FRIDecomposition p e hdeg)
    (h_w_deg : ∀ i, (w_hat i).natDegree < H.card + hdeg)
    (h_w_deg' : ∀ i, (w_hat' i).natDegree < H.card + hdeg)
    (h_budget_pos : 2 ≤ H.card + hdeg)
    (h_qd_disjoint : ∀ x : Q_D, ∀ j : Fin m,
      algebraMap (ZMod p) (GaloisField p e) x.1 ≠ points j)
    (h_qd_witness_eval : ∀ i : Fin M, ∀ x : Q_D,
      (w_hat i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1) =
        (w_hat' i).eval₂ (algebraMap (ZMod p) (GaloisField p e))
          (algebraMap (ZMod p) (GaloisField p e) x.1)) :
    protocol2FRIViewProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data) decomp =
      protocol2FRIViewProbabilityMeasure (p := p) (e := e) (H := H) (hdeg := hdeg)
        Q_D (protocol2DeepQuotientBatchPart (p := p) (e := e) lambda data') decomp := by
  unfold protocol2FRIViewProbabilityMeasure
  rw [paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_inputs
    (p := p) (e := e) (H := H) (hdeg := hdeg) (Q_D := Q_D)
    lambda data data' h_w_deg h_w_deg' h_budget_pos h_qd_disjoint h_qd_witness_eval]

end Protocol2FRIView

end ZkStarks
