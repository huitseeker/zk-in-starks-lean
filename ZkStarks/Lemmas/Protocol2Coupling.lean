module
public import ZkStarks.Lemmas.Decoupling
public import ZkStarks.Lemmas.CanonicalMasking
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory

namespace ZkStarks

instance maskBatchTranscriptCountable
    {p e : ℕ} [Fact p.Prime] [Fact (e > 0)] (Q_D : Finset (ZMod p)) :
    Countable (MaskBatchTranscript p e Q_D) := by
  have hinj : Function.Injective
      (fun t : MaskBatchTranscript p e Q_D => (t.mask_evals, t.batch_poly)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  exact hinj.countable

/-! Protocol 2 batching for extension-field polynomial families, including
both witness and quotient oracles. The DEEP quotients are computed directly
from the polynomials. Matching values give a genuine Lemma 2 translation of
the full batch polynomial, rather than a continuation of opening values. -/

section Algebra

variable {F : Type*} [Field F] {m k B : ℕ}

def protocol2FamilyQuotient (f : Polynomial F) (z : F) : Polynomial F :=
  f /ₘ (Polynomial.X - Polynomial.C z)

lemma protocol2FamilyQuotient_identity (f : Polynomial F) (z : F) :
    (Polynomial.X - Polynomial.C z) * protocol2FamilyQuotient f z =
      f - Polynomial.C (f.eval z) := by
  have h := Polynomial.modByMonic_add_div f (Polynomial.X - Polynomial.C z)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  exact eq_sub_iff_add_eq.mpr (by simpa only [protocol2FamilyQuotient, add_comm] using h)

lemma protocol2FamilyQuotient_eval_eq
    (f f' : Polynomial F) (z x : F) (hx : x ≠ z)
    (hdeep : f.eval z = f'.eval z) (hfri : f.eval x = f'.eval x) :
    (protocol2FamilyQuotient f z).eval x = (protocol2FamilyQuotient f' z).eval x := by
  have h := congrArg (fun q : Polynomial F => q.eval x) (protocol2FamilyQuotient_identity f z)
  have h' := congrArg (fun q : Polynomial F => q.eval x) (protocol2FamilyQuotient_identity f' z)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h h'
  exact mul_left_cancel₀ (sub_ne_zero.mpr hx) (by rw [h, h', hdeep, hfri])

lemma protocol2FamilyQuotient_degree (f : Polynomial F) (z : F)
    (hf : f.degree < B) : (protocol2FamilyQuotient f z).degree < (B - 1 : ℕ) := by
  by_cases hz : protocol2FamilyQuotient f z = 0
  · rw [hz, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hf0 : f ≠ 0 := by
    intro h
    exact hz (by simp [protocol2FamilyQuotient, h])
  have hge : (Polynomial.X - Polynomial.C z).degree ≤ f.degree :=
    le_of_not_gt (fun h => hz ((Polynomial.divByMonic_eq_zero_iff
      (Polynomial.monic_X_sub_C z)).mpr h))
  have hadd := Polynomial.degree_add_divByMonic (Polynomial.monic_X_sub_C z) hge
  change _ + (protocol2FamilyQuotient f z).degree = _ at hadd
  rw [Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hf0,
    Polynomial.degree_eq_natDegree hz] at hadd
  rw [Polynomial.degree_eq_natDegree hf0] at hf
  have hn : 1 + (protocol2FamilyQuotient f z).natDegree = f.natDegree := by exact_mod_cast hadd
  have hB : f.natDegree < B := by exact_mod_cast hf
  rw [Polynomial.degree_eq_natDegree hz]
  exact_mod_cast (show (protocol2FamilyQuotient f z).natDegree < B - 1 by omega)

/-- The paper's batching exponents, with zero-based indices for both families
and the ordered list of DEEP queries. -/
def protocol2FamilyBatch (lambda : F) (points : Fin k → F)
    (polynomials : Fin m → Polynomial F) : Polynomial F :=
  ∑ i, (lambda ^ (k * i.val)) •
    ∑ j, (lambda ^ (j.val + 1)) • protocol2FamilyQuotient (polynomials i) (points j)

lemma protocol2FamilyBatch_mem_degreeLT
    (lambda : F) (points : Fin k → F) (polynomials : Fin m → Polynomial F)
    (hdegree : ∀ i, (polynomials i).degree < B) :
    protocol2FamilyBatch lambda points polynomials ∈ Polynomial.degreeLT F (B - 1) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Polynomial.mem_degreeLT.mpr (protocol2FamilyQuotient_degree _ _ (hdegree i))

lemma protocol2FamilyBatch_eval_eq
    (lambda : F) (points : Fin k → F)
    (polynomials polynomials' : Fin m → Polynomial F) (x : F)
    (hsafe : ∀ j, x ≠ points j)
    (hdeep : ∀ i j, (polynomials i).eval (points j) = (polynomials' i).eval (points j))
    (hfri : ∀ i, (polynomials i).eval x = (polynomials' i).eval x) :
    (protocol2FamilyBatch lambda points polynomials).eval x =
      (protocol2FamilyBatch lambda points polynomials').eval x := by
  simp only [protocol2FamilyBatch, Polynomial.eval_finsetSum, Polynomial.eval_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact protocol2FamilyQuotient_eval_eq _ _ _ _ (hsafe j) (hdeep i j) (hfri i)

/-- Simulator polynomials constructed from claimed openings alone. -/
def protocol2Surrogates (Q : Finset F) (values : Fin m → Q → F)
    (i : Fin m) : Polynomial F :=
  Lagrange.interpolate (Finset.univ : Finset Q) Subtype.val (values i)

lemma protocol2Surrogates_eval (Q : Finset F) (values : Fin m → Q → F)
    (i : Fin m) (z : Q) :
    (protocol2Surrogates Q values i).eval z.val = values i z :=
  Lagrange.eval_interpolate_at_node (values i)
    (fun _ _ _ _ h => Subtype.ext h) (Finset.mem_univ z)

lemma protocol2Surrogates_degree (Q : Finset F) (hQ : Q.card ≤ B)
    (values : Fin m → Q → F) (i : Fin m) :
    (protocol2Surrogates Q values i).degree < B := by
  have h := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset Q))
    (v := (Subtype.val : Q → F)) (r := values i)
    (show Set.InjOn (Subtype.val : Q → F) (Finset.univ : Finset Q) from
      fun _ _ _ _ h => Subtype.ext h)
  apply h.trans_le
  exact_mod_cast (show (Finset.univ : Finset Q).card ≤ B by simpa using hQ)

end Algebra

section Coupling

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg m k : ℕ}

/-- Lemma 2 for the actual batch of an arbitrary extension-field family.
The source includes quotient components as well as embedded witness polynomials. -/
theorem protocol2FamilyMaskLaw_eq
    (Q_D : Finset (ZMod p)) (lambda : GaloisField p e)
    (points : Fin k → GaloisField p e)
    (polynomials polynomials' : Fin m → Polynomial (GaloisField p e))
    (hdegree : ∀ i, (polynomials i).degree < H.card + hdeg)
    (hdegree' : ∀ i, (polynomials' i).degree < H.card + hdeg)
    (hsafe : ∀ (x : Q_D) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points j)
    (hdeep : ∀ i j, (polynomials i).eval (points j) = (polynomials' i).eval (points j))
    (hfri : ∀ i (x : Q_D),
      (polynomials i).eval (algebraMap (ZMod p) (GaloisField p e) x.val) =
        (polynomials' i).eval (algebraMap (ZMod p) (GaloisField p e) x.val)) :
    paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
        (protocol2FamilyBatch lambda points polynomials) =
      paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
        (protocol2FamilyBatch lambda points polynomials') := by
  let delta : ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) :=
    ⟨protocol2FamilyBatch lambda points polynomials - protocol2FamilyBatch lambda points polynomials',
      (Polynomial.degreeLT (GaloisField p e) (H.card + hdeg - 1)).sub_mem
        (protocol2FamilyBatch_mem_degreeLT lambda points polynomials hdegree)
        (protocol2FamilyBatch_mem_degreeLT lambda points polynomials' hdegree')⟩
  apply paperMaskBatchTranscriptProbabilityMeasure_eq_of_bounded_vanishing_difference
    Q_D _ _ delta rfl
  intro x
  change Polynomial.eval _ (protocol2FamilyBatch lambda points polynomials -
    protocol2FamilyBatch lambda points polynomials') = 0
  rw [Polynomial.eval_sub, protocol2FamilyBatch_eval_eq lambda points polynomials polynomials'
    _ (hsafe x) hdeep (fun i => hfri i x), sub_self]

lemma extensionMaskPolynomialSourceProbabilityMeasure_isProbabilityMeasure (B : ℕ) :
    IsProbabilityMeasure (extensionMaskPolynomialSourceProbabilityMeasure (p := p) (e := e) B) := by
  constructor
  rw [extensionMaskPolynomialSourceProbabilityMeasure, smul_apply]
  simp only [Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (by exact_mod_cast (Fintype.card_ne_zero (α := ExtensionMaskPolynomialSource p e B)))
    (ENNReal.natCast_ne_top _)

lemma paperMaskBatchTranscriptProbabilityMeasure_isProbabilityMeasure
    (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
    IsProbabilityMeasure
      (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D batchPart) := by
  let := extensionMaskPolynomialSourceProbabilityMeasure_isProbabilityMeasure
    (p := p) (e := e) (H.card + hdeg - 1)
  unfold paperMaskBatchTranscriptProbabilityMeasure
  infer_instance

variable {S V : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Honest sampling keeps the full oracle family and its observations coupled.
The batch is computed from that family after the oracles have been fixed. -/
def protocol2CoupledLaw
    (Q_D : Finset (ZMod p)) (lambda : GaloisField p e) (points : Fin k → GaloisField p e)
    (mu : Measure S) (observe : S → V) (polynomials : S → Fin m → Polynomial (GaloisField p e)) :=
  mu.bind fun s => Measure.map (fun batch => (observe s, batch))
    (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
      (protocol2FamilyBatch lambda points (polynomials s)))

omit [DiscreteMeasurableSpace V] in
lemma protocol2CoupledLaw_isProbabilityMeasure
    (Q_D : Finset (ZMod p)) (lambda : GaloisField p e) (points : Fin k → GaloisField p e)
    (mu : Measure S) [IsProbabilityMeasure mu] (observe : S → V)
    (polynomials : S → Fin m → Polynomial (GaloisField p e)) :
    IsProbabilityMeasure (protocol2CoupledLaw (H := H) (hdeg := hdeg)
      Q_D lambda points mu observe polynomials) := by
  unfold protocol2CoupledLaw
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with s
  let := paperMaskBatchTranscriptProbabilityMeasure_isProbabilityMeasure (H := H) (hdeg := hdeg)
    Q_D (protocol2FamilyBatch lambda points (polynomials s))
  infer_instance

/-- Lemma 2 factors the honest joint law through the observed openings. The
simulator interpolates its own polynomials and receives no matching family as
an input. The entire masked batch, including its correlations with mask
openings, has the same law. -/
theorem protocol2CoupledLaw_factor
    (Q : Finset (GaloisField p e)) (hQ : Q.card ≤ H.card + hdeg)
    (Q_D : Finset (ZMod p)) (lambda : GaloisField p e)
    (points : Fin k → GaloisField p e)
    (hpoints : ∀ j, points j ∈ Q)
    (hQD : ∀ x ∈ Q_D, algebraMap (ZMod p) (GaloisField p e) x ∈ Q)
    (hsafe : ∀ (x : Q_D) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points j)
    (mu : Measure S) (observe : S → V)
    (polynomials : S → Fin m → Polynomial (GaloisField p e))
    (values : V → Fin m → Q → GaloisField p e)
    (hdegree : ∀ s i, (polynomials s i).degree < H.card + hdeg)
    (hvalues : ∀ s i z, (polynomials s i).eval z.val = values (observe s) i z) :
    protocol2CoupledLaw (H := H) (hdeg := hdeg) Q_D lambda points mu observe polynomials =
      (Measure.map observe mu).bind (fun v => Measure.map (fun batch => (v, batch))
        (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
          (protocol2FamilyBatch lambda points (protocol2Surrogates Q (values v))))) := by
  unfold protocol2CoupledLaw
  calc
    _ = mu.bind (fun s => Measure.map (fun batch => (observe s, batch))
        (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
          (protocol2FamilyBatch lambda points (protocol2Surrogates Q (values (observe s)))))) := by
      apply Measure.bind_congr_right
      filter_upwards [] with s
      rw [protocol2FamilyMaskLaw_eq Q_D lambda points (polynomials s)
        (protocol2Surrogates Q (values (observe s))) (hdegree s)
        (protocol2Surrogates_degree Q hQ _) hsafe]
      · intro i j
        rw [protocol2Surrogates_eval Q _ i ⟨points j, hpoints j⟩]
        exact hvalues s i ⟨points j, hpoints j⟩
      · intro i x
        rw [protocol2Surrogates_eval Q _ i ⟨_, hQD x.val x.property⟩]
        exact hvalues s i ⟨_, hQD x.val x.property⟩
    _ = _ := by
      unfold Measure.bind
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl

end Coupling

section OracleOrder

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg m k : ℕ}
variable {S Coins T : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins] [MeasurableSpace T]
variable {V : Coins → Type*} [∀ c, MeasurableSpace (V c)]

/-- Honest oracle order: sample the full prover state and the mask polynomial
before any of the independent verifier choices. Query sets and batching
challenges can vary with those choices. -/
def protocol2PreQueryLaw
    (Q_D : Coins → Finset (ZMod p)) (lambda : Coins → GaloisField p e)
    (points : Coins → Fin k → GaloisField p e)
    (mu : Measure S) (coins : Measure Coins)
    (observe : ∀ c, S → V c) (polynomials : S → Fin m → Polynomial (GaloisField p e))
    (render : ∀ c, V c × MaskBatchTranscript p e (Q_D c) → T) : Measure T :=
  mu.bind fun s =>
    (extensionMaskPolynomialSourceProbabilityMeasure (p := p) (e := e)
      (H.card + hdeg - 1)).bind fun R =>
        coins.bind fun c => Measure.dirac (render c (observe c s,
          paperMaskBatchTranscriptMap (H := H) (hdeg := hdeg) (Q_D c)
            (protocol2FamilyBatch (lambda c) (points c) (polynomials s)) R))

omit [∀ c, MeasurableSpace (V c)] in
theorem protocol2PreQueryLaw_map
    {Next : Type*} [MeasurableSpace Next]
    (Q_D : Coins → Finset (ZMod p)) (lambda : Coins → GaloisField p e)
    (points : Coins → Fin k → GaloisField p e)
    (mu : Measure S) (coins : Measure Coins)
    (observe : ∀ c, S → V c) (polynomials : S → Fin m → Polynomial (GaloisField p e))
    (render : ∀ c, V c × MaskBatchTranscript p e (Q_D c) → T)
    (f : T → Next) (hf : Measurable f) :
    Measure.map f (protocol2PreQueryLaw (H := H) (hdeg := hdeg)
      Q_D lambda points mu coins observe polynomials render) =
      protocol2PreQueryLaw (H := H) (hdeg := hdeg)
        Q_D lambda points mu coins observe polynomials (fun c v => f (render c v)) := by
  unfold protocol2PreQueryLaw
  rw [Measure.map_bind Measurable.of_discrete.aemeasurable hf.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with s
  rw [Measure.map_bind Measurable.of_discrete.aemeasurable hf.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with R
  rw [Measure.map_bind Measurable.of_discrete.aemeasurable hf.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with c
  exact Measure.map_dirac' hf _

/-- Independence permits presampling verifier choices in the simulator. This
identity does not change when the honest prover fixes either oracle. -/
theorem protocol2PreQueryLaw_eq_conditional
    [Countable S] [Countable Coins]
    (Q_D : Coins → Finset (ZMod p)) (lambda : Coins → GaloisField p e)
    (points : Coins → Fin k → GaloisField p e)
    (mu : Measure S) [IsProbabilityMeasure mu] (coins : Measure Coins) [IsProbabilityMeasure coins]
    (observe : ∀ c, S → V c) (polynomials : S → Fin m → Polynomial (GaloisField p e))
    (render : ∀ c, V c × MaskBatchTranscript p e (Q_D c) → T)
    (hrender : ∀ c, Measurable (render c)) :
    protocol2PreQueryLaw (H := H) (hdeg := hdeg) Q_D lambda points mu coins observe polynomials render =
      coins.bind (fun c => Measure.map (render c)
        (protocol2CoupledLaw (H := H) (hdeg := hdeg) (Q_D c) (lambda c) (points c)
          mu (observe c) polynomials)) := by
  let := extensionMaskPolynomialSourceProbabilityMeasure_isProbabilityMeasure
    (p := p) (e := e) (H.card + hdeg - 1)
  unfold protocol2PreQueryLaw
  conv_lhs =>
    enter [2, s]
    rw [Measure.bind_comm Measurable.of_discrete]
  rw [Measure.bind_comm Measurable.of_discrete]
  apply Measure.bind_congr_right
  filter_upwards [] with c
  rw [protocol2CoupledLaw,
    Measure.map_bind Measurable.of_discrete.aemeasurable (hrender c).aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with s
  rw [paperMaskBatchTranscriptProbabilityMeasure,
    Measure.map_map (hrender c) Measurable.of_discrete,
    Measure.map_map ((hrender c).comp Measurable.of_discrete) Measurable.of_discrete,
    Measure.bind_dirac_eq_map _ Measurable.of_discrete]
  rfl

end OracleOrder

section StagedOracles

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg m k : ℕ}
variable {S Early Coins T : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace Early] [DiscreteMeasurableSpace Early]
variable [MeasurableSpace Coins] [MeasurableSpace T]
variable {V : Early → Coins → Type*}

/-- Prover randomness precedes the AIR challenge. The resulting polynomial
family and mask R precede later independent batching challenges and queries. -/
def protocol2StagedLaw
    (Q_D : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (points : Early → Coins → Fin k → GaloisField p e)
    (mu : Measure S) (early : Measure Early) (coins : Early → Measure Coins)
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e))
    (render : ∀ a c, V a c × MaskBatchTranscript p e (Q_D a c) → T) : Measure T :=
  mu.bind fun s => early.bind fun a =>
    (extensionMaskPolynomialSourceProbabilityMeasure (p := p) (e := e)
      (H.card + hdeg - 1)).bind fun R =>
        (coins a).bind fun c => Measure.dirac (render a c (observe a c s,
          paperMaskBatchTranscriptMap (H := H) (hdeg := hdeg) (Q_D a c)
            (protocol2FamilyBatch (lambda a c) (points a c) (polynomials a s)) R))

theorem protocol2StagedLaw_eq_conditionals
    [Countable S] [Countable Early]
    (Q_D : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (points : Early → Coins → Fin k → GaloisField p e)
    (mu : Measure S) [IsProbabilityMeasure mu]
    (early : Measure Early) [IsProbabilityMeasure early] (coins : Early → Measure Coins)
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e))
    (render : ∀ a c, V a c × MaskBatchTranscript p e (Q_D a c) → T) :
    protocol2StagedLaw (H := H) (hdeg := hdeg) Q_D lambda points mu early coins observe polynomials render =
      early.bind (fun a => protocol2PreQueryLaw (H := H) (hdeg := hdeg)
        (Q_D a) (lambda a) (points a) mu (coins a) (observe a) (polynomials a) (render a)) := by
  unfold protocol2StagedLaw protocol2PreQueryLaw
  rw [Measure.bind_comm Measurable.of_discrete]

end StagedOracles
end ZkStarks
