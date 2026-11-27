module
public import ZkStarks.Lemmas.Decoupling
public import ZkStarks.Lemmas.CanonicalMasking
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory

namespace ZkStarks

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

end Coupling
end ZkStarks
