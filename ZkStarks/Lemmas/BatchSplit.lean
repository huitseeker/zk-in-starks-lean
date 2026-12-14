module
public import ZkStarks.Framework.IdealOraclePMF
public section
@[expose] section

noncomputable section
open Polynomial
namespace ZkStarks.BatchSplit

variable {F : Type*} [Field F] {N k : ℕ}

/-- The high part starts at exponent N in the batch, but its oracle uses
the shift k - 1 - N. The extra power of X accounts for the overlap. -/
def low (N : ℕ) (B : F[X]) := B %ₘ (X ^ N)
def high (N k : ℕ) (B : F[X]) := X ^ (N - (k - 1 - N)) * (B /ₘ (X ^ N))

theorem split (fit : k - 1 ≤ 2 * N) (B : F[X]) (hb : B.degree < (k - 1 : ℕ)) :
    low N B + X ^ (k - 1 - N) * high N k B = B ∧
    (low N B).degree < N ∧ (high N k B).degree < N := by
  have hlow : (low N B).degree < N := by
    simpa only [low, degree_X_pow] using degree_modByMonic_lt B (monic_X_pow N)
  have he : low N B + X ^ (k - 1 - N) * high N k B = B := by
    rw [high, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k - 1 - N ≤ N)]
    exact modByMonic_add_div _ _
  refine ⟨he, hlow, ?_⟩
  have ht : (X ^ (k - 1 - N) * high N k B).degree < ((k - 1 - N + N : ℕ) : WithBot ℕ) := by
    rw [show X ^ (k - 1 - N) * high N k B = B - low N B from eq_sub_of_add_eq' he]
    exact (degree_sub_le _ _).trans_lt (max_lt
      (hb.trans_le (by exact_mod_cast (show k - 1 ≤ k - 1 - N + N by omega)))
      (hlow.trans_le (by exact_mod_cast Nat.le_add_left N (k - 1 - N))))
  by_cases hz : high N k B = 0
  · simp [hz]
  rw [degree_mul, degree_X_pow, degree_eq_natDegree hz] at ht
  rw [degree_eq_natDegree hz]
  have hn : k - 1 - N + (high N k B).natDegree < k - 1 - N + N := by exact_mod_cast ht
  exact_mod_cast Nat.lt_of_add_lt_add_left hn

/-- The verifier reads both split oracles at each position in the first
fold. The index type can include repetitions and the entire folding coset. -/
def reads {J : Type*} (N k : ℕ) (positions : J → F) (B : F[X]) (j : J) :=
  ((low N B).eval (positions j), (high N k B).eval (positions j))

theorem reads_eq {J : Type*} (fit : k - 1 ≤ 2 * N) (positions : J → F)
    (B : F[X]) (hb : B.degree < (k - 1 : ℕ)) (j : J) :
    (reads N k positions B j).1 + positions j ^ (k - 1 - N) *
      (reads N k positions B j).2 = B.eval (positions j) := by
  simpa only [reads, eval_add, eval_mul, eval_pow, eval_X] using
    congrArg (Polynomial.eval (positions j)) (split fit B hb).1

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H T : Finset (ZMod p)} {h m : ℕ} {I : Type*} [Fintype I]

/-- Use the same degree parameter as the batch mask in each ideal experiment.
It is h for the toy protocol, the ceiling increment for residue components,
that increment plus hp for canonical blocks, and max ((d+1)h) hp for Lagrange. -/
theorem masked (fit : H.card + h - 1 ≤ 2 * H.card)
    (beta : GaloisField p e) (family : I → Fin m) (points : I → GaloisField p e)
    (polys : Fin m → Polynomial (GaloisField p e))
    (hp : ∀ i, (polys i).degree < H.card + h)
    (R : ExtensionMaskPolynomialSource p e (H.card + h - 1)) :
    let B := (paperMaskBatchTranscriptMap (H := H) (hdeg := h) T
      (protocol2ClaimBatch beta family points polys) R).batch_poly
    low H.card B + X ^ (H.card + h - 1 - H.card) * high H.card (H.card + h) B = B ∧
      (low H.card B).degree < H.card ∧ (high H.card (H.card + h) B).degree < H.card :=
  split fit _ (mem_degreeLT.mp ((degreeLT _ _).add_mem R.property
    (protocol2ClaimBatch_mem_degreeLT beta family points polys hp)))

/-- Lemma 2 with the actual mask reads retained alongside all first-fold
reads. Only the original FRI positions have to avoid the claim points. -/
theorem law {J : Type*} (positions : J → GaloisField p e)
    (Q : Fin m → Finset (GaloisField p e)) (hQ : ∀ i, (Q i).card ≤ H.card + h)
    (beta : GaloisField p e) (family : I → Fin m) (points : I → GaloisField p e)
    (hpoints : ∀ j, points j ∈ Q (family j))
    (hT : ∀ i x, x ∈ T → algebraMap (ZMod p) (GaloisField p e) x ∈ Q i)
    (safe : ∀ (x : T) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points j)
    (polys : Fin m → Polynomial (GaloisField p e))
    (values : (i : Fin m) → Q i → GaloisField p e)
    (hp : ∀ i, (polys i).degree < H.card + h)
    (hv : ∀ i z, (polys i).eval z.val = values i z) :
    let view := fun b : MaskBatchTranscript p e T =>
      (b.mask_evals, reads H.card (H.card + h) positions b.batch_poly)
    (IdealOraclePMF.batchLaw (H := H) (hdeg := h) T
      (protocol2ClaimBatch beta family points polys)).map view =
    (IdealOraclePMF.batchLaw (H := H) (hdeg := h) T
      (protocol2ClaimBatch beta family points (protocol2ClaimSurrogates Q values))).map view := by
  rw [IdealOraclePMF.batchLaw_eq_surrogates (H := H) (hdeg := h) Q hQ T beta
    family points hpoints hT safe polys values hp hv]

/-- Outside the fit bound the coefficient of degree N is unreachable.
The monomial at this degree is still a legal batch. -/
theorem obstruction (large : 2 * N < k - 1) :
    (X ^ N : F[X]).degree < (k - 1 : ℕ) ∧
    ∀ L U : F[X], L.degree < N → L + X ^ (k - 1 - N) * U ≠ X ^ N := by
  constructor
  · rw [degree_X_pow]
    exact_mod_cast (show N < k - 1 by omega)
  intro L U hl he
  have h := congrArg (fun B : F[X] => B.coeff N) he
  have shift : ¬ k - 1 - N ≤ N := by omega
  simp only [coeff_add, coeff_eq_zero_of_degree_lt hl, coeff_X_pow_mul',
    ite_eq_right shift, zero_add, coeff_X_pow_self, zero_ne_one] at h

end ZkStarks.BatchSplit
