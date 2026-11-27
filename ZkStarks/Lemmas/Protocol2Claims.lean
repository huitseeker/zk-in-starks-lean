module
public import ZkStarks.Lemmas.Protocol2Coupling
public section
@[expose] section

noncomputable section
open scoped BigOperators Classical
open Polynomial MeasureTheory

namespace ZkStarks

section Algebra

variable {F I : Type*} [Field F] [Fintype I] {m B : ℕ}

/-- Each batch claim selects its own oracle and evaluation point. A fixed
enumeration assigns distinct batching powers, starting at one. -/
def protocol2ClaimBatch (lambda : F) (family : I → Fin m) (points : I → F)
    (polynomials : Fin m → Polynomial F) : Polynomial F :=
  ∑ j, lambda ^ ((Fintype.equivFin I j).val + 1) •
    protocol2FamilyQuotient (polynomials (family j)) (points j)

lemma protocol2ClaimBatch_mem_degreeLT
    (lambda : F) (family : I → Fin m) (points : I → F)
    (polynomials : Fin m → Polynomial F)
    (hdegree : ∀ i, (polynomials i).degree < B) :
    protocol2ClaimBatch lambda family points polynomials ∈ Polynomial.degreeLT F (B - 1) := by
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Polynomial.mem_degreeLT.mpr (protocol2FamilyQuotient_degree _ _ (hdegree (family j)))

lemma protocol2ClaimBatch_eval_eq
    (lambda : F) (family : I → Fin m) (points : I → F)
    (polynomials polynomials' : Fin m → Polynomial F) (x : F)
    (hsafe : ∀ j, x ≠ points j)
    (hdeep : ∀ j, (polynomials (family j)).eval (points j) =
      (polynomials' (family j)).eval (points j))
    (hfri : ∀ i, (polynomials i).eval x = (polynomials' i).eval x) :
    (protocol2ClaimBatch lambda family points polynomials).eval x =
      (protocol2ClaimBatch lambda family points polynomials').eval x := by
  simp only [protocol2ClaimBatch, Polynomial.eval_finsetSum, Polynomial.eval_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact protocol2FamilyQuotient_eval_eq _ _ _ _ (hsafe j) (hdeep j) (hfri (family j))

/-- Interpolate each oracle on its own required query set. Shifted witness
claims and powered FFT claims need not belong to every oracle's domain. -/
def protocol2ClaimSurrogates (Q : Fin m → Finset F)
    (values : (i : Fin m) → Q i → F) (i : Fin m) : Polynomial F :=
  Lagrange.interpolate (Finset.univ : Finset (Q i)) Subtype.val (values i)

lemma protocol2ClaimSurrogates_eval (Q : Fin m → Finset F)
    (values : (i : Fin m) → Q i → F) (i : Fin m) (z : Q i) :
    (protocol2ClaimSurrogates Q values i).eval z.val = values i z :=
  Lagrange.eval_interpolate_at_node (values i)
    (fun _ _ _ _ h => Subtype.ext h) (Finset.mem_univ z)

lemma protocol2ClaimSurrogates_degree (Q : Fin m → Finset F)
    (hQ : ∀ i, (Q i).card ≤ B) (values : (i : Fin m) → Q i → F) (i : Fin m) :
    (protocol2ClaimSurrogates Q values i).degree < B := by
  have h := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Q i)))
    (v := (Subtype.val : Q i → F)) (r := values i)
    (show Set.InjOn (Subtype.val : Q i → F) (Finset.univ : Finset (Q i)) from
      fun _ _ _ _ h => Subtype.ext h)
  apply h.trans_le
  exact_mod_cast (show (Finset.univ : Finset (Q i)).card ≤ B by simpa using hQ i)

end Algebra

section Coupling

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
  let delta : ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) :=
    ⟨protocol2ClaimBatch lambda family points polynomials -
      protocol2ClaimBatch lambda family points polynomials',
      (Polynomial.degreeLT (GaloisField p e) (H.card + hdeg - 1)).sub_mem
        (protocol2ClaimBatch_mem_degreeLT lambda family points polynomials hdegree)
        (protocol2ClaimBatch_mem_degreeLT lambda family points polynomials' hdegree')⟩
  apply paperMaskBatchTranscriptProbabilityMeasure_eq_of_bounded_vanishing_difference
    Q_D _ _ delta rfl
  intro x
  change Polynomial.eval _ (protocol2ClaimBatch lambda family points polynomials -
    protocol2ClaimBatch lambda family points polynomials') = 0
  rw [Polynomial.eval_sub, protocol2ClaimBatch_eval_eq lambda family points polynomials polynomials'
    _ (hsafe x) hdeep (fun i => hfri i x), sub_self]

variable {S V : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

def protocol2ClaimCoupledLaw
    (Q_D : Finset (ZMod p)) (lambda : GaloisField p e)
    (family : I → Fin m) (points : I → GaloisField p e)
    (mu : Measure S) (observe : S → V)
    (polynomials : S → Fin m → Polynomial (GaloisField p e)) :=
  mu.bind fun s => Measure.map (fun batch => (observe s, batch))
    (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
      (protocol2ClaimBatch lambda family points (polynomials s)))

/-- Factor the coupled actual polynomial source through its observations.
The simulator constructs its own per-oracle interpolants. -/
theorem protocol2ClaimCoupledLaw_factor
    (Q : Fin m → Finset (GaloisField p e)) (hQ : ∀ i, (Q i).card ≤ H.card + hdeg)
    (Q_D : Finset (ZMod p)) (lambda : GaloisField p e)
    (family : I → Fin m) (points : I → GaloisField p e)
    (hpoints : ∀ j, points j ∈ Q (family j))
    (hQD : ∀ i x, x ∈ Q_D → algebraMap (ZMod p) (GaloisField p e) x ∈ Q i)
    (hsafe : ∀ (x : Q_D) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points j)
    (mu : Measure S) (observe : S → V)
    (polynomials : S → Fin m → Polynomial (GaloisField p e))
    (values : V → (i : Fin m) → Q i → GaloisField p e)
    (hdegree : ∀ s i, (polynomials s i).degree < H.card + hdeg)
    (hvalues : ∀ s i z, (polynomials s i).eval z.val = values (observe s) i z) :
    protocol2ClaimCoupledLaw (H := H) (hdeg := hdeg) Q_D lambda family points mu observe polynomials =
      (Measure.map observe mu).bind (fun v => Measure.map (fun batch => (v, batch))
        (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
          (protocol2ClaimBatch lambda family points (protocol2ClaimSurrogates Q (values v))))) := by
  unfold protocol2ClaimCoupledLaw
  calc
    _ = mu.bind (fun s => Measure.map (fun batch => (observe s, batch))
        (paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) Q_D
          (protocol2ClaimBatch lambda family points (protocol2ClaimSurrogates Q (values (observe s)))))) := by
      apply Measure.bind_congr_right
      filter_upwards [] with s
      rw [protocol2ClaimMaskLaw_eq Q_D lambda family points (polynomials s)
        (protocol2ClaimSurrogates Q (values (observe s))) (hdegree s)
        (protocol2ClaimSurrogates_degree Q hQ _) hsafe]
      · intro j
        rw [protocol2ClaimSurrogates_eval Q _ (family j) ⟨points j, hpoints j⟩]
        exact hvalues s (family j) ⟨points j, hpoints j⟩
      · intro i x
        rw [protocol2ClaimSurrogates_eval Q _ i ⟨_, hQD i x.val x.property⟩]
        exact hvalues s i ⟨_, hQD i x.val x.property⟩
    _ = _ := by
      unfold Measure.bind
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl

end Coupling
end ZkStarks
