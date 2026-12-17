module
public import ZkStarks.Lemmas.Protocol2Claims
public import ZkStarks.Prob.Finite
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.NodupEquivFin
public section
@[expose] section

noncomputable section

namespace ZkStarks.IdealOraclePMF

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type*} [Fintype I]

section Draws

variable {A : Type*} [DecidableEq A] {n : ℕ}

/-- Keep the full tuple in the verifier coins. Interpolation sees its image. -/
def support (z : Fin n → A) := Finset.univ.image z

def ordered (z : Fin n → A) (j : Fin n) : support z :=
  ⟨z j, Finset.mem_image_of_mem z (Finset.mem_univ j)⟩

lemma support_card (z : Fin n → A) : (support z).card ≤ n :=
  Finset.card_image_le.trans (by simp)

lemma ordered_surjective (z : Fin n → A) : Function.Surjective (ordered z) := by
  intro x
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.property
  exact ⟨j, Subtype.ext hj⟩

/-- Enumerate the support in order of first occurrence. `List.dedup` keeps
the last occurrence, so we reverse before and after removing duplicates. -/
def firstOccurrence (z : Fin n → A) : Fin (support z).card ≃ support z := by
  let xs := (List.ofFn (ordered z)).reverse.dedup.reverse
  have nd : xs.Nodup := by simp [xs, List.nodup_dedup]
  have mem : ∀ x : support z, x ∈ xs := by
    intro x
    simpa [xs] using ordered_surjective z x
  let b := nd.getEquivOfForallMemList xs mem
  have len : xs.length = (support z).card := by simpa using Fintype.card_congr b
  exact (finCongr len.symm).trans b

-- The middle repeat distinguishes first occurrence from sorting or keeping the last.
example : List.ofFn (fun i => (firstOccurrence ![3, 2, 3, 7, 2] i).val) = [3, 2, 7] := by
  decide

/-- Independent uniform draws with replacement from a nonempty finite domain. -/
def draws (S : Finset A) [Nonempty S] (n : ℕ) : PMF (Fin n → S) := FiniteLaw.uniform

omit [DecidableEq A] in
lemma draws_mass (S : Finset A) [Nonempty S] (z : Fin n → S) :
    draws S n z = ((S.card : ENNReal)⁻¹) ^ n := by
  simp [draws, FiniteLaw.uniform, ENNReal.inv_pow]

end Draws

def batchLaw (QD : Finset (ZMod p)) (batch : Polynomial (GaloisField p e)) :
    PMF (MaskBatchTranscript p e QD) :=
  FiniteLaw.uniform.map (paperMaskBatchTranscriptMap (H := H) (hdeg := hdeg) QD batch)

lemma batchLaw_toMeasure (QD : Finset (ZMod p)) (batch : Polynomial (GaloisField p e)) :
    (batchLaw (H := H) (hdeg := hdeg) QD batch).toMeasure =
      paperMaskBatchTranscriptProbabilityMeasure (H := H) (hdeg := hdeg) QD batch := by
  rw [batchLaw, ← PMF.toMeasure_map _ _ Measurable.of_discrete, FiniteLaw.uniform_toMeasure]
  rfl

/-- The measure-level Lemma 2 proof supplies equality of the discrete batch
laws, with an interpolant constructed separately for each oracle. -/
lemma batchLaw_eq_surrogates
    (Q : Fin m → Finset (GaloisField p e)) (hQ : ∀ i, (Q i).card ≤ H.card + hdeg)
    (QD : Finset (ZMod p)) (lambda : GaloisField p e)
    (family : I → Fin m) (points : I → GaloisField p e) (hpoints : ∀ j, points j ∈ Q (family j))
    (hQD : ∀ i x, x ∈ QD → algebraMap (ZMod p) (GaloisField p e) x ∈ Q i)
    (hsafe : ∀ (x : QD) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points j)
    (polynomials : Fin m → Polynomial (GaloisField p e))
    (values : (i : Fin m) → Q i → GaloisField p e)
    (hdegree : ∀ i, (polynomials i).degree < H.card + hdeg)
    (hvalues : ∀ i z, (polynomials i).eval z.val = values i z) :
    batchLaw (H := H) (hdeg := hdeg) QD (protocol2ClaimBatch lambda family points polynomials) =
      batchLaw (H := H) (hdeg := hdeg) QD
        (protocol2ClaimBatch lambda family points (protocol2ClaimSurrogates Q values)) := by
  rw [← PMF.toMeasure_inj, batchLaw_toMeasure, batchLaw_toMeasure]
  apply protocol2ClaimMaskLaw_eq QD lambda family points polynomials
    (protocol2ClaimSurrogates Q values) hdegree (protocol2ClaimSurrogates_degree Q hQ values) hsafe
  · intro j
    simpa [protocol2ClaimSurrogates_eval Q values (family j) ⟨_, hpoints j⟩] using
      hvalues (family j) ⟨_, hpoints j⟩
  · intro i x
    simpa [protocol2ClaimSurrogates_eval Q values i ⟨_, hQD i x.val x.property⟩] using
      hvalues i ⟨_, hQD i x.val x.property⟩

variable {S Early Coins : Type*} {V : Early → Coins → Type*}

-- In Equation (2) the number of distinct claims depends on the public draws.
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

/-- Sample the actual witness source before the AIR challenge, then fix the
quotient oracles and R before the later independent verifier choices. -/
def honestLaw
    (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : ∀ a c, J a c → Fin m) (points : ∀ a c, J a c → GaloisField p e)
    (source : PMF S) (early : PMF Early) (coins : Early → PMF Coins)
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e)) :
    PMF (View (p := p) (e := e) QD V) :=
  source.bind fun s => honestFromSource (H := H) (hdeg := hdeg) QD lambda family points early coins
    observe polynomials s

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

/-- Equality of full protocol PMFs. Normalization is part of every law's type;
the discrete experiment has no measurable-space or countability obligations. -/
theorem honestLaw_eq_simulatorLaw
    (Q : Early → Coins → Fin m → Finset (GaloisField p e))
    (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
    (family : ∀ a c, J a c → Fin m) (points : ∀ a c, J a c → GaloisField p e)
    (hQ : ∀ a c i, (Q a c i).card ≤ H.card + hdeg)
    (hpoints : ∀ a c j, points a c j ∈ Q a c (family a c j))
    (hQD : ∀ a c i x, x ∈ QD a c → algebraMap (ZMod p) (GaloisField p e) x ∈ Q a c i)
    (hsafe : ∀ a c (x : QD a c) j, algebraMap (ZMod p) (GaloisField p e) x.val ≠ points a c j)
    (source : PMF S) (early : PMF Early) (coins : Early → PMF Coins)
    (observe : ∀ a c, S → V a c) (polynomials : Early → S → Fin m → Polynomial (GaloisField p e))
    (openings : ∀ a c, PMF (V a c))
    (values : ∀ a c, V a c → (i : Fin m) → Q a c i → GaloisField p e)
    (hdegree : ∀ a s i, (polynomials a s i).degree < H.card + hdeg)
    (hvalues : ∀ a c s i z, (polynomials a s i).eval z.val = values a c (observe a c s) i z)
    (hopenings : ∀ a c, source.map (observe a c) = openings a c) :
    honestLaw (H := H) (hdeg := hdeg) QD lambda family points source early coins observe polynomials =
      simulatorLaw (H := H) (hdeg := hdeg) Q QD lambda family points early coins openings values := by
  simp only [honestLaw, honestFromSource, simulatorLaw, PMF.map]
  rw [PMF.bind_comm]
  congr 1
  funext a
  conv_lhs =>
    enter [2, s]
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  congr 1
  funext c
  calc
    _ = source.bind (fun s =>
        (batchLaw (H := H) (hdeg := hdeg) (QD a c)
          (protocol2ClaimBatch (lambda a c) (family a c) (points a c) (polynomials a s))).map
            (fun batch => ⟨a, ⟨c, (observe a c s, batch)⟩⟩)) := by
      simp only [batchLaw, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    _ = source.bind (fun s =>
        (batchLaw (H := H) (hdeg := hdeg) (QD a c)
          (protocol2ClaimBatch (lambda a c) (family a c) (points a c)
            (protocol2ClaimSurrogates (Q a c) (values a c (observe a c s))))).map
              (fun batch => ⟨a, ⟨c, (observe a c s, batch)⟩⟩)) := by
      congr 1
      funext s
      rw [batchLaw_eq_surrogates (Q a c) (hQ a c) (QD a c) (lambda a c)
        (family a c) (points a c) (hpoints a c) (hQD a c) (hsafe a c)
        (polynomials a s) (values a c (observe a c s)) (hdegree a s) (hvalues a c s)]
    _ = _ := by rw [← hopenings a c, PMF.bind_map]; rfl

end ZkStarks.IdealOraclePMF
