module
public import ZkStarks.Theorems.ResidueAIR
public import ZkStarks.Framework.FFTBatchClaims
public section
@[expose] section

noncomputable section
open scoped Classical BigOperators
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks

namespace FFTIdeal

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h M C : ℕ}

def batchFreedom (d h : ℕ) : ℕ := ((d + 1) * h) ⌈/⌉ d

lemma batchFreedom_covers (d N h : ℕ) (hd : 0 < d) :
    N + h ≤ N + batchFreedom d h ∧
      d * N + (d + 1) * h ≤ d * (N + batchFreedom d h) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  constructor
  · simpa only [batchFreedom, canonicalBlockSize, Nat.succ_eq_add_one, Nat.add_assoc] using
      canonicalBlockSize_covers_witness N h n
  · simpa only [batchFreedom, Nat.succ_eq_add_one, Nat.add_assoc, canonicalBlockSize,
      Nat.mul_comm] using canonicalBlockSize_covers_quotient N h n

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

omit [Fact (e > 0)] in
/-- The actual quotient degree and residue splitting give the paper's ceiling
bound for the full FFT component family. -/
theorem polynomials_degree
    (air : AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (hrules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
    (hsel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card) (hd : 0 < air.reducedDegree)
    (s : Source p h M) (i : Fin (M + air.reducedDegree)) :
    (polynomials air g hH challenges P htied w hw hd s i).degree <
      (H.card + batchFreedom air.reducedDegree h : ℕ) := by
  have hcover := batchFreedom_covers air.reducedDegree H.card h hd
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [polynomials, Fin.append_left]
    exact (protocol1OraclePolynomials_degree w hwdegree s j).trans_le (by exact_mod_cast hcover.1)
  · rw [polynomials, Fin.append_right]
    let wr := canonicalAIRRandomizedWitness H w s
    let dq := AIRDerivedQuotient.ofSatisfaction air H g challenges P htied wr
      (canonicalAIRRandomizedWitness_satisfies air g hH w hw s)
    have hwr : ∀ j, (wr j).natDegree < H.card + h :=
      canonicalAIRRandomizedWitness_natDegree_lt w s hwdegree hpos
    have hq : dq.quotient.degree <
        (air.reducedDegree * (H.card + batchFreedom air.reducedDegree h) : ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (dq.quotient_degree_lt_paper_budget air H g challenges P wr h hrules hsel hwr hpos).trans_le hcover.2)
    exact residueComponents_degree _ _ hd dq.quotient hq j

section VerifierCoins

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

theorem honestLaw_eq_simulatorLaw
    (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (hrules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
    (hsel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (points : ∀ a c, Fin n_F → QF a c) (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card) :
    honestLaw (h := h) air g QF QD P dom htied points lambda early coins w hw =
      simulatorLaw (h := h) air g QF QD P dom qs points lambda early coins := by
  have hQ (a : GaloisField p e) (c : Coins) (i : Fin (M + air.reducedDegree)) :
      (FFTBatch.querySets g air.reducedDegree (QF a c) (QD a c) i).card ≤
        H.card + batchFreedom air.reducedDegree h := by
    have hd := dom.positive
    have hnF := (qs a c).h_nF
    have hnD := (qs a c).h_nD
    have hcount : 2 * (QF a c).card + (QD a c).card ≤ h := by
      nlinarith [Nat.mul_le_mul_right n_F (Nat.succ_le_of_lt (Fact.out : 0 < e)),
        Nat.mul_le_mul_right (e * n_F + n_D) (show 1 ≤ air.reducedDegree by omega)]
    exact (FFTBatch.querySets_card g i).trans
      (hcount.trans ((Nat.le_add_left h H.card).trans (batchFreedom_covers _ _ _ hd).1))
  apply IdealOraclePMF.honestLaw_eq_simulatorLaw _ _ _ _ _ hQ
    (fun a c => FFTBatch.point_mem g (points a c))
    (fun _ _ i x hx => FFTBatch.fri_mem g i ⟨x, hx⟩)
    (fun a c => Residue.separation dom (qs a c) (points a c)) _ _ _ _ _ _ _
    (fun a => polynomials_degree air g dom.trace ⟨a⟩ P htied hrules hsel hpos w hw hwdegree dom.positive)
    (fun a c s => FFTBatch.polynomials_values air H g
      (canonicalAIRRandomizedWitness H w s) ⟨a⟩
      (quotientWitness air g dom.trace ⟨a⟩ P htied w hw dom.positive s))
  exact fun a c => Residue.openings air g ⟨a⟩ P dom (qs a c) htied w hw hbudget

end VerifierCoins
end FFTIdeal
end ZkStarks
