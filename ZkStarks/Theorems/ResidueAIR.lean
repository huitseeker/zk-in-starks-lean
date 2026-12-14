module
public import ZkStarks.Lemmas.ResidueQueries
public import ZkStarks.Prob.Residues
public import ZkStarks.Theorems.FFTAIRIntegration
public import ZkStarks.Theorems.ToyIdealOracle
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob
open scoped Classical

namespace ZkStarks.Residue

variable {p e M c d h nF nD : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {g : ZMod p}
variable {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

section Factors

variable {K : Type*} [Field K]

/-- The translated row uses a different factor of the same envelope. -/
lemma shift {f f' : K[X]} {y b : K} (ht : X ^ d - C (b ^ d * y) ∣ f - f') :
    X ^ d - C y ∣ f.comp (C b * X) - f'.comp (C b * X) := by
  have hc := polynomial_comp_dvd_comp (q := C b * X) ht
  rw [sub_comp, pow_comp, X_comp, C_comp, sub_comp, mul_pow, map_mul, map_pow,
    ← mul_sub] at hc
  exact dvd_trans (dvd_mul_left _ _) hc

omit [Fact (e > 0)] in
lemma numerator (air : AIRConstraintSystem p F M c) (a : AIRChallenges F)
    (P : Fin c → AIRConstraintPoly F M) (w w' : Fin M → (ZMod p)[X])
    (y : F) (hu : ∀ i, X ^ d - C y ∣ (w i).map ι - (w' i).map ι)
    (ht : ∀ i, X ^ d - C ((ι g) ^ d * y) ∣ (w i).map ι - (w' i).map ι) :
    X ^ d - C y ∣ airOverallConstraintPoly air g a P w - airOverallConstraintPoly air g a P w' := by
  unfold airOverallConstraintPoly
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← mul_sub]
  apply dvd_mul_of_dvd_right
  rw [← AdjoinRoot.mk_eq_mk]
  let φ := AdjoinRoot.mkₐ (X ^ d - C y)
  change φ (airSubstitutedConstraintPoly _ _ _ _) = φ (airSubstitutedConstraintPoly _ _ _ _)
  unfold airSubstitutedConstraintPoly
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  congr 2
  funext v
  cases v with
  | selector => rfl
  | currentWitness i => exact AdjoinRoot.mk_eq_mk.mpr (hu i)
  | nextWitness i => exact AdjoinRoot.mk_eq_mk.mpr (shift (ht i))

end Factors

abbrev envelope (g : ZMod p) (hd : 0 < d) (Q : Finset F) (T : Finset (ZMod p)) :=
  baseFieldEnvelopePolynomial (p := p) (e := e) g d hd Q T

lemma deep_factor (hd : 0 < d) {z : F} (hz : z ∈ airQ1 g Q) :
    X ^ d - C (z ^ d) ∣ (envelope g hd Q T).map ι := by
  rw [envelope, baseFieldEnvelopePolynomial_map]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hz) _) _

lemma fri_factor (hd : 0 < d) {x : ZMod p} (hx : x ∈ airQ2 g d T) :
    X ^ d - C (ι x) ∣ (envelope g hd Q T).map ι := by
  rw [envelope, baseFieldEnvelopePolynomial_map]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hx) _) _

variable {A : (ZMod p)[X]} (hm : A.Monic) (hv : IsCoprime (vanishingPoly H) A)

/-- A single Bézout coefficient inverts the trace polynomial simultaneously
at every component factor, including the nonreduced factor at zero. -/
def inverse (hv : IsCoprime (vanishingPoly H) A) := Classical.choose hv

def representative (hm : A.Monic) (r : Fin M → AdjoinRoot A) (i : Fin M) :=
  AdjoinRoot.modByMonicHom hm (r i)

omit [Fact (e > 0)] in
lemma congruence (w : Fin M → (ZMod p)[X]) (i : Fin M) :
    A.map ι ∣ (w i).map ι - (representative hm (fun j => AdjoinRoot.mk A (w j)) i).map ι := by
  rw [← Polynomial.map_sub]
  apply Polynomial.map_dvd
  exact AdjoinRoot.mk_eq_mk.mp (AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk A (w i))).symm

variable (air : AIRConstraintSystem p (GaloisField p e) M c) (g : ZMod p)
variable (a : AIRChallenges (GaloisField p e)) (P : Fin c → AIRConstraintPoly (GaloisField p e) M)

def recover (hm : A.Monic) (hv : IsCoprime (vanishingPoly H) A)
    (r : Fin M → AdjoinRoot A) (y : F) (i : Fin air.reducedDegree) : F :=
  (((inverse hv).map ι * airOverallConstraintPoly air g a P (representative hm r)) %ₘ
    (X ^ air.reducedDegree - C y)).coeff i.val

omit [Fact (e > 0)] in
lemma recover_eq (hd : 0 < air.reducedDegree) (w : Fin M → (ZMod p)[X])
    (dq : AIRDerivedQuotient air H g a P w) (y : F)
    (h₁ : X ^ air.reducedDegree - C y ∣ A.map ι)
    (h₂ : X ^ air.reducedDegree - C ((ι g) ^ air.reducedDegree * y) ∣ A.map ι)
    (i : Fin air.reducedDegree) :
    recover air g a P hm hv (fun j => AdjoinRoot.mk A (w j)) y i =
      (residueComponents air.reducedDegree dq.quotient i).eval y := by
  let B := X ^ air.reducedDegree - C y
  let φ := AdjoinRoot.mk B
  have hz : (vanishingPoly H).map ι = vanishingPoly (embeddedTraceDomain (K := F) H) := by
    rw [vanishingPoly, vanishingPoly, embeddedTraceDomain, Finset.prod_image
      (show Set.InjOn (embedBasePoint (K := F)) ↑H from (ι).injective.injOn)]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      embedBasePoint]
  have hu : φ ((inverse hv).map ι) * φ (vanishingPoly (embeddedTraceDomain (K := F) H)) = 1 := by
    obtain ⟨b, hb⟩ := Classical.choose_spec hv
    have he := congrArg (fun f : (ZMod p)[X] => φ (f.map ι)) hb
    have hzero : φ (A.map ι) = 0 := AdjoinRoot.mk_eq_zero.mpr h₁
    simpa only [inverse, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      map_add, map_mul, map_one, hzero, mul_zero, add_zero, hz] using he
  have hc := numerator (g := g) air a P w
    (representative hm (fun j => AdjoinRoot.mk A (w j))) y
    (fun i => h₁.trans (congruence hm w i)) (fun i => h₂.trans (congruence hm w i))
  rw [recover, ← residueComponents_eval hd]
  apply congrArg (fun q : F[X] => q.coeff i.val)
  apply modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C _ hd.ne')
  rw [← AdjoinRoot.mk_eq_mk, map_mul, ← AdjoinRoot.mk_eq_mk.mpr hc,
    ← dq.h_quotient_identity, map_mul, ← mul_assoc, hu, one_mul]

omit [Fact (e > 0)] in
lemma direct (w : Fin M → (ZMod p)[X]) (z : F) (hz : X - C z ∣ A.map ι) :
    witnessEvalAt (representative hm (fun i => AdjoinRoot.mk A (w i))) z =
      witnessEvalAt w z := by
  funext i
  have he := dvd_iff_isRoot.mp (hz.trans (congruence hm w i))
  rw [IsRoot, eval_sub, sub_eq_zero, eval_map, eval_map] at he
  exact he.symm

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
-- span: paper=lem:air:evaluation
theorem openings (htied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → (ZMod p)[X]) (hw : airTraceSatisfiesOnH air g w H)
    (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
    let m := baseFieldEnvelopePolynomial_monic (p := p) (e := e) g air.reducedDegree dom.positive Q T
    letI := finite m
    (witnessMaskPMF p h M).map
      (FFTIdeal.observe air g dom.trace a P htied w hw dom.positive Q T) =
      FiniteLaw.uniform.map (decode (Q := Q) (T := T) air g a P m (coprime dom qs)) := by
  let m := baseFieldEnvelopePolynomial_monic (p := p) (e := e) g air.reducedDegree dom.positive Q T
  let := finite m
  have size := (baseFieldEnvelopePolynomial_natDegree_le (e := e) g dom.positive Q T
    qs.h_nF qs.h_nD).trans budget
  dsimp only
  rw [← uniform m size _ (coprime dom qs) w, PMF.map_comp]
  apply congrArg (PMF.map · (witnessMaskPMF p h M))
  funext r
  let u := canonicalAIRRandomizedWitness H w r
  let dq := AIRDerivedQuotient.ofSatisfaction air H g a P htied u
    (canonicalAIRRandomizedWitness_satisfies air g dom.trace w hw r)
  have he (z : F) (hz : z ∈ airQ1 g Q) :
      X - C z ∣ (envelope g dom.positive Q T).map ι :=
    dvd_trans (dvd_iff_isRoot.mpr (by simp [IsRoot])) (deep_factor dom.positive hz)
  apply AIRLayerTwoQueryTranscript.ext
  · funext z
    apply AIRDeepQueryValues.ext
    · exact (direct m u z.val (he _ (mem_QF_airQ1 g Q z.val z.property))).symm
    · exact (direct m u _ (he _ (mem_gz_airQ1 g Q z.val z.property))).symm
    · funext i
      exact (recover_eq m (coprime dom qs) air g a P dom.positive u dq _
        (deep_factor dom.positive (mem_QF_airQ1 g Q z.val z.property))
        (by rw [← mul_pow]; exact deep_factor dom.positive (mem_gz_airQ1 g Q z.val z.property)) i).symm
  · funext x
    apply AIRFRIQueryValues.ext
    · refine (direct m u (ι x.val) ?_).symm
      rw [baseFieldEnvelopePolynomial_map]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ x.property) _
    · funext i
      exact (recover_eq m (coprime dom qs) air g a P dom.positive u dq _
        (fri_factor dom.positive (Finset.mem_union_left _ x.property))
        (by
          rw [← map_pow, ← map_mul]
          exact fri_factor dom.positive
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.property))) i).symm

end ZkStarks.Residue
