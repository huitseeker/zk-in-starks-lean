module
public import ZkStarks.Lemmas.CoordinateOpenings
public import ZkStarks.Lemmas.ExtraQuotient
public import ZkStarks.Theorems.CanonicalIdealOracle
public import ZkStarks.Theorems.LagrangeIdealOracle
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob
open scoped Classical

namespace ZkStarks.Coordinates

variable {p e M n C h hp nF nD m : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

section Openings

local instance : MeasurableSpace (GaloisField p e) := ⊤
local instance : MeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) := ⊤
local instance (Q : Finset (GaloisField p e)) : Fintype (JointEvaluationSpace p e Q M) := by
  unfold JointEvaluationSpace
  infer_instance

variable (air : AIRConstraintSystem p (GaloisField p e) M C)
variable (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
variable (qs : QuerySet' p e H h nF nD)
variable (witness : (Prob.galoisClosure (canonicalAIRWitnessQueries g qs)).card ≤ h)
variable (masks : (toyWitnessQuerySet qs).card ≤ hp)
variable (a : AIRChallenges (GaloisField p e))
variable (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
variable (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
variable (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)

include hg witness masks

/-- Take the component set in qs to be the conjugates of the requested
points. The larger set for the trace also includes their translates. -/
theorem canonical :
    (CanonicalIdeal.sourcePMF p e h hp M n).map (CanonicalIdeal.observe g qs w
      (CanonicalIdeal.maskedComponents air g hH a P tied w hw)) =
      CanonicalIdeal.openingPMF air g qs a (canonicalBlockSize H.card h n) n hp := by
  apply PMF.toMeasure_inj.mp
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, CanonicalIdeal.sourcePMF_toMeasure,
    CanonicalIdeal.openingPMF_toMeasure]
  unfold CanonicalIdeal.maskedComponents
  rw [CanonicalIdeal.observe_law, canonicalAIR_openings_of_reduction air g hg hH qs
    (witness_budget _ witness) masks a P tied w (canonicalBlockSize H.card h n)]

/-- Includes the extra quotient by taking the last interpolation set empty
and its constant equal to one. No degree cost is paid for its selector. -/
theorem lagrange (G : LagrangeCosetGeometry F n) :
    (LagrangeIdeal.sourcePMF p e h hp M n).map (LagrangeIdeal.observe g qs w
      (LagrangeIdeal.maskedComponents G air g hH a P tied w hw)) =
      LagrangeIdeal.openingPMF G air g qs a hp := by
  apply PMF.toMeasure_inj.mp
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, LagrangeIdeal.sourcePMF_toMeasure,
    LagrangeIdeal.openingPMF_toMeasure]
  unfold LagrangeIdeal.maskedComponents
  rw [LagrangeIdeal.observe_law, lagrangeAIR_openings_of_reduction G air g hg hH qs
    (witness_budget _ witness) masks a P tied w hw]

end Openings

/-- Leave trace oracles unchanged. Each coordinate oracle selects a public
base-linear functional, for example a row of the inverse basis matrix. -/
def oracle (l : Option (F →ₗ[ZMod p] ZMod p)) (f : F[X]) : F[X] :=
  match l with
  | none => f
  | some u => (project u f).map ι

omit [Fact (e > 0)] in
lemma oracle_degree (l : Option (F →ₗ[ZMod p] ZMod p)) (f : F[X]) :
    (oracle l f).degree ≤ f.degree := by
  cases l with
  | none => exact le_rfl
  | some u => exact degree_map_le.trans (degree_project u f)

def values (Q : Finset F) (l : Option (F →ₗ[ZMod p] ZMod p))
    (v : Prob.galoisClosure Q → F) (z : Q) : F :=
  (oracle l (Lagrange.interpolate (Finset.univ : Finset (Prob.galoisClosure Q))
    Subtype.val v)).eval z.val

lemma oracle_values (Q : Finset F) (l : Option (F →ₗ[ZMod p] ZMod p))
    (f : F[X]) (v : Prob.galoisClosure Q → F) (hv : ∀ z, f.eval z.val = v z) (z : Q) :
    (oracle l f).eval z.val = values Q l v z := by
  let r := Lagrange.interpolate (Finset.univ : Finset (Prob.galoisClosure Q)) Subtype.val v
  have he (x : F) (hx : x ∈ Prob.galoisClosure Q) : f.eval x = r.eval x := by
    rw [hv ⟨x, hx⟩]
    exact (Lagrange.eval_interpolate_at_node v (fun _ _ _ _ hab => Subtype.ext hab)
      (Finset.mem_univ ⟨x, hx⟩)).symm
  cases l with
  | none => exact he _ (lagrange_mem_galoisClosure_of_mem z.property)
  | some u =>
    simp only [oracle, values, eval_map]
    exact from_closure Q u f r he z

/-- Corollary 2, parameterized by the joint opening law on conjugates.
Repeated slots in polys allow every coordinate of one masked component to
use the same source. The transcript retains the enlarged observations so
a continuation can restrict them to just the requested coordinates. -/
-- span: paper=cor:lagrange:coordinates
theorem fullLaw {Early Coins S I : Type*} [Fintype I] {V : Early → Coins → Type*}
    (Q : Early → Coins → Fin m → Finset F) (T : Early → Coins → Finset (ZMod p))
    (beta : Early → Coins → F) (family : Early → Coins → I → Fin m)
    (points : Early → Coins → I → F) (l : Fin m → Option (F →ₗ[ZMod p] ZMod p))
    (size : ∀ a c i, (Q a c i).card ≤ H.card + h)
    (claims : ∀ a c j, points a c j ∈ Q a c (family a c j))
    (fri : ∀ a c i x, x ∈ T a c → ι x ∈ Q a c i)
    (safe : ∀ a c (x : T a c) j, ι x.val ≠ points a c j)
    (source : PMF S) (early : PMF Early) (coins : Early → PMF Coins)
    (observe : ∀ a c, S → V a c) (polys : Early → S → Fin m → F[X])
    (sim : ∀ a c, PMF (V a c))
    (read : ∀ a c, V a c → (i : Fin m) → Prob.galoisClosure (Q a c i) → F)
    (degree : ∀ a s i, (polys a s i).degree < H.card + h)
    (agree : ∀ a c s i z, (polys a s i).eval z.val = read a c (observe a c s) i z)
    (openings : ∀ a c, source.map (observe a c) = sim a c) :
    IdealOraclePMF.honestLaw (H := H) (hdeg := h) T beta family points source early coins
      observe (fun a s i => oracle (l i) (polys a s i)) =
    IdealOraclePMF.simulatorLaw (H := H) (hdeg := h) Q T beta family points early coins sim
      (fun a c v i => values (Q a c i) (l i) (read a c v i)) :=
  IdealOraclePMF.honestLaw_eq_simulatorLaw Q T beta family points size claims fri safe
    source early coins observe _ sim _
    (fun a s i => (oracle_degree _ _).trans_lt (degree a s i))
    (fun a c s i => oracle_values _ _ _ _ (agree a c s i)) openings

section FFT

open Residue
variable {Q : Finset (GaloisField p e)} {T D : Finset (ZMod p)} {g : ZMod p}

private lemma factors {d : ℕ} (hd : 0 < d)
    (y : Prob.galoisClosure (Q.image (· ^ d) ∪ T.image ι)) :
    X ^ d - Polynomial.C y.val ∣ (envelope g hd Q T).map ι ∧
    X ^ d - Polynomial.C (ι g ^ d * y.val) ∣ (envelope g hd Q T).map ι := by
  obtain ⟨y, hy⟩ := y
  simp only [Prob.galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image] at hy
  obtain ⟨z, hz, j, _, rfl⟩ := hy
  have fixed : ι g ^ (p ^ j) = ι g := by
    clear * - g j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, ← map_pow, ZMod.pow_card]
  have pair : X ^ d - Polynomial.C z ∣ (envelope g hd Q T).map ι ∧
      X ^ d - Polynomial.C (ι g ^ d * z) ∣ (envelope g hd Q T).map ι := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [← mul_pow]
      exact ⟨deep_factor hd (mem_QF_airQ1 g Q x hx), deep_factor hd (mem_gz_airQ1 g Q x hx)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ← map_mul]
      exact ⟨fri_factor hd (Finset.mem_union_left _ hx),
        fri_factor hd (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  have ht := conjugate_factor pair.2 j
  rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul, fixed] at ht
  exact ⟨conjugate_factor pair.1 j, ht⟩

/-- The residue source supplies all component values before projection onto
the public basis. This also retains the conjugate witness reads. -/
theorem fft_closure (air : AIRConstraintSystem p F M C) (a : AIRChallenges F)
    (P : Fin C → AIRConstraintPoly F M)
    (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (dom : Domain H D g air.reducedDegree)
    (qs : Queries H D air.reducedDegree Q T nF nD)
    (w : Fin M → (ZMod p)[X]) (hw : airTraceSatisfiesOnH air g w H)
    (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
    let Y := Q.image (· ^ air.reducedDegree) ∪ T.image ι
    let R := airQ1 g Q ∪ T.image ι
    let m := baseFieldEnvelopePolynomial_monic (p := p) (e := e) g air.reducedDegree dom.positive Q T
    letI := finite m
    (witnessMaskPMF p h M).map (fun s =>
      ((fun x : R => witnessEvalAt (canonicalAIRRandomizedWitness H w s) x.val),
       fun i (z : galoisClosure Y) =>
         ((FFTIdeal.quotientWitness air g dom.trace a P tied w hw dom.positive s).components i).eval z.val)) =
    FiniteLaw.uniform.map (fun r =>
      ((fun x : R => witnessEvalAt (representative m r) x.val),
       fun i (y : galoisClosure Y) => recover air g a P m (coprime dom qs) r y.val i)) := by
  let m := baseFieldEnvelopePolynomial_monic (p := p) (e := e) g air.reducedDegree dom.positive Q T
  let := finite m
  have size := (baseFieldEnvelopePolynomial_natDegree_le (e := e) g dom.positive Q T
    qs.h_nF qs.h_nD).trans budget
  dsimp only
  rw [← uniform m size _ (coprime dom qs) w, PMF.map_comp]
  apply congrArg (PMF.map · (witnessMaskPMF p h M))
  funext s
  let u := canonicalAIRRandomizedWitness H w s
  let dq := AIRDerivedQuotient.ofSatisfaction air H g a P tied u
    (canonicalAIRRandomizedWitness_satisfies air g dom.trace w hw s)
  apply Prod.ext
  · funext x
    refine (direct m u x.val ?_).symm
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact dvd_trans (dvd_iff_isRoot.mpr (by simp [IsRoot])) (deep_factor dom.positive hx)
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hx
      rw [← he, baseFieldEnvelopePolynomial_map]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hx) _
  · funext i y
    obtain ⟨h₁, h₂⟩ := factors (g := g) (Q := Q) (T := T) dom.positive y
    exact (recover_eq m (coprime dom qs) air g a P dom.positive u dq y.val h₁ h₂ i).symm

/-- All linear coordinates of the FFT components, jointly with the direct
trace reads. Conjugation adds no cost to the residue envelope. -/
theorem fft (air : AIRConstraintSystem p F M C) (a : AIRChallenges F)
    (P : Fin C → AIRConstraintPoly F M)
    (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (dom : Domain H D g air.reducedDegree)
    (qs : Queries H D air.reducedDegree Q T nF nD)
    (w : Fin M → (ZMod p)[X]) (hw : airTraceSatisfiesOnH air g w H)
    (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
    let Y := Q.image (· ^ air.reducedDegree) ∪ T.image ι
    let R := airQ1 g Q ∪ T.image ι
    let m := baseFieldEnvelopePolynomial_monic (p := p) (e := e) g air.reducedDegree dom.positive Q T
    letI := finite m
    (witnessMaskPMF p h M).map (fun s =>
      ((fun x : R => witnessEvalAt (canonicalAIRRandomizedWitness H w s) x.val),
       fun i l (z : Y) => (oracle (some l)
         ((FFTIdeal.quotientWitness air g dom.trace a P tied w hw dom.positive s).components i)).eval z.val)) =
    FiniteLaw.uniform.map (fun r =>
      ((fun x : R => witnessEvalAt (representative m r) x.val),
       fun i l => values Y (some l) (fun y => recover air g a P m (coprime dom qs) r y.val i))) := by
  let Y := Q.image (· ^ air.reducedDegree) ∪ T.image ι
  have law := congrArg (PMF.map (fun v => (v.1, fun i l => values Y (some l) (v.2 i))))
    (fft_closure air a P tied dom qs w hw budget)
  rw [PMF.map_comp, PMF.map_comp] at law
  refine Eq.trans ?_ law
  apply congrArg (PMF.map · _)
  funext s
  refine Prod.ext rfl ?_
  funext i l z
  exact oracle_values Y (some l) _ _ (fun _ => rfl) z

end FFT

end ZkStarks.Coordinates
