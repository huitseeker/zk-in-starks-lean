module
public import ZkStarks.Theorems.CoordinateProtocol
public import ZkStarks.Theorems.FFTIdealOracle
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob ZkStarks.IdealOraclePMF ZkStarks.Residue
open scoped Classical

namespace ZkStarks.Coordinates

variable {p e M nF nD C h : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {g : ZMod p}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

namespace Draw

variable (q : Draw p e nF) (g : ZMod p)

private lemma trace_mem_fft :
    galoisClosure (q.traceNodes g) ⊆ airQ1 g (support q.z) ∪ q.T.image ι := by
  intro x hx
  simp only [galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image] at hx
  obtain ⟨y, hy, i, hi, rfl⟩ := hx
  rcases Finset.mem_union.mp hy with hy | hy
  · apply Finset.mem_union_left
    simp only [airQ1, galoisOrbit, Finset.mem_biUnion, Finset.mem_image, Finset.mem_union,
      deepQueryTranslate, AIRProtocolField]
    refine ⟨y, ?_, i, hi, rfl⟩
    simpa only [Finset.mem_union, Finset.mem_image] using hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
  clear hi
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ← ih, ← map_pow, ZMod.pow_card]

variable (air : AIRConstraintSystem p (GaloisField p e) M C)
variable (a : GaloisField p e) (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
variable (dom : Domain H D g air.reducedDegree)
variable (qs : Queries H D air.reducedDegree (support q.z) q.T nF nD)

/-- Recover the trace and powered component values from one uniform residue. -/
def fftSimulator : PMF (q.Raw g air.reducedDegree false M air.reducedDegree) := by
  let m := baseFieldEnvelopePolynomial_monic (e := e) g air.reducedDegree dom.positive
    (support q.z) q.T
  letI := finite m
  exact FiniteLaw.uniform.map fun r =>
    (fun i x => witnessEvalAt (representative m r) x.val i,
     fun i y => recover air g ⟨a⟩ P m (coprime dom qs) r y.val i)

lemma fft_openings (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (w : Fin M → (ZMod p)[X]) (hw : airTraceSatisfiesOnH air g w H)
    (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
    (witnessMaskPMF p h M).map (fun s => q.observe g air.reducedDegree false
      (FFTIdeal.polynomials air g dom.trace ⟨a⟩ P tied w hw dom.positive s)) =
      q.fftSimulator g air a P dom qs := by
  have law := congrArg (PMF.map (fun v =>
    ((fun i (x : galoisClosure (q.traceNodes g)) =>
      v.1 ⟨x.val, q.trace_mem_fft g x.property⟩ i), v.2)))
    (fft_closure air ⟨a⟩ P tied dom qs w hw budget)
  rw [PMF.map_comp, PMF.map_comp] at law
  refine Eq.trans ?_ law
  apply congrArg (PMF.map · _)
  funext s
  apply Prod.ext
  · funext i x
    simp only [observe, FFTIdeal.polynomials, Fin.append_left, protocol1OraclePolynomials,
      eval_map, Function.comp_apply, witnessEvalAt]
  · funext i y
    simp only [observe, FFTIdeal.polynomials, Fin.append_right, Function.comp_apply]

include dom qs in
lemma fft_size (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
    (q.traceNodes g).card ≤ H.card + FFTIdeal.batchFreedom air.reducedDegree h ∧
    (q.nodes g air.reducedDegree false).card ≤ H.card + FFTIdeal.batchFreedom air.reducedDegree h := by
  have hn := support_card q.z
  have ht := qs.h_nD
  have cover := (FFTIdeal.batchFreedom_covers _ H.card h dom.positive).1
  have count : 2 * nF + nD ≤ h := by
    nlinarith [Nat.mul_le_mul_right nF (Nat.succ_le_of_lt (Fact.out : 0 < e)),
      Nat.mul_le_mul_right (e * nF + nD) (show 1 ≤ air.reducedDegree from dom.positive)]
  have ht' : (q.T.image ι).card ≤ nD := Finset.card_image_le.trans ht
  constructor
  · have hs : ((support q.z).image (ι g * ·)).card ≤ nF := Finset.card_image_le.trans hn
    have hu := Finset.card_union_le (support q.z) ((support q.z).image (ι g * ·))
    exact (Finset.card_union_le _ _).trans (by omega)
  · have hs : ((support q.z).image (· ^ air.reducedDegree)).card ≤ nF :=
      Finset.card_image_le.trans hn
    simp only [nodes, Bool.false_eq_true, ↓reduceIte]
    exact (Finset.card_union_le _ _).trans (by omega)

end Draw

/-- FFT coordinates at powered DEEP points and unpowered FRI positions,
under the original Protocol 3 witness budget. -/
theorem fft_hvzk {Coins Next : Type*}
    (air : AIRConstraintSystem p F M C) (g : ZMod p)
    (P : Fin C → AIRConstraintPoly F M)
    (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (rules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
    (sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
    (dom : Domain H D g air.reducedDegree)
    (q : F → Coins → Draw p e nF)
    (qs : ∀ a c, Queries H D air.reducedDegree (support (q a c).z) (q a c).T nF nD)
    (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h)
    (beta : F → Coins → F) (early : PMF F) (coins : F → PMF Coins)
    (w : Fin M → (ZMod p)[X]) (hw : airTraceSatisfiesOnH air g w H)
    (degree : ∀ i, (w i).degree < H.card)
    (run : View g air.reducedDegree false q M air.reducedDegree → PMF Next) :
    (honest g air.reducedDegree false q beta early coins H (FFTIdeal.batchFreedom air.reducedDegree h)
      (witnessMaskPMF p h M)
      (fun a => FFTIdeal.polynomials air g dom.trace ⟨a⟩ P tied w hw dom.positive)).bind run =
    (simulator g air.reducedDegree false q beta early coins H (FFTIdeal.batchFreedom air.reducedDegree h)
      (fun a c => (q a c).fftSimulator g air a P dom (qs a c))).bind run := by
  apply congrArg (PMF.bind · run)
  exact protocol g air.reducedDegree false q beta early coins dom.nonzero dom.domain
    (fun a c z hz => ⟨((qs a c).deep z hz).1, ((qs a c).deep z hz).2.1⟩)
    (fun a c => (qs a c).fri) (fun a c => (q a c).fft_size g air dom (qs a c) budget)
    _ _ _ (fun a => FFTIdeal.polynomials_degree air g dom.trace ⟨a⟩ P tied rules sel pos w hw
      degree dom.positive)
    (fun a c => (q a c).fft_openings g air a P dom (qs a c) tied w hw budget)

end ZkStarks.Coordinates
