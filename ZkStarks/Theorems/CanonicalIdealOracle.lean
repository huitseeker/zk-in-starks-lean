module
public import ZkStarks.Framework.IdealOracle
public import ZkStarks.Theorems.ToyIdealOracle
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks.CanonicalIdeal

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ}

abbrev Source (p e h hp M n : ℕ) [Fact p.Prime] [Fact (e > 0)] :=
  (Fin M → PolynomialsDegreeLt p h) ×
    (Fin n → Polynomial.degreeLT (GaloisField p e) hp)

local instance : MeasurableSpace (GaloisField p e) := ⊤
local instance : MeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) := ⊤
attribute [local instance] boundedPolynomialFintype

local instance (Q : Finset (GaloisField p e)) : Fintype (JointEvaluationSpace p e Q M) := by
  unfold JointEvaluationSpace
  infer_instance

def sourceLaw (p e h hp M n : ℕ) [Fact p.Prime] [Fact (e > 0)] : Measure (Source p e h hp M n) :=
  (canonicalAIRWitnessMaskMeasure p h M).prod
    (canonicalUniformMasks (Polynomial.degreeLT (GaloisField p e) hp) n)

lemma sourceLaw_isProbabilityMeasure : IsProbabilityMeasure (sourceLaw p e h hp M n) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  let := canonicalUniformMasks_isProbabilityMeasure (n := n) (Polynomial.degreeLT (GaloisField p e) hp)
  unfold sourceLaw
  infer_instance

/-- The common oracle degree is the canonical block size plus quotient masks. -/
def batchFreedom (h hp n : ℕ) : ℕ := ((n + 2) * h) ⌈/⌉ (n + 1) + hp

/-- Compute canonical blocks from the actual randomized AIR quotient and mask
those full blocks before the later verifier queries. -/
def maskedComponents
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) : Fin (n + 1) → Polynomial (GaloisField p e) :=
  canonicalAIRMaskedPolynomials (canonicalBlockSize H.card h n)
    ((CanonicalAIRDecomposition.ofSatisfaction air g hH challenges constraintPoly h_tied
      w hw h (canonicalBlockSize H.card h n) n).components s.1) s.2

def polynomials
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) : Fin (M + (n + 1)) → Polynomial (GaloisField p e) :=
  Fin.append (protocol1OraclePolynomials (H := H) w s.1)
    (maskedComponents air g hH challenges constraintPoly h_tied w hw s)

def observe
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (components : Source p e h hp M n → Fin (n + 1) → Polynomial (GaloisField p e))
    (s : Source p e h hp M n) : CanonicalAIREnlargedOpenings g qs M n :=
  (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) s.1,
    fun i z => (components s i).eval z.val)

lemma observe_law
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) (k : ℕ)
    (components : (Fin M → PolynomialsDegreeLt p h) → Fin (n + 1) → Polynomial (GaloisField p e)) :
    Measure.map (observe g qs w (fun s => canonicalAIRMaskedPolynomials k (components s.1) s.2))
        (sourceLaw p e h hp M n) =
      canonicalAIRHonestOpenings g qs w k n hp components := by
  let := canonicalUniformMasks_isProbabilityMeasure (n := n) (Polynomial.degreeLT (GaloisField p e) hp)
  rw [sourceLaw, Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  unfold canonicalAIRHonestOpenings canonicalPolynomialJointLaw
  apply Measure.bind_congr_right
  filter_upwards [] with r
  rw [canonicalPolynomialMaskMeasure,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  funext t
  dsimp only [Function.comp_def, observe]
  congr 1
  exact canonicalAIRMaskedPolynomials_eval k (components r) t (toyWitnessQuerySet qs)

/-- Derive the full source degree from AIR rules, the computed quotient, and
its ceiling-sized canonical blocks. -/
theorem polynomials_degree
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ n + 2)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (s : Source p e h hp M n) (i : Fin (M + (n + 1))) :
    (polynomials air g hH challenges constraintPoly h_tied w hw s i).degree <
      (H.card + batchFreedom h hp n : ℕ) := by
  let k := canonicalBlockSize H.card h n
  have hsize : k + hp = H.card + batchFreedom h hp n := by
    simp only [k, canonicalBlockSize, batchFreedom, Nat.add_assoc]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [polynomials, Fin.append_left]
    apply (protocol1OraclePolynomials_degree w hwdegree s.1 j).trans_le
    have hle : H.card + h ≤ H.card + batchFreedom h hp n :=
      (canonicalBlockSize_covers_witness H.card h n).trans
        ((Nat.le_add_right k hp).trans_eq hsize)
    exact_mod_cast hle
  · rw [polynomials, Fin.append_right]
    let dq := AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied
      (canonicalAIRRandomizedWitness H w s.1)
      (canonicalAIRRandomizedWitness_satisfies air g hH w hw s.1)
    have hrandom : ∀ j, (canonicalAIRRandomizedWitness H w s.1 j).natDegree < H.card + h := by
      intro j
      by_cases hz : canonicalAIRRandomizedWitness H w s.1 j = 0
      · rw [hz, Polynomial.natDegree_zero]
        omega
      · apply (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
        have hdeg := protocol1OraclePolynomials_degree (e := e) w hwdegree s.1 j
        rwa [protocol1OraclePolynomials, Polynomial.degree_map] at hdeg
    have hqnat := dq.quotient_degree_lt_paper_budget air H g challenges constraintPoly
      (canonicalAIRRandomizedWitness H w s.1) h h_rules h_sel hrandom hpos
    have hq : dq.quotient.degree < (k * (n + 1) : ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast (hqnat.trans_le (canonicalBlockSize_covers_quotient H.card h n)))
    have hblocks := canonicalAIRBlocks_degree_lt k n dq.quotient hq
    have hmasked := canonicalMaskPolynomials_degree k (canonicalAIRBlocks k n dq.quotient)
      hblocks (fun j => (s.2 j).val) (fun j => Polynomial.mem_degreeLT.mp (s.2 j).property) j
    rw [hsize] at hmasked
    have htcast : (fun i : Fin n => (s.2 (Fin.cast (Nat.succ_sub_one n) i)).val) =
        (fun i : Fin n => (s.2 i).val) := by
      funext i
      congr 2
    change (canonicalMaskValues (Polynomial.X ^ k) (canonicalAIRBlocks k n dq.quotient)
      (fun i : Fin n => (s.2 (Fin.cast (Nat.succ_sub_one n) i)).val) j).degree < _
    rw [htcast]
    exact hmasked

def values (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (v : CanonicalAIREnlargedOpenings g qs M n) :
    Fin (M + (n + 1)) → toyWitnessQuerySet qs → GaloisField p e :=
  Fin.append (fun i z => v.1 i (canonicalAIRQueryPoint g qs z)) v.2

lemma polynomials_values
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) (i : Fin (M + (n + 1))) (z : toyWitnessQuerySet qs) :
    (polynomials air g hH challenges constraintPoly h_tied w hw s i).eval z.val =
      values g qs (observe g qs w
        (maskedComponents air g hH challenges constraintPoly h_tied w hw) s) i z := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [polynomials, values, observe, protocol1OraclePolynomials,
      canonicalAIRRandomizedWitness, jointRandomizedWitnessEvaluationFun,
      randomizedWitnessEvaluationFun, randomizedWitnessEval, canonicalAIRQueryPoint,
      Polynomial.aeval_def]
  · simp only [polynomials, values, observe, Fin.append_right]

section VerifierCoins

variable {Coins : Type*} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins] [Countable Coins]
variable (g : ZMod p) (queries : GaloisField p e → Coins → QuerySet' p e H h n_F n_D)

abbrev View := IdealOracle.View (p := p) (e := e) (fun a c => (queries a c).Q_D)
  (fun a c => CanonicalAIREnlargedOpenings g (queries a c) M n)

abbrev QueryView := Σ a : GaloisField p e, Σ c : Coins,
  AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) (queries a c).Q_F (queries a c).Q_D ×
    MaskBatchTranscript p e (queries a c).Q_D

def project (v : View (M := M) (n := n) g queries) : QueryView (M := M) (n := n) queries :=
  ⟨v.1, ⟨v.2.1, (canonicalAIRProjectOpenings g (queries v.1 v.2.1) v.2.2.1, v.2.2.2)⟩⟩

def honestLaw
    (air : AIRConstraintSystem p (GaloisField p e) M C) (hH : H.image (g * ·) = H)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (points : ∀ a c, Fin n_F → (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) (coins : GaloisField p e → Measure Coins)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H) (hp : ℕ) :
    Measure (View (M := M) (n := n) g queries) :=
  IdealOracle.honestLaw (H := H) (hdeg := batchFreedom h hp n)
    (fun a c => (queries a c).Q_D) lambda (fun a c j => (points a c j).val)
    (sourceLaw p e h hp M n) early coins
    (fun a c => observe g (queries a c) w
      (maskedComponents air g hH ⟨a⟩ constraintPoly h_tied w hw))
    (fun a => polynomials air g hH ⟨a⟩ constraintPoly h_tied w hw)

def simulatorLaw
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (points : ∀ a c, Fin n_F → (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) (coins : GaloisField p e → Measure Coins) (hp : ℕ) :
    Measure (View (M := M) (n := n) g queries) :=
  IdealOracle.simulatorLaw (H := H) (hdeg := batchFreedom h hp n)
    (fun a c => toyWitnessQuerySet (queries a c)) (fun a c => (queries a c).Q_D)
    lambda (fun a c j => (points a c j).val) early coins
    (fun a c => canonicalAIRSimulatorOpenings air g (queries a c) ⟨a⟩ (canonicalBlockSize H.card h n) n hp)
    (fun a c => values g (queries a c))

omit [Countable Coins] in
lemma honestLaw_isProbabilityMeasure
    (air : AIRConstraintSystem p (GaloisField p e) M C) (hH : H.image (g * ·) = H)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (points : ∀ a c, Fin n_F → (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H) :
    IsProbabilityMeasure
      (honestLaw (n := n) g queries air hH constraintPoly h_tied points lambda early coins w hw hp) := by
  let := sourceLaw_isProbabilityMeasure (p := p) (e := e) (h := h) (hp := hp) (M := M) (n := n)
  unfold honestLaw
  exact IdealOracle.honestLaw_isProbabilityMeasure _ _ _ _ early coins hcoins _ _

omit [Countable Coins] in
lemma simulatorLaw_isProbabilityMeasure
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (points : ∀ a c, Fin n_F → (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a)) :
    IsProbabilityMeasure (simulatorLaw (n := n) g queries air points lambda early coins hp) := by
  unfold simulatorLaw
  exact IdealOracle.simulatorLaw_isProbabilityMeasure _ _ _ _ early coins hcoins _
    (fun a c => canonicalAIRSimulatorOpenings_isProbabilityMeasure (n := n) (hp := hp)
      air g (queries a c) ⟨a⟩ (canonicalBlockSize H.card h n)) _

theorem honestLaw_eq_simulatorLaw
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ n + 2)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (points : ∀ a c, Fin n_F → (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
    (hdeep : ∀ a c (x : (queries a c).Q_D) j,
      algebraMap (ZMod p) (GaloisField p e) x.val ≠ (points a c j).val)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card) :
    honestLaw (n := n) g queries air hH constraintPoly h_tied points lambda early coins w hw hp =
      simulatorLaw (n := n) g queries air points lambda early coins hp := by
  let := sourceLaw_isProbabilityMeasure (p := p) (e := e) (h := h) (hp := hp) (M := M) (n := n)
  have hQ (a : GaloisField p e) (c : Coins) :
      (toyWitnessQuerySet (queries a c)).card ≤ H.card + batchFreedom h hp n := by
    have he : 1 ≤ e := Nat.succ_le_of_lt (Fact.out : 0 < e)
    have hcounts : n_F + n_D ≤ h := by nlinarith [Nat.mul_le_mul_right n_F he]
    have hsize : canonicalBlockSize H.card h n + hp = H.card + batchFreedom h hp n := by
      simp only [canonicalBlockSize, batchFreedom, Nat.add_assoc]
    have hbound : h ≤ H.card + batchFreedom h hp n :=
      (Nat.le_add_left h H.card).trans
        ((canonicalBlockSize_covers_witness H.card h n).trans
          ((Nat.le_add_right _ hp).trans_eq hsize))
    calc
      (toyWitnessQuerySet (queries a c)).card ≤ (queries a c).Q_F.card + (queries a c).Q_D.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ n_F + n_D := Nat.add_le_add (queries a c).h_Q_F_card (queries a c).h_Q_D_card
      _ ≤ H.card + batchFreedom h hp n := hcounts.trans hbound
  unfold honestLaw simulatorLaw
  apply IdealOracle.honestLaw_eq_simulatorLaw _ _ _ _ hQ
    (fun a c j => Finset.mem_union_left _ (points a c j).property)
    (fun a c x hx => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    hdeep _ _ _ hcoins _ _ _ _
    (fun a => polynomials_degree air g hH ⟨a⟩ constraintPoly h_tied h_rules h_sel hpos w hw hwdegree)
    (fun a c => polynomials_values air g hH (queries a c) ⟨a⟩ constraintPoly h_tied w hw)
  intro a c
  unfold maskedComponents
  rw [observe_law,
    canonicalAIR_openings_simulator_correct air g hg hH (queries a c) hbudget hpbudget
      ⟨a⟩ constraintPoly h_tied w (canonicalBlockSize H.card h n)]

end VerifierCoins

end ZkStarks.CanonicalIdeal

namespace ZkStarks

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ}

local instance canonicalIdealProtocolFieldMeasurableSpace : MeasurableSpace (GaloisField p e) := ⊤

/-- Canonical ideal-oracle HVZK. Actual full polynomials supply openings and
batching, and the simulator constructs the surrogates used by Lemma 2. Oracle
families are fixed before their relevant verifier choices. -/
-- span: paper=thm:zk:canonical
theorem theorem7_canonical_hvzk
    {Coins Next : Type*} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
    [Countable Coins] [MeasurableSpace Next]
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (queries : GaloisField p e → Coins → QuerySet' p e H h n_F n_D)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_reduced : air.reducedDegree = n + 1)
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ air.reducedDegree + 1)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (points : ∀ a c, Fin n_F → (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
    (hdeep : ∀ a c (x : (queries a c).Q_D) j,
      algebraMap (ZMod p) (GaloisField p e) x.val ≠ (points a c j).val)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (continuation : CanonicalIdeal.QueryView (M := M) (n := n) queries → ProbabilityMeasure Next) :
    (CanonicalIdeal.honestLaw (n := n) g queries air hH constraintPoly h_tied points lambda early coins w hw hp).bind
        (fun v => (continuation (CanonicalIdeal.project g queries v)).toMeasure) =
      (CanonicalIdeal.simulatorLaw (n := n) g queries air points lambda early coins hp).bind
        (fun v => (continuation (CanonicalIdeal.project g queries v)).toMeasure) := by
  have h_rules' : ∀ i, (constraintPoly i).totalDegree ≤ n + 2 := by
    simpa only [h_reduced, Nat.add_assoc] using h_rules
  rw [CanonicalIdeal.honestLaw_eq_simulatorLaw g queries air hg hH constraintPoly h_tied
    h_rules' h_sel hpos points lambda early coins hcoins hbudget hpbudget hdeep w hw hwdegree]

end ZkStarks
