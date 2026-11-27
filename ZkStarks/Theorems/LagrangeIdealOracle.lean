module
public import ZkStarks.Theorems.LagrangeAIRIntegration
public import ZkStarks.Theorems.ToyIdealOracle
public import ZkStarks.Framework.AIRBatchClaims
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks.LagrangeIdeal

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ}

abbrev Source (p e h hp M n : ℕ) [Fact p.Prime] [Fact (e > 0)] :=
  (Fin M → PolynomialsDegreeLt p h) ×
    (Fin n → Polynomial.degreeLT (GaloisField p e) hp)

local instance : MeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) := ⊤
local instance : MeasurableSpace (GaloisField p e) := ⊤
local instance (Q : Finset (GaloisField p e)) : Fintype (JointEvaluationSpace p e Q M) := by
  unfold JointEvaluationSpace
  infer_instance
attribute [local instance] boundedPolynomialFintype

/-- Independent witness masks and quotient masks, both retained as full
polynomials in the prover state. -/
def sourceLaw (p e h hp M n : ℕ) [Fact p.Prime] [Fact (e > 0)] :
    Measure (Source p e h hp M n) :=
  (canonicalAIRWitnessMaskMeasure p h M).prod
    (canonicalUniformMasks (Polynomial.degreeLT (GaloisField p e) hp) n)

lemma sourceLaw_isProbabilityMeasure : IsProbabilityMeasure (sourceLaw p e h hp M n) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  let := canonicalUniformMasks_isProbabilityMeasure (n := n) (Polynomial.degreeLT (GaloisField p e) hp)
  unfold sourceLaw
  infer_instance

/-- The honest quotient oracles depend on the full randomized witness and the
AIR batching challenge, before later DEEP and FRI queries. -/
def maskedComponents
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) : Fin (n + 1) → Polynomial (GaloisField p e) :=
  lagrangeMaskPolynomials G.vanishing G.constants
    (lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw s.1)
    (fun j => (s.2 j).val)

/-- One common family supplies both the permitted openings and the DEEP batch. -/
def polynomials
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) : Fin (M + (n + 1)) → Polynomial (GaloisField p e) :=
  Fin.append (protocol1OraclePolynomials (H := H) w s.1)
    (maskedComponents G air g hH challenges constraintPoly h_tied w hw s)

/-- Enlarged openings used internally for the masking proof. -/
def observe
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (components : Source p e h hp M n → Fin (n + 1) → Polynomial (GaloisField p e))
    (s : Source p e h hp M n) : CanonicalAIREnlargedOpenings g qs M n :=
  (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) s.1,
    fun i z => (components s i).eval z.val)

lemma observe_law
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (components : (Fin M → PolynomialsDegreeLt p h) → Fin (n + 1) → Polynomial (GaloisField p e)) :
    Measure.map (observe g qs w (fun s => lagrangeMaskPolynomials G.vanishing G.constants
        (components s.1) (fun j => (s.2 j).val))) (sourceLaw p e h hp M n) =
      lagrangeAIRHonestOpenings G g qs w hp components := by
  let := canonicalUniformMasks_isProbabilityMeasure (n := n) (Polynomial.degreeLT (GaloisField p e) hp)
  rw [lagrangeAIRHonestOpenings_eq_polynomial_map, sourceLaw, Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [] with r
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- Both kinds of honest oracle fit the exact common Lagrange source budget. -/
theorem polynomials_degree
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (hcard : ∀ i, (G.cosets i).card = H.card)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ n + 2)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1)
    (hpos : 1 ≤ h)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (s : Source p e h hp M n) (i : Fin (M + (n + 1))) :
    (polynomials G air g hH challenges constraintPoly h_tied w hw s i).degree <
      (H.card + max ((n + 2) * h) hp : ℕ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [polynomials, Fin.append_left]
    apply (protocol1OraclePolynomials_degree w hwdegree s.1 j).trans_le
    have hle : h ≤ max ((n + 2) * h) hp :=
      (by nlinarith : h ≤ (n + 2) * h).trans (le_max_left _ _)
    exact_mod_cast Nat.add_le_add_left hle H.card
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
    have hq : dq.quotient.degree < ((n + 1) * H.card + (n + 2) * h : ℕ) :=
      (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hqnat)
    exact G.maskedComponents_degree dq.quotient H.card ((n + 2) * h) hp hcard hq s.2 j

lemma polynomials_values
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (s : Source p e h hp M n) (i : Fin (M + (n + 1))) (z : AIRBatch.querySets g qs i) :
    (polynomials G air g hH challenges constraintPoly h_tied w hw s i).eval z.val =
      AIRBatch.values g qs (observe g qs w
        (maskedComponents G air g hH challenges constraintPoly h_tied w hw) s) i z := by
  revert z
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro z
    simp [polynomials, AIRBatch.values, observe, protocol1OraclePolynomials,
      canonicalAIRRandomizedWitness, jointRandomizedWitnessEvaluationFun,
      randomizedWitnessEvaluationFun, randomizedWitnessEval,
      Polynomial.aeval_def]
  · intro z
    simp [polynomials, AIRBatch.values, observe, Fin.append_right]

section FullProtocol

variable {Coins : Type*} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins] [Countable Coins]
variable (g : ZMod p) (queries : GaloisField p e → Coins → QuerySet' p e H h n_F n_D)

abbrev FullView := IdealOracle.View (p := p) (e := e) (fun a c => (queries a c).Q_D)
  (fun a c => CanonicalAIREnlargedOpenings g (queries a c) M n)

abbrev FullQueryView := Σ a : GaloisField p e, Σ c : Coins,
  AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) (queries a c).Q_F (queries a c).Q_D ×
    MaskBatchTranscript p e (queries a c).Q_D

def fullProject (v : FullView (M := M) (n := n) g queries) : FullQueryView (M := M) (n := n) queries :=
  ⟨v.1, ⟨v.2.1, (canonicalAIRProjectOpenings g (queries v.1 v.2.1) v.2.2.1, v.2.2.2)⟩⟩

/-- Witness masks precede the AIR challenge. The actual quotient oracles and
mask R precede the later independent verifier choices. -/
def fullHonestLaw
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C) (hH : H.image (g * ·) = H)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (points : ∀ a c, Fin n_F ≃ (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) (coins : GaloisField p e → Measure Coins)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H) (hp : ℕ) :
    Measure (FullView (M := M) (n := n) g queries) :=
  IdealOracle.honestLaw (H := H) (hdeg := max ((n + 2) * h) hp)
    (fun a c => (queries a c).Q_D) lambda (fun _ _ => AIRBatch.family)
    (fun a c => AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) 1
      (fun j => (points a c j).val))
    (sourceLaw p e h hp M n) early coins
    (fun a c => observe g (queries a c) w
      (maskedComponents G air g hH ⟨a⟩ constraintPoly h_tied w hw))
    (fun a => polynomials G air g hH ⟨a⟩ constraintPoly h_tied w hw)

def fullSimulatorLaw
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (points : ∀ a c, Fin n_F ≃ (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) (coins : GaloisField p e → Measure Coins) (hp : ℕ) :
    Measure (FullView (M := M) (n := n) g queries) :=
  IdealOracle.simulatorLaw (H := H) (hdeg := max ((n + 2) * h) hp)
    (fun a c => AIRBatch.querySets g (queries a c)) (fun a c => (queries a c).Q_D)
    lambda (fun _ _ => AIRBatch.family)
    (fun a c => AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) 1
      (fun j => (points a c j).val)) early coins
    (fun a c => lagrangeAIRSimulatorOpenings G air g (queries a c) ⟨a⟩ hp)
    (fun a c => AIRBatch.values g (queries a c))

omit [Countable Coins] in
lemma fullHonestLaw_isProbabilityMeasure
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C) (hH : H.image (g * ·) = H)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (points : ∀ a c, Fin n_F ≃ (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H) :
    IsProbabilityMeasure
      (fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw hp) := by
  let := sourceLaw_isProbabilityMeasure (p := p) (e := e) (h := h) (hp := hp) (M := M) (n := n)
  unfold fullHonestLaw
  exact IdealOracle.honestLaw_isProbabilityMeasure _ _ _ _ _ early coins hcoins _ _

omit [Countable Coins] in
lemma fullSimulatorLaw_isProbabilityMeasure
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (points : ∀ a c, Fin n_F ≃ (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a)) :
    IsProbabilityMeasure (fullSimulatorLaw g queries G air points lambda early coins hp) := by
  unfold fullSimulatorLaw
  exact IdealOracle.simulatorLaw_isProbabilityMeasure _ _ _ _ _ early coins hcoins _
    (fun a c => lagrangeAIRSimulatorOpenings_isProbabilityMeasure (hp := hp) G air g (queries a c) ⟨a⟩) _

theorem fullHonestLaw_eq_simulatorLaw
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (hcard : ∀ i, (G.cosets i).card = H.card)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ n + 2)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (points : ∀ a c, Fin n_F ≃ (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
    (hsafe : ∀ a c i z, z ∈ toyWitnessQuerySet (queries a c) → z ∉ G.cosets i)
    (hdeep : ∀ a c (x : (queries a c).Q_D) (j : AIRBatch.Claim M (n + 1) n_F),
      algebraMap (ZMod p) (GaloisField p e) x.val ≠
        AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) 1
          (fun j => (points a c j).val) j)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card) :
    fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw hp =
      fullSimulatorLaw g queries G air points lambda early coins hp := by
  let := sourceLaw_isProbabilityMeasure (p := p) (e := e) (h := h) (hp := hp) (M := M) (n := n)
  have hQ (a : GaloisField p e) (c : Coins) (i : Fin (M + (n + 1))) :
      (AIRBatch.querySets g (queries a c) i).card ≤ H.card + max ((n + 2) * h) hp := by
    have hbig : h ≤ max ((n + 2) * h) hp :=
      (by nlinarith : h ≤ (n + 2) * h).trans (le_max_left _ _)
    exact (AIRBatch.querySets_card g (queries a c) hbudget i).trans (by omega)
  unfold fullHonestLaw fullSimulatorLaw
  apply IdealOracle.honestLaw_eq_simulatorLaw _ _ _ _ _ hQ
    (fun a c => AIRBatch.point_mem g (queries a c) (points a c))
    (fun a c => AIRBatch.fri_mem g (queries a c)) hdeep _ _ _ hcoins _ _ _ _
    (fun a => polynomials_degree G hcard air g hH ⟨a⟩ constraintPoly h_tied h_rules h_sel hpos w hw hwdegree)
    (fun a c => polynomials_values G air g hH (queries a c) ⟨a⟩ constraintPoly h_tied w hw)
  intro a c
  unfold maskedComponents
  rw [observe_law,
    lagrangeAIR_openings_simulator_correct G air g hg hH (queries a c) (hsafe a c)
      hbudget hpbudget ⟨a⟩ constraintPoly h_tied w hw]

end FullProtocol

end ZkStarks.LagrangeIdeal

namespace ZkStarks

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ}

local instance : MeasurableSpace (GaloisField p e) := ⊤

/-- Lagrange ideal-oracle HVZK with the paper's degree and masking budgets.
The simulator constructs surrogates from the opening law and invokes Lemma 2
for the actual full polynomial batch before the FRI continuation. -/
-- span: paper=thm:zk:lagrange
theorem theorem8_lagrange_hvzk
    {Coins Next : Type*} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
    [Countable Coins] [MeasurableSpace Next]
    (G : LagrangeCosetGeometry (GaloisField p e) n)
    (hcard : ∀ i, (G.cosets i).card = H.card)
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (queries : GaloisField p e → Coins → QuerySet' p e H h n_F n_D)
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (h_reduced : air.reducedDegree = n + 1)
    (h_rules : ∀ i, (constraintPoly i).totalDegree ≤ air.reducedDegree + 1)
    (h_sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
    (points : ∀ a c, Fin n_F ≃ (queries a c).Q_F)
    (lambda : GaloisField p e → Coins → GaloisField p e)
    (early : Measure (GaloisField p e)) [IsProbabilityMeasure early]
    (coins : GaloisField p e → Measure Coins) (hcoins : ∀ a, IsProbabilityMeasure (coins a))
    (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
    (hsafe : ∀ a c i z, z ∈ toyWitnessQuerySet (queries a c) → z ∉ G.cosets i)
    (hdeep : ∀ a c (x : (queries a c).Q_D) (j : AIRBatch.Claim M (n + 1) n_F),
      algebraMap (ZMod p) (GaloisField p e) x.val ≠
        AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) 1
          (fun j => (points a c j).val) j)
    (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)
    (hwdegree : ∀ i, (w i).degree < H.card)
    (continuation : LagrangeIdeal.FullQueryView (M := M) (n := n) queries → ProbabilityMeasure Next) :
    (LagrangeIdeal.fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw hp).bind
        (fun v => (continuation (LagrangeIdeal.fullProject g queries v)).toMeasure) =
      (LagrangeIdeal.fullSimulatorLaw g queries G air points lambda early coins hp).bind
        (fun v => (continuation (LagrangeIdeal.fullProject g queries v)).toMeasure) := by
  have h_rules' : ∀ i, (constraintPoly i).totalDegree ≤ n + 2 := by
    simpa only [h_reduced, Nat.add_assoc] using h_rules
  rw [LagrangeIdeal.fullHonestLaw_eq_simulatorLaw g queries G hcard air hg hH constraintPoly
    h_tied h_rules' h_sel hpos points lambda early coins hcoins hbudget hpbudget hsafe hdeep w hw hwdegree]

end ZkStarks
