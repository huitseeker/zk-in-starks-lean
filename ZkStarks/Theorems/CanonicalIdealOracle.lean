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

end ZkStarks.CanonicalIdeal
