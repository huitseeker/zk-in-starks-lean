module
public import ZkStarks.Lemmas.CanonicalMasking
public import ZkStarks.Lemmas.Canonical
public import ZkStarks.Lemmas.AIRSatisfaction
public import ZkStarks.Lemmas.Evaluation
public import ZkStarks.Framework.Protocol3Coins
public import ZkStarks.Theorems.AIRZK
public import ZkStarks.Theorems.ToyZK
public import ZkStarks.Framework.ObservationZK
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal Classical
open Polynomial MeasureTheory ZkStarks.Prob

namespace ZkStarks

/-! The canonical opening law combines three facts: the enlarged witness
evaluations are witness-independent, the AIR identity determines the quotient
values from them, and independent polynomial masks hide the remaining component
values. The final projection gives the transcript in Lemma 4. Theorem 7 composes
this law with the existing conditional verifier-view model. -/

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h n_F n_D M C n hp : ℕ}

/-- Witness observations also include shifted base-field queries. They determine
the overall quotient at every point where a component is opened. -/
def canonicalAIRWitnessQueries (g : ZMod p) (qs : QuerySet' p e H h n_F n_D) :
    Finset (GaloisField p e) :=
  lagrangeFullWitnessQuerySet (algebraMap (ZMod p) (GaloisField p e) g)
    qs.Q_F (qs.Q_D ∪ qs.Q_D.image (g * ·))

lemma canonicalAIRWitnessQueries_degreeReduction
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) :
    EvaluationRangeDegreeReduction (canonicalAIRWitnessQueries g qs) h := by
  let D := qs.Q_D ∪ qs.Q_D.image (g * ·)
  have hD : D.card ≤ 2 * n_D := by
    calc
      D.card ≤ qs.Q_D.card + (qs.Q_D.image (g * ·)).card := Finset.card_union_le _ _
      _ ≤ qs.Q_D.card + qs.Q_D.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 * n_D := by have := qs.h_Q_D_card; omega
  have h_degree :
      (lagrangeFullWitnessMixedQueryVanishingProduct
        (algebraMap (ZMod p) (GaloisField p e) g) qs.Q_F D).degree ≤ (h : WithBot ℕ) := by
    apply (lagrangeFullWitnessMixedQueryVanishingProduct_degree_le _ _ _).trans
    exact_mod_cast (show e * qs.Q_F.card + e * qs.Q_F.card + D.card ≤ h by
      nlinarith [Nat.mul_le_mul_left e qs.h_Q_F_card])
  exact evaluationRangeDegreeReduction_of_base_vanishing _ h
    (lagrangeFullWitnessMixedQueryVanishingProduct_monic _ _ _) h_degree
    (lagrangeFullWitnessMixedQueryVanishingProduct_eval₂_eq_zero _ _ _)

/-- Component openings can be interpolated below the trace-domain degree,
so the simulator's representatives satisfy the batch-opening degree bound. -/
theorem canonicalAIR_simulator_interpolants
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (h_upper : h ≤ H.card)
    (values : Fin (n + 1) → toyWitnessQuerySet qs → GaloisField p e) :
    ∃ components : Fin (n + 1) → Polynomial.degreeLT (GaloisField p e) H.card,
      ∀ i z, (components i).val.eval z.val = values i z := by
  have he : 1 ≤ e := Nat.succ_le_of_lt (Fact.out : 0 < e)
  have hcounts : n_F + n_D ≤ h := by
    nlinarith [Nat.mul_le_mul_right n_F he]
  have hQ : (toyWitnessQuerySet qs).card ≤ H.card := by
    calc
      (toyWitnessQuerySet qs).card ≤ qs.Q_F.card + qs.Q_D.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ n_F + n_D := Nat.add_le_add qs.h_Q_F_card qs.h_Q_D_card
      _ ≤ H.card := hcounts.trans h_upper
  choose components hcomponents using
    fun i => canonical_bounded_interpolation (toyWitnessQuerySet qs) hQ (values i)
  exact ⟨components, hcomponents⟩

omit [Fact (e > 0)] in
/-- Multiplication by the trace shift permutes the trace domain. -/
lemma canonicalAIR_shift_mem_iff
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (z : GaloisField p e) :
    algebraMap (ZMod p) (GaloisField p e) g * z ∈
        H.image (algebraMap (ZMod p) (GaloisField p e)) ↔
      z ∈ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  let f := algebraMap (ZMod p) (GaloisField p e)
  have hfg : f g ≠ 0 := (map_ne_zero f).mpr hg
  constructor
  · rintro hz
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hz
    rw [← hH] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    exact mul_left_cancel₀ hfg (by simpa only [map_mul] using heq)
  · rintro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨g * x, ?_, map_mul _ _ _⟩
    rw [← hH]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma canonicalAIRWitnessQueries_disjoint
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D) :
    ∀ z ∈ canonicalAIRWitnessQueries g qs,
      z ∉ H.image (algebraMap (ZMod p) (GaloisField p e)) := by
  apply lagrangeFullWitnessQuerySet_disjoint_from_trace_of_shifted
  · exact qs.h_Q_F_disjoint
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact qs.h_Q_D_disjoint x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      intro hgy
      have hyH : y ∈ H := by
        rw [← hH] at hgy
        obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hgy
        simpa only [mul_left_cancel₀ hg heq] using hz
      exact qs.h_Q_D_disjoint y hy hyH
  · intro z hz hgz
    exact qs.h_Q_F_disjoint z hz ((canonicalAIR_shift_mem_iff g hg hH z).mp hgz)

lemma canonicalAIRQuery_mem
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (z : toyWitnessQuerySet qs) : z.val ∈ canonicalAIRWitnessQueries g qs := by
  rcases Finset.mem_union.mp z.property with hz | hz
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hz
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, heq⟩

lemma canonicalAIRShiftedQuery_mem
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (z : toyWitnessQuerySet qs) :
    algebraMap (ZMod p) (GaloisField p e) g * z.val ∈ canonicalAIRWitnessQueries g qs := by
  rcases Finset.mem_union.mp z.property with hz | hz
  · exact Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.val, hz, rfl⟩))
  · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hz
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨g * x, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩), ?_⟩
    simp only [lagrangeBaseQueryPoint, map_mul, heq]

def canonicalAIRQueryPoint
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (z : toyWitnessQuerySet qs) : galoisClosure (canonicalAIRWitnessQueries g qs) :=
  ⟨z.val, lagrange_mem_galoisClosure_of_mem (canonicalAIRQuery_mem g qs z)⟩

def canonicalAIRShiftedQueryPoint
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (z : toyWitnessQuerySet qs) : galoisClosure (canonicalAIRWitnessQueries g qs) :=
  ⟨algebraMap (ZMod p) (GaloisField p e) g * z.val,
    lagrange_mem_galoisClosure_of_mem (canonicalAIRShiftedQuery_mem g qs z)⟩

/-- The prover's full randomized witness polynomials, before any evaluation. -/
def canonicalAIRRandomizedWitness
    (H : Finset (ZMod p)) (w : Fin M → Polynomial (ZMod p))
    (r : Fin M → PolynomialsDegreeLt p h) : Fin M → Polynomial (ZMod p) :=
  fun i => w i + vanishingPoly H * (r i).val

lemma canonicalAIRRandomizedWitness_eval
    (w : Fin M → Polynomial (ZMod p)) (r : Fin M → PolynomialsDegreeLt p h)
    (Q : Finset (GaloisField p e)) (z : galoisClosure Q) (i : Fin M) :
    witnessEvalAt (K := GaloisField p e) (canonicalAIRRandomizedWitness H w r) z i =
      jointRandomizedWitnessEvaluationFun H w Q r i z := by
  simp [witnessEvalAt, canonicalAIRRandomizedWitness, jointRandomizedWitnessEvaluationFun,
    randomizedWitnessEvaluationFun, randomizedWitnessEval, Polynomial.eval₂_add,
    Polynomial.eval₂_mul]

omit [Fact (e > 0)] in
lemma canonicalAIRRandomizedWitness_on_trace
    (w : Fin M → Polynomial (ZMod p)) (r : Fin M → PolynomialsDegreeLt p h)
    (x : ZMod p) (hx : x ∈ H) :
    witnessEvalAt (K := GaloisField p e) (canonicalAIRRandomizedWitness H w r)
        (algebraMap (ZMod p) (GaloisField p e) x) =
      witnessEvalAt (K := GaloisField p e) w
        (algebraMap (ZMod p) (GaloisField p e) x) := by
  funext i
  simp [witnessEvalAt, canonicalAIRRandomizedWitness, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_at_apply, vanishingPoly.vanishes_on x hx]

omit [Fact (e > 0)] in
lemma canonicalAIRRandomizedWitness_satisfies
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (w : Fin M → Polynomial (ZMod p))
    (hw : airTraceSatisfiesOnH air g w H)
    (r : Fin M → PolynomialsDegreeLt p h) :
    airTraceSatisfiesOnH air g (canonicalAIRRandomizedWitness H w r) H := by
  rintro i ⟨z, hz⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hgx : g * x ∈ H := by
    rw [← hH]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hshift : shiftedWitnessEvalAt (K := GaloisField p e) g
      (canonicalAIRRandomizedWitness H w r) (embedBasePoint x) =
        shiftedWitnessEvalAt (K := GaloisField p e) g w (embedBasePoint x) := by
    simpa only [shiftedWitnessEvalAt, embedBasePoint, ← map_mul] using
      canonicalAIRRandomizedWitness_on_trace w r (g * x) hgx
  have hcur : witnessEvalAt (K := GaloisField p e) (canonicalAIRRandomizedWitness H w r)
      (embedBasePoint x) = witnessEvalAt (K := GaloisField p e) w (embedBasePoint x) :=
    canonicalAIRRandomizedWitness_on_trace w r x hx
  simpa only [hshift, hcur] using
    hw i ⟨embedBasePoint x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- Independent uniform witness masks, using the normalization of the existing
joint evaluation law. -/
def canonicalAIRWitnessMaskMeasure (p : ℕ) [Fact p.Prime] (h M : ℕ) :
    Measure (Fin M → PolynomialsDegreeLt p h) :=
  (Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal)⁻¹ •
    Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h)

lemma canonicalAIR_observation_law
    (w : Fin M → Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) :
    Measure.map (jointRandomizedWitnessEvaluationFun H w Q)
        (canonicalAIRWitnessMaskMeasure p h M) =
      jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h := by
  rw [canonicalAIRWitnessMaskMeasure,
    Measure.map_smul _ (Measurable.of_discrete.aemeasurable)]
  rfl

/-- The AIR determines the overall quotient values from the enlarged witness
observations. No individual coefficient block needs to be reconstructed. -/
def canonicalAIRTotal
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e))
    (v : JointEvaluationSpace p e (canonicalAIRWitnessQueries g qs) M)
    (z : toyWitnessQuerySet qs) : GaloisField p e :=
  overallConstraintFromWitnessValues air challenges z.val
    (fun i => v i (canonicalAIRQueryPoint g qs z))
    (fun i => v i (canonicalAIRShiftedQueryPoint g qs z)) /
      (vanishingPoly (embeddedTraceDomain (K := GaloisField p e) H)).eval z.val

/-- The decomposition contract is algebraic: components are computed from the
full randomized witness, and their weighted sum is its derived AIR quotient. -/
structure CanonicalAIRDecomposition
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (w : Fin M → Polynomial (ZMod p)) (H : Finset (ZMod p))
    (h k n : ℕ) where
  components : (Fin M → PolynomialsDegreeLt p h) → Fin (n + 1) → Polynomial (GaloisField p e)
  quotient_identity : ∀ r,
    vanishingPoly (embeddedTraceDomain (K := GaloisField p e) H) *
        canonicalDecompositionPolynomial k (components r) =
      airOverallConstraintPoly air g challenges constraintPoly (canonicalAIRRandomizedWitness H w r)

lemma canonicalAIRDecomposition_total
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (k : ℕ)
    (data : CanonicalAIRDecomposition air g challenges constraintPoly w H h k n)
    (r : Fin M → PolynomialsDegreeLt p h) :
    canonicalValueSum (fun z : toyWitnessQuerySet qs => z.val ^ k)
        (fun i z => (data.components r i).eval z.val) =
      canonicalAIRTotal air g qs challenges
        (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r) := by
  funext z
  have hz : (vanishingPoly (embeddedTraceDomain (K := GaloisField p e) H)).eval z.val ≠ 0 := by
    intro heq
    exact toyWitnessQuerySet_disjoint qs z.val z.property
      (vanishingPoly.eval_eq_zero_iff_mem.mp heq)
  have heq := congrArg (fun f : Polynomial (GaloisField p e) => f.eval z.val)
    (data.quotient_identity r)
  rw [Polynomial.eval_mul, airOverallConstraintPoly_eval air g challenges constraintPoly
    h_tied (canonicalAIRRandomizedWitness H w r)] at heq
  have hcur : witnessEvalAt (K := GaloisField p e) (canonicalAIRRandomizedWitness H w r) z.val =
      fun i => jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r i
        (canonicalAIRQueryPoint g qs z) := by
    funext i
    exact canonicalAIRRandomizedWitness_eval w r _ (canonicalAIRQueryPoint g qs z) i
  have hshift : shiftedWitnessEvalAt (K := GaloisField p e) g
      (canonicalAIRRandomizedWitness H w r) z.val =
      fun i => jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r i
        (canonicalAIRShiftedQueryPoint g qs z) := by
    funext i
    exact canonicalAIRRandomizedWitness_eval w r _ (canonicalAIRShiftedQueryPoint g qs z) i
  simp only [canonicalValueSum, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
  rw [canonicalAIRTotal, eq_div_iff hz]
  rw [overallConstraintAt_eq_fromWitnessValues, hcur, hshift] at heq
  convert heq using 1
  simp [canonicalDecompositionPolynomial, Polynomial.eval_finsetSum, pow_mul, mul_comm]

/-- Extract consecutive coefficient blocks by division by `X^k`. The final
block contains the remaining quotient. -/
def canonicalAIRBlocks (k : ℕ) : (n : ℕ) → Polynomial (GaloisField p e) →
    Fin (n + 1) → Polynomial (GaloisField p e)
  | 0, q => fun _ => q
  | n + 1, q => Fin.cons (q %ₘ (Polynomial.X ^ k))
      (canonicalAIRBlocks k n (q /ₘ (Polynomial.X ^ k)))

omit [Fact (e > 0)] in
lemma canonicalDecompositionPolynomial_cons (k : ℕ)
    (q : Polynomial (GaloisField p e)) (tail : Fin n → Polynomial (GaloisField p e)) :
    canonicalDecompositionPolynomial k (Fin.cons q tail) =
      q + Polynomial.X ^ k * canonicalDecompositionPolynomial k tail := by
  simp [canonicalDecompositionPolynomial, Fin.sum_univ_succ, Nat.mul_succ,
    pow_add, Finset.mul_sum, mul_left_comm, mul_comm]

omit [Fact (e > 0)] in
lemma canonicalAIRBlocks_decomposition (k n : ℕ) (q : Polynomial (GaloisField p e)) :
    canonicalDecompositionPolynomial k (canonicalAIRBlocks k n q) = q := by
  induction n generalizing q with
  | zero => simp [canonicalAIRBlocks, canonicalDecompositionPolynomial]
  | succ n ih =>
      rw [canonicalAIRBlocks, canonicalDecompositionPolynomial_cons, ih]
      exact Polynomial.modByMonic_add_div q (Polynomial.X ^ k)

omit [Fact (e > 0)] in
lemma canonicalAIRBlocks_degree_lt (k n : ℕ) (q : Polynomial (GaloisField p e))
    (hq : q.degree < (k * (n + 1) : ℕ)) :
    ∀ i, (canonicalAIRBlocks k n q i).degree < k := by
  induction n generalizing q with
  | zero => simpa [canonicalAIRBlocks] using hq
  | succ n ih =>
      have hdiv : (q /ₘ (Polynomial.X ^ k)).degree < (k * (n + 1) : ℕ) := by
        by_cases hz : q /ₘ (Polynomial.X ^ k) = 0
        · rw [hz, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        have hge : (Polynomial.X ^ k : Polynomial (GaloisField p e)).degree ≤ q.degree :=
          le_of_not_gt (fun hlt => hz ((Polynomial.divByMonic_eq_zero_iff
            (Polynomial.monic_X_pow k)).mpr hlt))
        have heq := Polynomial.degree_add_divByMonic (Polynomial.monic_X_pow k) hge
        rw [← heq, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hz] at hq
        rw [Polynomial.degree_eq_natDegree hz]
        have hnat : k + (q /ₘ (Polynomial.X ^ k)).natDegree < k * (n + 1 + 1) := by
          exact_mod_cast hq
        exact_mod_cast (show (q /ₘ (Polynomial.X ^ k)).natDegree < k * (n + 1) by
          nlinarith)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [canonicalAIRBlocks] using
          Polynomial.degree_modByMonic_lt q (Polynomial.monic_X_pow k)
      · exact ih (q /ₘ (Polynomial.X ^ k)) hdiv j

/-- Construct the polynomial quotient and its consecutive blocks directly
from AIR satisfaction of the unblinded witness. -/
def CanonicalAIRDecomposition.ofSatisfaction
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (hw : airTraceSatisfiesOnH air g w H) (h k n : ℕ) :
    CanonicalAIRDecomposition air g challenges constraintPoly w H h k n where
  components r := canonicalAIRBlocks k n
    (AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied
      (canonicalAIRRandomizedWitness H w r)
      (canonicalAIRRandomizedWitness_satisfies air g hH w hw r)).quotient
  quotient_identity r := by
    rw [canonicalAIRBlocks_decomposition]
    exact (AIRDerivedQuotient.ofSatisfaction air H g challenges constraintPoly h_tied
      (canonicalAIRRandomizedWitness H w r)
      (canonicalAIRRandomizedWitness_satisfies air g hH w hw r)).h_quotient_identity

/-- Adjacent masks applied to polynomial components before they are opened. -/
def canonicalAIRMaskedPolynomials (k : ℕ)
    (components : Fin (n + 1) → Polynomial (GaloisField p e))
    (t : Fin n → Polynomial.degreeLT (GaloisField p e) hp) :=
  canonicalRandomizedComponents (d := n + 1) k
    (fun i => (t (Fin.cast (Nat.succ_sub_one n) i)).val) components

omit [Fact (e > 0)] in
lemma canonicalAIRMaskedPolynomials_eval (k : ℕ)
    (components : Fin (n + 1) → Polynomial (GaloisField p e))
    (t : Fin n → Polynomial.degreeLT (GaloisField p e) hp)
    (Q : Finset (GaloisField p e)) :
    (fun i (z : Q) => (canonicalAIRMaskedPolynomials k components t i).eval z.val) =
      canonicalMaskValues (fun z : Q => z.val ^ k) (fun i z => (components i).eval z.val)
        (canonicalPolynomialMaskValues Q t) := by
  have hsnoc (i : Fin (n + 1)) (z : Q) :
      (Fin.snoc (α := fun _ => Polynomial (GaloisField p e)) (fun j => (t j).val) 0 i).eval z.val =
        Fin.snoc (α := fun _ => Q → GaloisField p e) (canonicalPolynomialMaskValues Q t) 0 i z := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [canonicalPolynomialMaskValues]
  have hcons (i : Fin (n + 1)) (z : Q) :
      (Fin.cons (α := fun _ => Polynomial (GaloisField p e)) 0 (fun j => (t j).val) i).eval z.val =
        Fin.cons (α := fun _ => Q → GaloisField p e) 0 (canonicalPolynomialMaskValues Q t) i z := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [canonicalPolynomialMaskValues]
  funext i z
  simp [canonicalAIRMaskedPolynomials, canonicalRandomizedComponents, canonicalMaskValues,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, hsnoc, hcons]

section Laws

/-- A witness that satisfies every AIR constraint on the trace domain. -/
abbrev CanonicalAIRValidWitness
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) :=
  { w : Fin M → Polynomial (ZMod p) //
    airTraceSatisfiesOnH air g w H }

local instance : MeasurableSpace (GaloisField p e) := ⊤
local instance : DiscreteMeasurableSpace (GaloisField p e) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) := ⊤
local instance : DiscreteMeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) :=
  ⟨fun _ => trivial⟩
local instance : Fintype (Polynomial.degreeLT (GaloisField p e) hp) :=
  Fintype.ofEquiv (Fin hp → GaloisField p e)
    (Polynomial.degreeLTEquiv (GaloisField p e) hp).toEquiv.symm

lemma canonicalAIRWitnessMaskMeasure_isProbabilityMeasure :
    IsProbabilityMeasure (canonicalAIRWitnessMaskMeasure p h M) := by
  let : ∀ _ : Fin M, SigmaFinite (uniformPolynomialCountingMeasure p h) :=
    fun _ => inferInstanceAs (SigmaFinite (Measure.count : Measure (PolynomialsDegreeLt p h)))
  have hmass : (Measure.pi (fun _ : Fin M => uniformPolynomialCountingMeasure p h)) Set.univ =
      (Fintype.card (Fin M → PolynomialsDegreeLt p h) : ENNReal) := by
    simp [Measure.pi_univ, uniformPolynomialCountingMeasure]
  constructor
  rw [canonicalAIRWitnessMaskMeasure, smul_apply, hmass]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Full enlarged opening law from witness masks and adjacent quotient masks. -/
def canonicalAIRHonestOpenings
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) (k n hp : ℕ)
    (components : (Fin M → PolynomialsDegreeLt p h) →
      Fin (n + 1) → Polynomial (GaloisField p e)) :=
  canonicalPolynomialJointLaw (hp := hp) (toyWitnessQuerySet qs) (fun z => z.val ^ k)
    (canonicalAIRWitnessMaskMeasure p h M)
    (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs))
    (fun r i z => (components r i).eval z.val)

/-- The simulator samples blinded zero-witness observations and generates
masked components using only their AIR-determined total. -/
def canonicalAIRSimulatorOpenings
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e)) (k n hp : ℕ) :=
  (jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ : Fin M => 0)
    (canonicalAIRWitnessQueries g qs) h).bind fun v =>
      Measure.map (fun q => (v, q))
        (canonicalPolynomialMaskKernel (hp := hp) (n := n)
          (toyWitnessQuerySet qs) (fun z => z.val ^ k) (canonicalAIRTotal air g qs challenges v))

lemma canonicalAIRSimulatorOpenings_isProbabilityMeasure
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e)) (k : ℕ) :
    IsProbabilityMeasure (canonicalAIRSimulatorOpenings air g qs challenges k n hp) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  have hsource : IsProbabilityMeasure
      (jointRandomizedWitnessEvaluationProbabilityMeasure H (fun _ : Fin M => 0)
        (canonicalAIRWitnessQueries g qs) h) := by
    rw [← canonicalAIR_observation_law]
    infer_instance
  unfold canonicalAIRSimulatorOpenings
  apply isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
  filter_upwards [] with v
  unfold canonicalPolynomialMaskKernel canonicalPolynomialMaskMeasure
  let := canonicalUniformMasks_isProbabilityMeasure (n := n)
    (Polynomial.degreeLT (GaloisField p e) hp)
  infer_instance

/-- The joint opening law follows from the query budgets and the polynomial
quotient identity. -/
theorem canonicalAIR_openings_simulator_correct
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p)) (k : ℕ)
    (data : CanonicalAIRDecomposition air g challenges constraintPoly w H h k n) :
    canonicalAIRHonestOpenings g qs w k n hp data.components =
      canonicalAIRSimulatorOpenings air g qs challenges k n hp := by
  have hQ : (toyWitnessQuerySet qs).card ≤ hp := by
    calc
      (toyWitnessQuerySet qs).card ≤ qs.Q_F.card + qs.Q_D.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ n_F + n_D := Nat.add_le_add qs.h_Q_F_card qs.h_Q_D_card
      _ ≤ hp := hp_budget
  rw [canonicalAIRHonestOpenings,
    canonicalPolynomialJointLaw_factor _ hQ _ _ _ _
      (canonicalAIRTotal air g qs challenges)
      (canonicalAIRDecomposition_total air g qs challenges constraintPoly h_tied w k data),
    canonicalAIR_observation_law,
    jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_degreeReduction
      H w (fun _ => 0) _ h
      (canonicalAIRWitnessQueries_degreeReduction g qs h_budget)
      (canonicalAIRWitnessQueries_disjoint g hg hH qs)]
  rfl

abbrev CanonicalAIREnlargedOpenings (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (M n : ℕ) :=
  JointEvaluationSpace p e (canonicalAIRWitnessQueries g qs) M ×
    (Fin (n + 1) → toyWitnessQuerySet qs → GaloisField p e)

local instance (Q : Finset (GaloisField p e)) : Fintype (JointEvaluationSpace p e Q M) := by
  unfold JointEvaluationSpace
  infer_instance

def canonicalAIRDeepPoint (qs : QuerySet' p e H h n_F n_D)
    (z : qs.Q_F) : toyWitnessQuerySet qs :=
  ⟨z.val, Finset.mem_union_left _ z.property⟩

def canonicalAIRFRIPoint (qs : QuerySet' p e H h n_F n_D)
    (x : qs.Q_D) : toyWitnessQuerySet qs :=
  ⟨algebraMap (ZMod p) (GaloisField p e) x.val,
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩)⟩

/-- Discard auxiliary shifted FRI observations and Galois conjugates. All
components at both kinds of query, and shifted DEEP witness values, remain. -/
def canonicalAIRProjectOpenings
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D) :
    CanonicalAIREnlargedOpenings g qs M n →
      AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D :=
  fun v =>
    { deep_values := fun z =>
        { witness_values := fun i => v.1 i (canonicalAIRQueryPoint g qs (canonicalAIRDeepPoint qs z))
          shifted_witness_values := fun i =>
            v.1 i (canonicalAIRShiftedQueryPoint g qs (canonicalAIRDeepPoint qs z))
          quotient_values := fun i => v.2 i (canonicalAIRDeepPoint qs z) }
      fri_values := fun x =>
        { witness_values := fun i => v.1 i (canonicalAIRQueryPoint g qs (canonicalAIRFRIPoint qs x))
          quotient_values := fun i => v.2 i (canonicalAIRFRIPoint qs x) } }

local instance (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) :
    MeasurableSpace (AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) Q_F Q_D) := ⊤
local instance (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) :
    DiscreteMeasurableSpace (AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) Q_F Q_D) :=
  ⟨fun _ => trivial⟩

/-- Actual polynomial evaluations in the paper's opening transcript. -/
def canonicalAIRPolynomialTranscript
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p))
    (q : Fin (n + 1) → Polynomial (GaloisField p e)) :
    AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D :=
  { deep_values := fun z =>
      { witness_values := witnessEvalAt w z.val
        shifted_witness_values := shiftedWitnessEvalAt g w z.val
        quotient_values := fun i => (q i).eval z.val }
    fri_values := fun x =>
      { witness_values := witnessEvalAt w (algebraMap (ZMod p) (GaloisField p e) x.val)
        quotient_values := fun i => (q i).eval (algebraMap (ZMod p) (GaloisField p e) x.val) } }

lemma canonicalAIRProjectOpenings_eq_polynomialTranscript
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) (r : Fin M → PolynomialsDegreeLt p h)
    (k : ℕ) (components : Fin (n + 1) → Polynomial (GaloisField p e))
    (t : Fin n → Polynomial.degreeLT (GaloisField p e) hp) :
    canonicalAIRProjectOpenings g qs
      (jointRandomizedWitnessEvaluationFun H w (canonicalAIRWitnessQueries g qs) r,
        canonicalMaskValues (fun z : toyWitnessQuerySet qs => z.val ^ k)
          (fun i z => (components i).eval z.val) (canonicalPolynomialMaskValues (toyWitnessQuerySet qs) t)) =
      canonicalAIRPolynomialTranscript g qs (canonicalAIRRandomizedWitness H w r)
        (canonicalAIRMaskedPolynomials k components t) := by
  rw [← canonicalAIRMaskedPolynomials_eval]
  apply AIRLayerTwoQueryTranscript.ext
  · funext z
    apply AIRDeepQueryValues.ext
    · funext i
      exact (canonicalAIRRandomizedWitness_eval w r _
        (canonicalAIRQueryPoint g qs (canonicalAIRDeepPoint qs z)) i).symm
    · funext i
      exact (canonicalAIRRandomizedWitness_eval w r _
        (canonicalAIRShiftedQueryPoint g qs (canonicalAIRDeepPoint qs z)) i).symm
    · rfl
  · funext x
    apply AIRFRIQueryValues.ext
    · funext i
      exact (canonicalAIRRandomizedWitness_eval w r _
        (canonicalAIRQueryPoint g qs (canonicalAIRFRIPoint qs x)) i).symm
    · rfl

/-- Direct prover sampling: witness masks, quotient construction, adjacent
polynomial masks, then every opening specified in Lemma 4. -/
def canonicalAIRHonestTranscript
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) (k n hp : ℕ)
    (components : (Fin M → PolynomialsDegreeLt p h) →
      Fin (n + 1) → Polynomial (GaloisField p e)) :=
  (canonicalAIRWitnessMaskMeasure p h M).bind fun r =>
    Measure.map (fun t => canonicalAIRPolynomialTranscript g qs
      (canonicalAIRRandomizedWitness H w r) (canonicalAIRMaskedPolynomials k (components r) t))
      (canonicalUniformMasks (Polynomial.degreeLT (GaloisField p e) hp) n)

def canonicalAIRSimulatorTranscript
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e)) (k n hp : ℕ) :=
  Measure.map (canonicalAIRProjectOpenings g qs)
    (canonicalAIRSimulatorOpenings air g qs challenges k n hp)

lemma canonicalAIRHonestTranscript_eq_map
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) (k n hp : ℕ)
    (components : (Fin M → PolynomialsDegreeLt p h) →
      Fin (n + 1) → Polynomial (GaloisField p e)) :
    canonicalAIRHonestTranscript g qs w k n hp components =
      Measure.map (canonicalAIRProjectOpenings g qs)
        (canonicalAIRHonestOpenings g qs w k n hp components) := by
  unfold canonicalAIRHonestTranscript canonicalAIRHonestOpenings canonicalPolynomialJointLaw
  conv_rhs =>
    rw [Measure.bind, ← Measure.join_map_map Measurable.of_discrete,
      Measure.map_map (Measure.measurable_map _ Measurable.of_discrete) Measurable.of_discrete]
  apply Measure.bind_congr_right
  filter_upwards [] with r
  dsimp only [Function.comp_def]
  rw [canonicalPolynomialMaskMeasure,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  funext t
  exact (canonicalAIRProjectOpenings_eq_polynomialTranscript g qs w r k (components r) t).symm

theorem canonicalAIR_transcript_simulator_correct
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (hw : airTraceSatisfiesOnH air g w H) (k n : ℕ) :
    canonicalAIRHonestTranscript g qs w k n hp
        (CanonicalAIRDecomposition.ofSatisfaction air g hH challenges constraintPoly h_tied
          w hw h k n).components =
      canonicalAIRSimulatorTranscript air g qs challenges k n hp := by
  rw [canonicalAIRHonestTranscript_eq_map,
    canonicalAIR_openings_simulator_correct air g hg hH qs h_budget hp_budget challenges
      constraintPoly h_tied w k]
  rfl

/-- The honest opening measure for one valid witness and one fixed quotient
challenge. -/
def canonicalAIRHonestOpeningMeasure
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (k n hp : ℕ) (w : CanonicalAIRValidWitness air g) :=
  canonicalAIRHonestTranscript g qs w.1 k n hp
    (CanonicalAIRDecomposition.ofSatisfaction air g hH challenges constraintPoly h_tied
      w.1 w.2 h k n).components

/-- For every valid witness, the joint opening view in Theorem 7 has the same
measure as the simulator view. The simulator has no witness input. -/
theorem theorem7_canonical_opening_hvzk
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (k n : ℕ) :
    PerfectHVZKAt
      (canonicalAIRHonestOpeningMeasure air g hH qs challenges constraintPoly h_tied k n hp)
      (canonicalAIRSimulatorTranscript air g qs challenges k n hp) := by
  intro w
  exact canonicalAIR_transcript_simulator_correct air g hg hH qs h_budget hp_budget
    challenges constraintPoly h_tied w.1 w.2 k n

/-- Theorem 7 remains true after the honest and simulator measures use the same
continuation. The continuation can use only the joint opening view. -/
theorem theorem7_canonical_opening_hvzk_continue
    {NextView : Type*} [MeasurableSpace NextView]
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (challenges : AIRChallenges (GaloisField p e))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (k n : ℕ)
    (continuation :
      AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D →
        Measure NextView) :
    PerfectHVZKAt
      (fun w =>
        (canonicalAIRHonestOpeningMeasure
          air g hH qs challenges constraintPoly h_tied k n hp w).bind continuation)
      ((canonicalAIRSimulatorTranscript air g qs challenges k n hp).bind continuation) :=
  (theorem7_canonical_opening_hvzk air g hg hH qs h_budget hp_budget
    challenges constraintPoly h_tied k n).bind continuation

/-- Probability normalization of direct prover sampling. -/
lemma canonicalAIRHonestTranscript_isProbabilityMeasure
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (w : Fin M → Polynomial (ZMod p)) (k n hp : ℕ)
    (components : (Fin M → PolynomialsDegreeLt p h) →
      Fin (n + 1) → Polynomial (GaloisField p e)) :
    IsProbabilityMeasure (canonicalAIRHonestTranscript g qs w k n hp components) := by
  let := canonicalAIRWitnessMaskMeasure_isProbabilityMeasure (p := p) (h := h) (M := M)
  let := canonicalUniformMasks_isProbabilityMeasure (n := n)
    (Polynomial.degreeLT (GaloisField p e) hp)
  constructor
  rw [canonicalAIRHonestTranscript, Measure.bind_apply MeasurableSet.univ AEMeasurable.of_discrete]
  simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]

/-- The Protocol 3 view contains verifier coins, commitment encodings, and all
openings from the paper. -/
abbrev CanonicalAIRPhase3View (qs : QuerySet' p e H h n_F n_D) (M n : ℕ) :=
  CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D ×
    (AIRProtocol3OracleCommitments M (n + 1) ×
      AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D)

/-- Attach the Protocol 2 measure to a Protocol 3 view. The caller supplies the
batch polynomial as a function of that view. -/
def canonicalAIRContinueView
    (qs : QuerySet' p e H h n_F n_D) (M n : ℕ)
    (mu : Measure (CanonicalAIRPhase3View qs M n))
    (batchPart : CanonicalAIRPhase3View qs M n → Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h) :=
  mu.bind fun view => Measure.map (fun fri => (view, fri))
    (protocol2FRIViewProbabilityMeasure (H := H) qs.Q_D (batchPart view) decomp)

def canonicalAIRHonestPhase3
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (verifierCoins : Measure (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments : AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D →
      AIRProtocol3OracleCommitments M (n + 1))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (hw : airTraceSatisfiesOnH air g w H) (k hp : ℕ) :
    Measure (CanonicalAIRPhase3View qs M n) :=
  verifierCoins.bind fun coins =>
    Measure.map (fun transcript => (coins, commitments transcript, transcript))
      (canonicalAIRHonestTranscript g qs w k n hp
        (CanonicalAIRDecomposition.ofSatisfaction air g hH ⟨coins.quotient_challenge⟩
          constraintPoly h_tied w hw h k n).components)

def canonicalAIRSimulatorPhase3
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (verifierCoins : Measure (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments : AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D →
      AIRProtocol3OracleCommitments M (n + 1)) (k hp : ℕ) :
    Measure (CanonicalAIRPhase3View qs M n) :=
  verifierCoins.bind fun coins =>
    Measure.map (fun transcript => (coins, commitments transcript, transcript))
      (canonicalAIRSimulatorTranscript air g qs ⟨coins.quotient_challenge⟩ k n hp)

/-- The honest and simulator measures for the full Protocol 3 view are equal.
This view includes verifier coins and commitment encodings computed from the
openings. -/
theorem theorem7_canonical_phase3_hvzk
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (verifierCoins : Measure (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments : AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D →
      AIRProtocol3OracleCommitments M (n + 1))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (k : ℕ) :
    PerfectHVZKAt
      (fun w : CanonicalAIRValidWitness air g =>
        canonicalAIRHonestPhase3 air g hH qs verifierCoins commitments
          constraintPoly h_tied w.1 w.2 k hp)
      (canonicalAIRSimulatorPhase3 air g qs verifierCoins commitments k hp) := by
  intro w
  apply Measure.bind_congr_right
  filter_upwards [] with coins
  rw [canonicalAIR_transcript_simulator_correct air g hg hH qs h_budget hp_budget
    ⟨coins.quotient_challenge⟩ constraintPoly h_tied w.1 w.2]

/-- Theorem 7 remains true after both Protocol 3 measures use the same
continuation. This theorem does not show that the continuation implements FRI
or a commitment scheme. -/
theorem theorem7_canonical_phase3_hvzk_continue
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (verifierCoins : Measure (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments : AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D →
      AIRProtocol3OracleCommitments M (n + 1))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (k : ℕ)
    (batchPart : CanonicalAIRPhase3View qs M n → Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h) :
    PerfectHVZKAt
      (fun w : CanonicalAIRValidWitness air g =>
        canonicalAIRContinueView qs M n
          (canonicalAIRHonestPhase3 air g hH qs verifierCoins commitments
            constraintPoly h_tied w.1 w.2 k hp)
          batchPart decomp)
      (canonicalAIRContinueView qs M n
        (canonicalAIRSimulatorPhase3 air g qs verifierCoins commitments k hp)
        batchPart decomp) := by
  simpa only [canonicalAIRContinueView] using
    (theorem7_canonical_phase3_hvzk air g hg hH qs h_budget hp_budget
      verifierCoins commitments constraintPoly h_tied k).bind
        (fun view => Measure.map (fun fri => (view, fri))
          (protocol2FRIViewProbabilityMeasure
            (H := H) qs.Q_D (batchPart view) decomp))

/-- Theorem 7 for the verifier view modeled here. AIR satisfaction and the
masking budgets determine the opening measure. The caller supplies commitment
encodings and the Protocol 2 step as functions of that view. -/
-- span: paper=thm:zk:canonical
theorem theorem7_canonical_hvzk
    (air : AIRConstraintSystem p (GaloisField p e) M C)
    (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (qs : QuerySet' p e H h n_F n_D)
    (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
    (verifierCoins : Measure (CanonicalProtocol3VerifierCoins p e qs.Q_F qs.Q_D n_F n_D))
    (commitments : AIRLayerTwoQueryTranscript (GaloisField p e) M (n + 1) qs.Q_F qs.Q_D →
      AIRProtocol3OracleCommitments M (n + 1))
    (constraintPoly : Fin C → AIRConstraintPoly (GaloisField p e) M)
    (h_tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
    (w : Fin M → Polynomial (ZMod p))
    (hw : airTraceSatisfiesOnH air g w H) (k : ℕ)
    (batchPart : CanonicalAIRPhase3View qs M n → Polynomial (GaloisField p e))
    (decomp : Protocol2FRIDecomposition p e h) :
    canonicalAIRContinueView qs M n
        (canonicalAIRHonestPhase3 air g hH qs verifierCoins commitments constraintPoly h_tied w hw k hp)
        batchPart decomp =
      canonicalAIRContinueView qs M n
        (canonicalAIRSimulatorPhase3 air g qs verifierCoins commitments k hp) batchPart decomp := by
  exact theorem7_canonical_phase3_hvzk_continue air g hg hH qs h_budget hp_budget
    verifierCoins commitments constraintPoly h_tied k batchPart decomp ⟨w, hw⟩

end Laws

end ZkStarks
