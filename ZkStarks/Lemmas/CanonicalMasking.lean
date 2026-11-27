module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ZkStarks.Prob.Uniform
public section
@[expose] section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace ZkStarks

/-! Canonical masks preserve the weighted quotient sum. For fixed unmasked
components, the last `n` masked values determine the masks, including at zero
query points. Interpolation lifts changes of component values to translations
of bounded-degree randomizer polynomials. The joint-law lemma then combines
this with witness-evaluation independence. -/

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Adjacent canonical masks at one point, with `a = z ^ blockSize`.
The same formula over a function ring treats all query points together. -/
def canonicalMaskValues (a : R) (q : Fin (n + 1) → R) (t : Fin n → R) :
    Fin (n + 1) → R :=
  fun i => q i + a * Fin.snoc (α := fun _ => R) t 0 i -
    Fin.cons (α := fun _ => R) 0 t i

/-- The last `n` masked components are free coordinates for the quotient fiber. -/
def canonicalMaskTail (a : R) (q : Fin (n + 1) → R) (t : Fin n → R) :
    Fin n → R :=
  fun i => canonicalMaskValues a q t i.succ

theorem canonicalMaskValues_add (a : R) (q : Fin (n + 1) → R) (t u : Fin n → R) :
    canonicalMaskValues a (canonicalMaskValues a q t) u = canonicalMaskValues a q (t + u) := by
  have hs : Fin.snoc (α := fun _ => R) (t + u) 0 =
      Fin.snoc (α := fun _ => R) t 0 + Fin.snoc (α := fun _ => R) u 0 := by
    funext i
    cases i using Fin.lastCases <;> simp
  have hc : Fin.cons (α := fun _ => R) 0 (t + u) =
      Fin.cons (α := fun _ => R) 0 t + Fin.cons (α := fun _ => R) 0 u := by
    funext i
    cases i using Fin.cases <;> simp
  funext i
  simp only [canonicalMaskValues, hs, hc, Pi.add_apply]
  ring

theorem canonicalMaskTail_injective (a : R) (q : Fin (n + 1) → R) :
    Function.Injective (canonicalMaskTail a q) := by
  intro t u h
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    funext i
    induction i using Fin.reverseInduction with
    | last =>
      have hi := congrFun h (Fin.last n)
      simpa [canonicalMaskTail, canonicalMaskValues] using hi
    | cast i ih =>
      have hi := congrFun h i.castSucc
      simp only [canonicalMaskTail, canonicalMaskValues,
        Fin.succ_castSucc, Fin.snoc_castSucc] at hi
      rw [ih] at hi
      simpa using hi

def canonicalValueSum (a : R) (q : Fin (n + 1) → R) : R :=
  ∑ i, a ^ i.val * q i

theorem canonicalValueSum_mask (a : R) (q : Fin (n + 1) → R) (t : Fin n → R) :
    canonicalValueSum a (canonicalMaskValues a q t) = canonicalValueSum a q := by
  have hcancel :
      (∑ i : Fin (n + 1), a ^ i.val * (a * Fin.snoc (α := fun _ => R) t 0 i)) =
        ∑ i : Fin (n + 1), a ^ i.val * Fin.cons (α := fun _ => R) 0 t i := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp [pow_succ, mul_assoc]
  simp only [canonicalValueSum, canonicalMaskValues, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcancel]
  ring

/-- Recover the first component from the quotient value and the remaining
components. Its coefficient in the decomposition is one. -/
def canonicalDecode (a total : R) (tail : Fin n → R) : Fin (n + 1) → R :=
  Fin.cons (total - ∑ i, a ^ (i.val + 1) * tail i) tail

theorem canonicalMaskValues_eq_decode
    (a : R) (q : Fin (n + 1) → R) (t : Fin n → R) :
    canonicalMaskValues a q t =
      canonicalDecode a (canonicalValueSum a q) (canonicalMaskTail a q t) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change canonicalMaskValues a q t 0 =
      canonicalValueSum a q - ∑ j, a ^ (j.val + 1) * canonicalMaskTail a q t j
    apply (eq_sub_iff_add_eq).2
    simpa [canonicalValueSum, Fin.sum_univ_succ, canonicalMaskTail]
      using canonicalValueSum_mask a q t
  · rfl

theorem canonicalDecode_sum_tail (a : R) (q : Fin (n + 1) → R) :
    canonicalDecode a (canonicalValueSum a q) (fun i => q i.succ) = q := by
  funext i
  refine Fin.cases ?_ (fun j => rfl) i
  simp [canonicalDecode, canonicalValueSum, Fin.sum_univ_succ]

theorem canonicalValueSum_decode (a total : R) (tail : Fin n → R) :
    canonicalValueSum a (canonicalDecode a total tail) = total := by
  simp [canonicalValueSum, canonicalDecode, Fin.sum_univ_succ]

theorem canonicalMaskValues_exists_of_sum_eq [Fintype R]
    (a : R) (q q' : Fin (n + 1) → R)
    (h : canonicalValueSum a q' = canonicalValueSum a q) :
    ∃ delta : Fin n → R, canonicalMaskValues a q' delta = q := by
  obtain ⟨delta, ht⟩ := Finite.injective_iff_surjective.mp
    (canonicalMaskTail_injective a q') (fun i => q i.succ)
  refine ⟨delta, ?_⟩
  rw [canonicalMaskValues_eq_decode, ht, h, canonicalDecode_sum_tail]

def canonicalUniformMasks (A : Type*) [Fintype A] [MeasurableSpace A] (n : ℕ) :
    Measure (Fin n → A) :=
  (Fintype.card (Fin n → A) : ENNReal)⁻¹ • Measure.count

theorem canonicalUniformMasks_isProbabilityMeasure
    (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] :
    IsProbabilityMeasure (canonicalUniformMasks A n) := by
  constructor
  rw [canonicalUniformMasks, smul_apply]
  have hpos : 0 < Fintype.card (Fin n → A) := Fintype.card_pos_iff.mpr inferInstance
  simpa using ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.ne_of_gt hpos)
    (ENNReal.natCast_ne_top (Fintype.card (Fin n → A)))

section PolynomialMasks

variable {F : Type*} [Field F] {hp : ℕ}

theorem canonical_bounded_interpolation (Q : Finset F) (hQ : Q.card ≤ hp)
    (values : Q → F) :
    ∃ t : Polynomial.degreeLT F hp, ∀ z : Q, t.val.eval z.val = values z := by
  classical
  let nodes : Q → F := Subtype.val
  have hinj : Set.InjOn nodes (Finset.univ : Finset Q) :=
    fun _ _ _ _ h => Subtype.ext h
  let t := Lagrange.interpolate (Finset.univ : Finset Q) nodes values
  have hdeg : t.degree < hp := by
    have ht := Lagrange.degree_interpolate_lt (r := values) hinj
    have hc : (Finset.univ : Finset Q).card ≤ hp := by simpa using hQ
    exact lt_of_lt_of_le ht (by exact_mod_cast hc)
  refine ⟨⟨t, Polynomial.mem_degreeLT.mpr hdeg⟩, ?_⟩
  intro z
  exact Lagrange.eval_interpolate_at_node values hinj (Finset.mem_univ z)

theorem canonicalMaskPolynomials_degree (k : ℕ)
    (q : Fin (n + 1) → Polynomial F) (hq : ∀ i, (q i).degree < k)
    (t : Fin n → Polynomial F) (ht : ∀ i, (t i).degree < hp) (i : Fin (n + 1)) :
    (canonicalMaskValues (Polynomial.X ^ k) q t i).degree < (k + hp : ℕ) := by
  have hsnoc : ∀ j, (Fin.snoc (α := fun _ => Polynomial F) t 0 j).degree < hp := by
    intro j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simp only [Fin.snoc_last, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · simpa only [Fin.snoc_castSucc] using ht a
  have hcons : ∀ j, (Fin.cons (α := fun _ => Polynomial F) 0 t j).degree < hp := by
    intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [Fin.cons_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · simpa only [Fin.cons_succ] using ht a
  have hk : (k : WithBot ℕ) ≤ (k + hp : ℕ) := by exact_mod_cast Nat.le_add_right k hp
  have hhp : (hp : WithBot ℕ) ≤ (k + hp : ℕ) := by exact_mod_cast Nat.le_add_left hp k
  unfold canonicalMaskValues
  apply (Polynomial.degree_sub_le _ _).trans_lt
  apply max_lt
  · apply (Polynomial.degree_add_le _ _).trans_lt
    apply max_lt
    · exact (hq i).trans_le hk
    · rw [Polynomial.degree_mul, Polynomial.degree_X_pow]
      simpa only [Nat.cast_add] using
        WithBot.add_lt_add_left (x := (↑k : WithBot ℕ)) WithBot.coe_ne_bot (hsnoc i)
  · exact (hcons i).trans_le hhp

variable [Fintype F] [MeasurableSpace F]

local instance boundedPolynomialFintype : Fintype (Polynomial.degreeLT F hp) :=
  Fintype.ofEquiv (Fin hp → F) (Polynomial.degreeLTEquiv F hp).toEquiv.symm

variable [MeasurableSpace (Polynomial.degreeLT F hp)]
variable [DiscreteMeasurableSpace (Polynomial.degreeLT F hp)]

def canonicalPolynomialMaskValues
    (Q : Finset F) (t : Fin n → Polynomial.degreeLT F hp) : Fin n → Q → F :=
  fun i z => (t i).val.eval z.val

/-- A change of quotient components with the same total can be absorbed by
translating the actual bounded-degree mask polynomials. -/
theorem canonicalPolynomialMaskLaw_eq_of_sum_eq
    (Q : Finset F) (hQ : Q.card ≤ hp)
    (a : Q → F) (q q' : Fin (n + 1) → Q → F)
    (h : canonicalValueSum a q' = canonicalValueSum a q) :
    Measure.map (fun t : Fin n → Polynomial.degreeLT F hp =>
        canonicalMaskValues a q (canonicalPolynomialMaskValues Q t))
        (canonicalUniformMasks (Polynomial.degreeLT F hp) n) =
      Measure.map (fun t : Fin n → Polynomial.degreeLT F hp =>
        canonicalMaskValues a q' (canonicalPolynomialMaskValues Q t))
        (canonicalUniformMasks (Polynomial.degreeLT F hp) n) := by
  classical
  obtain ⟨delta, hdelta⟩ := canonicalMaskValues_exists_of_sum_eq a q q' h
  choose correction hcorrection using
    fun i => canonical_bounded_interpolation Q hQ (delta i)
  let translate := Equiv.addRight correction
  have heval (t : Fin n → Polynomial.degreeLT F hp) :
      canonicalPolynomialMaskValues Q (translate t) =
        canonicalPolynomialMaskValues Q t + delta := by
    funext i z
    simp [canonicalPolynomialMaskValues, translate, Polynomial.eval_add, hcorrection]
  have hshift (t : Fin n → Polynomial.degreeLT F hp) :
      canonicalMaskValues a q (canonicalPolynomialMaskValues Q t) =
        canonicalMaskValues a q' (canonicalPolynomialMaskValues Q (translate t)) := by
    rw [heval, ← hdelta, canonicalMaskValues_add,
      add_comm delta (canonicalPolynomialMaskValues Q t)]
  have he : Measure.map translate (canonicalUniformMasks (Polynomial.degreeLT F hp) n) =
      canonicalUniformMasks (Polynomial.degreeLT F hp) n := by
    rw [canonicalUniformMasks, Measure.map_smul _ (Measurable.of_discrete.aemeasurable),
      Prob.map_count_eq_of_equiv]
  have hf : (fun t : Fin n → Polynomial.degreeLT F hp =>
        canonicalMaskValues a q (canonicalPolynomialMaskValues Q t)) =
      (fun t => canonicalMaskValues a q' (canonicalPolynomialMaskValues Q t)) ∘ translate :=
    funext hshift
  rw [hf, ← Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete), he]

def canonicalPolynomialMaskMeasure
    (Q : Finset F) (a : Q → F) (q : Fin (n + 1) → Q → F) :
    Measure (Fin (n + 1) → Q → F) :=
  Measure.map (fun t : Fin n → Polynomial.degreeLT F hp =>
    canonicalMaskValues a q (canonicalPolynomialMaskValues Q t))
    (canonicalUniformMasks (Polynomial.degreeLT F hp) n)

/-- Reference law determined by the overall quotient values. -/
def canonicalPolynomialMaskKernel
    (Q : Finset F) (a total : Q → F) : Measure (Fin (n + 1) → Q → F) :=
  canonicalPolynomialMaskMeasure (hp := hp) Q a (canonicalDecode a total 0)

theorem canonicalPolynomialMaskMeasure_eq_kernel
    (Q : Finset F) (hQ : Q.card ≤ hp)
    (a : Q → F) (q : Fin (n + 1) → Q → F) :
    canonicalPolynomialMaskMeasure (hp := hp) Q a q =
      canonicalPolynomialMaskKernel (hp := hp) Q a (canonicalValueSum a q) := by
  exact canonicalPolynomialMaskLaw_eq_of_sum_eq Q hQ a q
    (canonicalDecode a (canonicalValueSum a q) 0)
    (canonicalValueSum_decode _ _ _)

variable {S V : Type*}
variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Sample the full randomized witness state, then independent bounded-degree
masks. The unmasked quotient components may depend on that full state. -/
def canonicalPolynomialJointLaw
    (Q : Finset F) (a : Q → F) (mu : Measure S)
    (observe : S → V) (components : S → Fin (n + 1) → Q → F) :
    Measure (V × (Fin (n + 1) → Q → F)) :=
  mu.bind fun s =>
    Measure.map (fun q => (observe s, q))
      (canonicalPolynomialMaskMeasure (hp := hp) Q a (components s))

/-- The joint opening law depends only on the observed witness law when the
quotient identity determines its total from those observations. -/
theorem canonicalPolynomialJointLaw_factor
    (Q : Finset F) (hQ : Q.card ≤ hp) (a : Q → F)
    (mu : Measure S) (observe : S → V)
    (components : S → Fin (n + 1) → Q → F)
    (total : V → Q → F)
    (h_total : ∀ s, canonicalValueSum a (components s) = total (observe s)) :
    canonicalPolynomialJointLaw (hp := hp) Q a mu observe components =
      (Measure.map observe mu).bind (fun v =>
        Measure.map (fun q => (v, q))
          (canonicalPolynomialMaskKernel (hp := hp) (n := n) Q a (total v))) := by
  unfold canonicalPolynomialJointLaw
  calc
    _ = mu.bind (fun s => Measure.map (fun q => (observe s, q))
        (canonicalPolynomialMaskKernel (hp := hp) (n := n) Q a (total (observe s)))) := by
      apply Measure.bind_congr_right
      filter_upwards [] with s
      rw [canonicalPolynomialMaskMeasure_eq_kernel Q hQ, h_total]
    _ = _ := by
      unfold Measure.bind
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl

end PolynomialMasks

end ZkStarks
