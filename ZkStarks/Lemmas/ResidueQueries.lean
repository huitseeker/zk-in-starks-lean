module
public import ZkStarks.Lemmas.ResidueOpenings
public import ZkStarks.Framework.AIRBatchClaims
public import ZkStarks.Framework.IdealOraclePMF
public section
@[expose] section

noncomputable section
open Polynomial
open scoped Classical

namespace ZkStarks.Residue

variable {p e d nF nD : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {g : ZMod p}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

/-- Only the subgroup and coset properties used in the proof. -/
structure Domain (H D : Finset (ZMod p)) (g : ZMod p) (d : ℕ) : Prop where
  positive : 0 < d
  nonzero : g ≠ 0
  trace : H.image (g * ·) = H
  domain : D.image (g * ·) = D
  powers : ∀ a ∈ H, a ^ d ∈ H
  disjoint : Disjoint H D

/-- The support sizes can be smaller than the numbers of draws. -/
structure Queries (H D : Finset (ZMod p)) (d : ℕ) (Q : Finset F)
    (T : Finset (ZMod p)) (nF nD : ℕ) : Prop where
  deep : ∀ z ∈ Q, z ∉ D.image ι ∧ z ^ d ∉ D.image ι ∧
    ∀ a ∈ H, z ^ d ≠ ι (a ^ d)
  fri : T ⊆ D
  h_nF : Q.card ≤ nF
  h_nD : T.card ≤ nD

/-- The finite DEEP sampling domain of Protocol 3. -/
def admissible (H D : Finset (ZMod p)) (d : ℕ) : Finset F :=
  Finset.univ.filter fun z => z ∉ D.image ι ∧ z ^ d ∉ D.image ι ∧
    ∀ a ∈ H, z ^ d ≠ ι (a ^ d)

omit [Fact (e > 0)] in
lemma zero_admissible (hd : 0 < d) (hH : 0 ∉ H) (hD : 0 ∉ D) :
    (0 : F) ∈ admissible H D d := by
  have hz : (0 : F) ∉ D.image ι := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact hD (((ι).injective (he.trans (map_zero ι).symm)) ▸ hx)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, ?_⟩
  rw [zero_pow hd.ne']
  refine ⟨hz, fun a ha he => hH ?_⟩
  have hzero := (ι).injective ((map_zero ι).trans he)
  exact (eq_zero_of_pow_eq_zero hzero.symm) ▸ ha

omit [Fact (e > 0)] in
/-- A draw with replacement feeds its support to the opening law and
its ordered indices to the batch. No injectivity of the power map is needed. -/
lemma queries_of_draws (z : Fin nF → ↥(admissible (e := e) H D d)) (x : Fin nD → D) :
    Queries H D d (IdealOraclePMF.support (fun j => (z j).val))
      (IdealOraclePMF.support (fun j => (x j).val)) nF nD where
  deep := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (z j).property).2
  fri := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (x j).property
  h_nF := IdealOraclePMF.support_card _
  h_nD := IdealOraclePMF.support_card _

variable {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)}
variable (dom : Domain H D g d) (qs : Queries H D d Q T nF nD)

omit [Fact (e > 0)] in
private lemma unshift {S : Finset (ZMod p)} (hs : S.image (g * ·) = S)
    {x : ZMod p} (hx : x ∈ S) : ∃ a ∈ S, g * a = x :=
  Finset.mem_image.mp (hs.symm ▸ hx : x ∈ S.image (g * ·))

include dom qs in
omit [Fact (e > 0)] in
lemma separation {M : ℕ} (points : Fin nF → Q) (x : T) (j : AIRBatch.Claim M d nF) :
    ι x.val ≠ AIRBatch.point (ι g) d (fun i => (points i).val) j := by
  have hx := qs.fri x.property
  rcases j with ⟨_, i, b⟩ | ⟨_, i⟩
  · cases b
    · exact fun h => (qs.deep _ (points i).property).1 (Finset.mem_image.mpr ⟨_, hx, h⟩)
    · obtain ⟨a, ha, he⟩ := unshift dom.domain hx
      change ι x.val ≠ ι g * (points i).val
      rw [← he, map_mul]
      have hg : ι g ≠ 0 := by simpa using (ι).injective.ne dom.nonzero
      exact fun h => (qs.deep _ (points i).property).1
        (Finset.mem_image.mpr ⟨a, ha, mul_left_cancel₀ hg h⟩)
  · exact fun h => (qs.deep _ (points i).property).2.1 (Finset.mem_image.mpr ⟨_, hx, h⟩)

include dom qs in
private lemma deep_safe (a : ZMod p) (ha : a ∈ H) (z : F) (hz : z ∈ airQ1 g Q) :
    z ^ d ≠ ι (a ^ d) := by
  obtain ⟨b, hb, hba⟩ := unshift dom.trace ha
  simp only [airQ1, galoisOrbit, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_union, deepQueryTranslate] at hz
  rcases hz with ⟨w, hw, i, hi, rfl⟩
  clear hi
  rw [pow_right_comm]
  intro h
  have he : w ^ d = ι (a ^ d) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      apply ih
      apply pow_injective_galoisField (p := p) (e := e)
      change ((w ^ d) ^ p ^ i) ^ p = (ι (a ^ d)) ^ p
      rw [← pow_mul, ← pow_succ, h, ← map_pow, ZMod.pow_card]
  rcases hw with hw | hw
  · exact (qs.deep w hw).2.2 a ha he
  · rcases hw with ⟨y, hy, rfl⟩
    rw [← hba, mul_pow, mul_pow, map_mul, map_pow] at he
    have hg : ι g ≠ 0 := by simpa using (ι).injective.ne dom.nonzero
    exact (qs.deep y hy).2.2 b hb (mul_left_cancel₀ (pow_ne_zero d hg) he)

include dom qs in
lemma coprime : IsCoprime (vanishingPoly H)
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d dom.positive Q T) := by
  unfold vanishingPoly
  apply IsCoprime.prod_left
  intro a ha
  apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
  intro hdvd
  have hzero := congrArg ι (show (baseFieldEnvelopePolynomial (e := e) g d dom.positive Q T).eval a = 0
    from dvd_iff_isRoot.mp hdvd)
  rw [← eval₂_at_apply, eval₂_eq_eval_map, baseFieldEnvelopePolynomial_map, map_zero] at hzero
  have hd (x : ZMod p) (hx : x ∈ airQ2 g d T) : x ∈ D := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact qs.fri hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hall (i : ℕ) : g ^ i * y ∈ D := by
      induction i with
      | zero => simpa using qs.fri hy
      | succ i ih =>
        rw [pow_succ', mul_assoc]
        exact dom.domain ▸ Finset.mem_image_of_mem (g * ·) ih
    exact hall d
  have hne (b x : ZMod p) (hb : b ∈ H) (hx : x ∈ D) : ι b ≠ ι x :=
    fun he => Finset.disjoint_left.mp dom.disjoint hb ((ι).injective he ▸ hx)
  simp only [protocolEnvelopePolynomial, airEnvelopePolynomial, eval_mul, eval_prod,
    eval_sub, eval_pow, eval_X, eval_C, embedBasePoint] at hzero
  apply (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
    (Finset.prod_ne_zero_iff.mpr ?_)) (Finset.prod_ne_zero_iff.mpr ?_)) hzero
  · intro z hz
    rw [← map_pow]
    exact sub_ne_zero.mpr (deep_safe dom qs a ha z hz).symm
  · intro x hx
    rw [← map_pow]
    exact sub_ne_zero.mpr (hne _ x (dom.powers a ha) (hd x hx))
  · exact fun x hx => sub_ne_zero.mpr (hne a x ha (qs.fri hx))

end ZkStarks.Residue
