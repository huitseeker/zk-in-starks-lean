module
public import ZkStarks.Lemmas.AIRSemantics
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.Finite.Basic
public section
@[expose] section

noncomputable section
open scoped BigOperators
open Polynomial

namespace ZkStarks

/-! # Galois descent for the AIR envelope polynomial

The paper's envelope polynomial

  `p(X) = ∏_{w ∈ Q₁} (X^d − w^d) · ∏_{x ∈ Q₂} (X^d − x) · ∏_{x ∈ Q₃} (X − x)`

is `Gal(F/F_p)`-invariant, hence a polynomial over `F_p` ("The polynomial
belongs to `F_p[X]`, since it is a polynomial from `F[X] which is invariant
under `Gal(F/F_p)`"). This module formalizes that descent: it exhibits one
base-field polynomial — the descended envelope — that vanishes on the full
enlarged query set, with the paper's exact degree bound
`2·d·(e·n_F + n_D) + n_D`.

The descent proceeds in three steps:

1. Elements of `GaloisField p e` fixed by Frobenius `x ↦ x^p` lie in the
   prime-field range (`mem_range_algebraMap_zmod_of_pow_eq_self`), by a
   cardinality argument on the roots of `X^p − X`.
2. The envelope polynomial is Frobenius-invariant as a whole: the `Q₁` factor
   is permuted by Frobenius (`airQ1_image_pow_eq`), and the `Q₂`, `Q₃` factors
   are pointwise fixed.
3. Coefficientwise Frobenius-invariance then places the envelope in
   `Polynomial.lifts (algebraMap (ZMod p) (GaloisField p e))`, and
   `baseFieldEnvelopePolynomial` is the monic lift with the same degree.
-/

variable {p : ℕ} [Fact p.Prime] {e : ℕ} [he : Fact (e > 0)]

noncomputable local instance galoisFieldDecidableEq :
    DecidableEq (GaloisField p e) :=
  Classical.decEq _


section PrimeFieldDescent

omit he in
/-- The natural degree of `X^p − X` over a field of characteristic `p` is at
most `p`. -/
lemma natDegree_X_pow_sub_X_le :
    (Polynomial.X ^ p - Polynomial.X : (GaloisField p e)[X]).natDegree ≤ p := by
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  calc (Polynomial.X ^ p - Polynomial.X : (GaloisField p e)[X]).natDegree
      ≤ max (Polynomial.X ^ p : (GaloisField p e)[X]).natDegree
        Polynomial.X.natDegree := Polynomial.natDegree_sub_le _ _
    _ = max p 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    _ = p := max_eq_left hp1

omit he in
/-- The roots of `X^p − X` in `GaloisField p e` are exactly the prime-field
range. In particular, every Frobenius-fixed element lies in the range of
`algebraMap (ZMod p)`. -/
lemma mem_range_algebraMap_zmod_of_pow_eq_self
    (c : GaloisField p e)
    (hc : c ^ p = c) :
    c ∈ Set.range (algebraMap (ZMod p) (GaloisField p e)) := by
  classical
  let q : (GaloisField p e)[X] := Polynomial.X ^ p - Polynomial.X
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hp1 : (1 : ℕ) ≠ p := ((Fact.out (p := p.Prime)).one_lt.ne').symm
    have hcoeff : q.coeff p = 1 := by
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_X, ite_eq_right hp1, sub_zero]
    have : q.coeff p = 0 := by rw [hq0]; simp
    rw [hcoeff] at this
    exact one_ne_zero this
  -- Every prime-field element is a root of `X^p − X`.
  have hbase_root : ∀ a : ZMod p,
      q.eval (algebraMap (ZMod p) (GaloisField p e) a) = 0 := by
    intro a
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow, ZMod.pow_card, sub_self]
  -- The range, as a finset of size `p`, is contained in the roots.
  let S : Finset (GaloisField p e) :=
    Finset.univ.image (algebraMap (ZMod p) (GaloisField p e))
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _),
      Finset.card_univ, ZMod.card p]
  have hS_subset : S ⊆ q.roots.toFinset := by
    intro c hc'
    rcases Finset.mem_image.mp hc' with ⟨a, _ha, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    exact hbase_root a
  -- Root counting: at most `p` roots.
  have hroots_card : q.roots.toFinset.card ≤ p := by
    calc q.roots.toFinset.card
        ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' _
      _ ≤ p := natDegree_X_pow_sub_X_le (p := p) (e := e)
  -- The Frobenius-fixed point `c` is a root, hence in the range.
  have hc_root : c ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hc, sub_self]
  have hSeq : S = q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_subset (by rw [hS_card]; exact hroots_card)
  have : c ∈ S := hSeq ▸ hc_root
  rcases Finset.mem_image.mp this with ⟨a, _ha, hca⟩
  exact ⟨a, hca⟩

end PrimeFieldDescent

section QOneFrobeniusStability

omit he in
/-- Frobenius `x ↦ x ^ p` is injective on a Galois field. -/
lemma pow_injective_galoisField :
    Function.Injective (· ^ p : GaloisField p e → GaloisField p e) :=
  fun _ _ h =>
    RingHom.injective (_root_.frobenius (GaloisField p e) p) h

/-- The Galois orbit of a set is Frobenius-stable. -/
lemma galoisOrbit_image_pow_eq
    (Q : Finset (GaloisField p e)) :
    (galoisOrbit (p := p) Q).image (· ^ p) = galoisOrbit (p := p) Q := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · -- Frobenius maps the orbit into itself.
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [galoisOrbit, Finset.mem_biUnion] at hx
    rcases hx with ⟨z, hz, hzi⟩
    rcases Finset.mem_image.mp hzi with ⟨i, hi, rfl⟩
    rw [galoisOrbit, Finset.mem_biUnion]
    refine ⟨z, hz, ?_⟩
    have hi' : i < e := Finset.mem_range.mp hi
    by_cases hie : i + 1 < e
    · refine Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hie, ?_⟩
      rw [← pow_mul, ← pow_succ]
    · have hie1 : i + 1 = e := by omega
      -- `z^(p^e) = z`, so the Frobenius image is `z` itself, still in the orbit.
      have hz : (z ^ p ^ i) ^ p = z := by
        rw [← pow_mul, ← pow_succ, hie1,
          frobenius_periodic (p := p) (e := e) z]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr he.out, by
        rw [pow_zero, pow_one]
        exact hz.symm⟩
  · -- Frobenius is injective, so the image has the same cardinality.
    rw [Finset.card_image_of_injective _
      (pow_injective_galoisField (p := p) (e := e))]

/-- The paper's `Q₁` set is Frobenius-stable. -/
lemma airQ1_image_pow_eq
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    (airQ1 (p := p) (e := e) g Q_F).image (· ^ p) = airQ1 (p := p) (e := e) g Q_F := by
  unfold airQ1
  exact galoisOrbit_image_pow_eq (p := p) (e := e) _

end QOneFrobeniusStability

section EnvelopeDescent

/-- Frobenius as a ring endomorphism of the protocol field. -/
abbrev frobeniusRingHom : GaloisField p e →+* GaloisField p e :=
  _root_.frobenius (GaloisField p e) p

omit he in
@[simp]
lemma frobeniusRingHom_apply (x : GaloisField p e) :
    frobeniusRingHom (p := p) (e := e) x = x ^ p :=
  rfl

omit he in
/-- Frobenius fixes the prime-field-embedded points, so the `Q₂` and `Q₃`
envelope factors are pointwise Frobenius-invariant. -/
lemma frobenius_embedBasePoint
    (x : ZMod p) :
    (embedBasePoint (K := GaloisField p e) x) ^ p = embedBasePoint (K := GaloisField p e) x := by
  rw [embedBasePoint, ← map_pow, ZMod.pow_card]

/-- The `Q₁` envelope factor is permuted by Frobenius. -/
lemma airQ1_envelopeFactor_map_frobenius
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e)) :
    ∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air -
          Polynomial.C (frobeniusRingHom (p := p) (e := e) (w ^ d_air))) =
      ∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air)) := by
  have hstep : ∀ w : GaloisField p e,
      (Polynomial.X ^ d_air -
          Polynomial.C (frobeniusRingHom (p := p) (e := e) (w ^ d_air))) =
        (Polynomial.X ^ d_air - Polynomial.C ((w ^ p) ^ d_air)) := by
    intro w
    rw [frobeniusRingHom_apply, pow_right_comm]
  rw [Finset.prod_congr rfl fun w _hw => hstep w]
  rw [← Finset.prod_image
      (f := fun w => Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))
      ((pow_injective_galoisField (p := p) (e := e)).injOn),
    airQ1_image_pow_eq (p := p) (e := e) g Q_F]

omit he in
/-- The `Q₂` envelope factor is pointwise Frobenius-fixed. -/
lemma airQ2_envelopeFactor_map_frobenius
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p)) :
    ∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air -
          Polynomial.C (frobeniusRingHom (p := p) (e := e)
            (embedBasePoint (K := GaloisField p e) x))) =
      ∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := GaloisField p e) x)) := by
  apply Finset.prod_congr rfl
  intro x _hx
  rw [frobeniusRingHom_apply, frobenius_embedBasePoint (p := p) (e := e) x]

omit he in
/-- The `Q₃` envelope factor is pointwise Frobenius-fixed. -/
lemma airQ3_envelopeFactor_map_frobenius
    (Q_D : Finset (ZMod p)) :
    ∏ x ∈ airQ3 Q_D,
        (Polynomial.X -
          Polynomial.C (frobeniusRingHom (p := p) (e := e)
            (embedBasePoint (K := GaloisField p e) x))) =
      ∏ x ∈ airQ3 Q_D,
        (Polynomial.X - Polynomial.C (embedBasePoint (K := GaloisField p e) x)) := by
  apply Finset.prod_congr rfl
  intro x _hx
  rw [frobeniusRingHom_apply, frobenius_embedBasePoint (p := p) (e := e) x]

/-- The protocol envelope polynomial is invariant under the Frobenius ring
endomorphism: the `Q₁` product is permuted and the `Q₂`, `Q₃` products are
pointwise fixed. -/
lemma protocolEnvelopePolynomial_map_frobenius
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
        (frobeniusRingHom (p := p) (e := e)) =
      protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D := by
  classical
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  rw [airQ1_envelopeFactor_map_frobenius (p := p) (e := e) g d_air Q_F,
    airQ2_envelopeFactor_map_frobenius (p := p) (e := e) g d_air Q_D,
    airQ3_envelopeFactor_map_frobenius (p := p) (e := e) Q_D]

end EnvelopeDescent

section BaseFieldEnvelope

/-- The envelope polynomial has prime-field coefficients: every coefficient is
Frobenius-fixed by the polynomial-level invariance, hence in the prime-field
range. -/
lemma protocolEnvelopePolynomial_lifts
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D ∈
      Polynomial.lifts (algebraMap (ZMod p) (GaloisField p e)) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  apply mem_range_algebraMap_zmod_of_pow_eq_self (p := p) (e := e)
  have hmap := protocolEnvelopePolynomial_map_frobenius (p := p) (e := e)
    g d_air Q_F Q_D
  have hcoeff :
      ((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
          (frobeniusRingHom (p := p) (e := e))).coeff n =
        (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).coeff n :=
    congrArg (fun f => f.coeff n) hmap
  rw [Polynomial.coeff_map, frobeniusRingHom_apply] at hcoeff
  exact hcoeff

noncomputable def baseFieldEnvelopePolynomialAux
    (g : ZMod p)
    (d_air : ℕ)
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    { q : Polynomial (ZMod p) //
      q.map (algebraMap (ZMod p) (GaloisField p e)) =
        protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D ∧
      q.natDegree =
        (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree ∧
      q.Monic } :=
  ⟨Classical.choose
      (Polynomial.lifts_and_natDegree_eq_and_monic
        (protocolEnvelopePolynomial_lifts (p := p) (e := e) g d_air Q_F Q_D)
        (protocolEnvelopePolynomial_monic (p := p) (e := e) g h_d_pos Q_F Q_D)),
    Classical.choose_spec
      (Polynomial.lifts_and_natDegree_eq_and_monic
        (protocolEnvelopePolynomial_lifts (p := p) (e := e) g d_air Q_F Q_D)
        (protocolEnvelopePolynomial_monic (p := p) (e := e) g h_d_pos Q_F Q_D))⟩

/-- One base-field polynomial behind the AIR masking budget: the descended
envelope. Its coefficients are prime-field lifts of the Frobenius-invariant
envelope coefficients, so base-changing it back recovers the paper's envelope
polynomial. -/
noncomputable def baseFieldEnvelopePolynomial
    (g : ZMod p)
    (d_air : ℕ)
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    Polynomial (ZMod p) :=
  (baseFieldEnvelopePolynomialAux (p := p) (e := e) g d_air h_d_pos Q_F Q_D).1

/-- Base-changing the descended envelope recovers the paper's envelope
polynomial. -/
lemma baseFieldEnvelopePolynomial_map
    (g : ZMod p)
    (d_air : ℕ)
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d_air h_d_pos Q_F Q_D).map
        (algebraMap (ZMod p) (GaloisField p e)) =
      protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D :=
  (baseFieldEnvelopePolynomialAux (p := p) (e := e) g d_air h_d_pos Q_F Q_D).2.1

/-- The descended envelope has the same natural degree as the envelope. -/
lemma baseFieldEnvelopePolynomial_natDegree
    (g : ZMod p)
    (d_air : ℕ)
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d_air h_d_pos Q_F Q_D).natDegree =
      (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree :=
  (baseFieldEnvelopePolynomialAux (p := p) (e := e) g d_air h_d_pos Q_F Q_D).2.2.1

/-- The descended envelope is monic. -/
lemma baseFieldEnvelopePolynomial_monic
    (g : ZMod p)
    (d_air : ℕ)
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d_air h_d_pos Q_F Q_D).Monic :=
  (baseFieldEnvelopePolynomialAux (p := p) (e := e) g d_air h_d_pos Q_F Q_D).2.2.2

/-- The paper's exact degree bound for the base-field envelope:
`deg ≤ 2·d·(e·|Q_F| + |Q_D|) + |Q_D| ≤ 2·d·(e·n_F + n_D) + n_D`. -/
lemma baseFieldEnvelopePolynomial_natDegree_le
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    {n_F n_D : ℕ}
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D) :
    (baseFieldEnvelopePolynomial (p := p) (e := e) g d_air h_d_pos Q_F Q_D).natDegree ≤
      2 * d_air * (e * n_F + n_D) + n_D := by
  rw [baseFieldEnvelopePolynomial_natDegree (p := p) (e := e) g d_air h_d_pos Q_F Q_D]
  have h_inner : e * Q_F.card + Q_D.card ≤ e * n_F + n_D :=
    add_le_add (Nat.mul_le_mul_left e h_nF) h_nD
  calc (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree
      ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card :=
        protocolEnvelopePolynomial_natDegree_bound (p := p) (e := e) g h_d_pos Q_F Q_D
    _ ≤ 2 * d_air * (e * n_F + n_D) + n_D :=
        add_le_add (Nat.mul_le_mul_left _ h_inner) h_nD

end BaseFieldEnvelope

end ZkStarks
