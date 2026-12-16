module
public import ZkStarks.Lemmas.AIRSemantics.AmbientField
public section
@[expose] section

/-! # Protocol 3 query and splitting-field environment

This module contains the query domains and splitting-field environments used
with the ambient-field algebra in `AIRSemantics.AmbientField`.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace ZkStarks

attribute [local instance] splittingFieldDecidableEq algebraicClosureDecidableEq

variable {p : ℕ} [Fact p.Prime]

section BaseFieldQueryEnvironment

variable {e : ℕ} [he : Fact (e > 0)]

/-- The ambient field `F = F_{p^e}` from Protocol 3 (IOP for AIR using DEEP-ALI). -/
abbrev AIRProtocolField (p : ℕ) [Fact p.Prime] (e : ℕ) [Fact (e > 0)] :=
  GaloisField p e

/-- The translated DEEP queries `g · Q_F` from the paper. -/
def deepQueryTranslate
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) : Finset (AIRProtocolField p e) :=
  Q_F.image (fun z => (algebraMap (ZMod p) (AIRProtocolField p e) g) * z)

/-- The paper's set `Q₁ = ⋃_{φ ∈ Gal(F/F_p)} φ(Q_F ∪ g·Q_F)`.

Here `galoisOrbit` already computes the union of Frobenius/Galois conjugates. -/
def airQ1
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) : Finset (AIRProtocolField p e) :=
  galoisOrbit (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)

/-- The paper's set `Q₂ = Q_D ∪ g^d · Q_D`. -/
def airQ2
    (g : ZMod p) (d_air : ℕ)
    (Q_D : Finset (ZMod p)) : Finset (ZMod p) :=
  Q_D ∪ Q_D.image (fun x => (g ^ d_air) * x)

/-- The paper's set `Q₃ = Q_D`. -/
def airQ3
    (Q_D : Finset (ZMod p)) : Finset (ZMod p) :=
  Q_D

-- ================================================================================
-- Query Environment Membership Lemmas
-- ================================================================================

/-- A DEEP point belongs to the union expanded by Galois closure to form `Q₁`. -/
lemma mem_QF_union_deepQueryTranslate
    (g : ZMod p) (Q_F : Finset (AIRProtocolField p e)) (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    z ∈ Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F := Finset.mem_union_left _ h_z_in_QF

/-- A shifted DEEP point belongs to the translated query set. -/
lemma mem_gz_deepQueryTranslate
    (g : ZMod p) (Q_F : Finset (AIRProtocolField p e)) (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) : (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
      deepQueryTranslate (p := p) (e := e) g Q_F := by
  simpa [deepQueryTranslate] using
    Finset.mem_image_of_mem (fun z => algebraMap (ZMod p) (AIRProtocolField p e) g * z) h_z_in_QF

/-- A DEEP point belongs to `Q₁ = GalOrbit(Q_F ∪ g·Q_F)`. -/
lemma mem_QF_airQ1
    (g : ZMod p) (Q_F : Finset (AIRProtocolField p e)) (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) : z ∈ airQ1 (p := p) (e := e) g Q_F := by
  simpa [airQ1] using mem_galoisOrbit_of_mem_frobeniusOrbit
    (mem_QF_union_deepQueryTranslate (p := p) (e := e) g Q_F z h_z_in_QF)
    (self_mem_frobeniusOrbit (p := p) (e := e) z)

/-- A shifted DEEP point belongs to the Galois-expanded set `Q₁`. -/
lemma mem_gz_airQ1
    (g : ZMod p) (Q_F : Finset (AIRProtocolField p e)) (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) : (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
      airQ1 (p := p) (e := e) g Q_F := by
  simpa [airQ1] using mem_galoisOrbit_of_mem_frobeniusOrbit
    (Finset.mem_union_right _
      (mem_gz_deepQueryTranslate (p := p) (e := e) g Q_F z h_z_in_QF))
    (self_mem_frobeniusOrbit (p := p) (e := e)
      ((algebraMap (ZMod p) (AIRProtocolField p e) g) * z))

omit [Fact (Nat.Prime p)] in
/-- The paper's envelope polynomial over the base protocol field `F`. -/
def protocolEnvelopePolynomial
    (g : ZMod p) (d_air : ℕ) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) : Polynomial (AIRProtocolField p e) :=
  airEnvelopePolynomial (K := AIRProtocolField p e)
    d_air
    (airQ1 (p := p) (e := e) g Q_F) (airQ2 g d_air Q_D) (airQ3 Q_D)

lemma protocolEnvelopePolynomial_monic
    (g : ZMod p) {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).Monic := by
  refine Polynomial.Monic.mul ?_ ?_
  · refine Polynomial.Monic.mul ?_ ?_
    · exact Polynomial.monic_prod_of_monic _ _ (fun w _ =>
        Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos))
    · exact Polynomial.monic_prod_of_monic _ _ (fun x _ =>
        Polynomial.monic_X_pow_sub_C (embedBasePoint (K := AIRProtocolField p e) x)
          (Nat.ne_of_gt h_d_pos))
  · exact Polynomial.monic_prod_of_monic _ _ (fun x _ =>
      Polynomial.monic_X_sub_C (embedBasePoint (K := AIRProtocolField p e) x))

lemma protocolEnvelopePolynomial_ne_zero
    (g : ZMod p) {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D ≠ 0 := (protocolEnvelopePolynomial_monic (p := p) (e := e) g h_d_pos Q_F Q_D).ne_zero

lemma protocolEnvelopePolynomial_natDegree
    (g : ZMod p) {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree =
      d_air * (airQ1 (p := p) (e := e) g Q_F).card +
        d_air * (airQ2 g d_air Q_D).card +
        (airQ3 Q_D).card := by
  have h_prod1_monic :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun w _ =>
      Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos))
  have h_prod2_monic :
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air -
          Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ =>
      Polynomial.monic_X_pow_sub_C (embedBasePoint (K := AIRProtocolField p e) x)
        (Nat.ne_of_gt h_d_pos))
  have h_prod1_deg :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))).natDegree =
        (airQ1 (p := p) (e := e) g Q_F).card * d_air := by
    rw [Polynomial.natDegree_prod_of_monic (f := fun w : AIRProtocolField p e =>
      Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))]
    · simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const_nat]
    · intro w hw
      exact Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos)
  simp only [protocolEnvelopePolynomial, airEnvelopePolynomial, airQ3,
    (h_prod1_monic.mul h_prod2_monic).natDegree_mul' (show
      (∏ x ∈ Q_D, (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0
        from Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)),
    h_prod1_monic.natDegree_mul' (show
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0
        from Finset.prod_ne_zero_iff.mpr (fun _ _ =>
          Polynomial.X_pow_sub_C_ne_zero h_d_pos _)),
    h_prod1_deg]
  simp [Polynomial.natDegree_prod', h_d_pos]
  ring

lemma airQ1_card_bound
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    (airQ1 (p := p) (e := e) g Q_F).card ≤ 2 * e * Q_F.card := by
  have h_union :
      (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card ≤
        Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card := Finset.card_union_le _ _
  have h_translate :
      (deepQueryTranslate (p := p) (e := e) g Q_F).card ≤ Q_F.card := Finset.card_image_le
  calc
    (airQ1 (p := p) (e := e) g Q_F).card
      ≤ e * (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card :=
        galoisOrbit.card_bound (p := p) (e := e)
          (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)
    _ ≤ e * (Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card) := by
        gcongr
    _ ≤ e * (Q_F.card + Q_F.card) := by
        gcongr
    _ = 2 * e * Q_F.card := by ring

lemma airQ2_card_bound
    (g : ZMod p) (d_air : ℕ)
    (Q_D : Finset (ZMod p)) : (airQ2 g d_air Q_D).card ≤ 2 * Q_D.card := calc
    (airQ2 g d_air Q_D).card
      ≤ Q_D.card + (Q_D.image (fun x => (g ^ d_air) * x)).card := Finset.card_union_le _ _
    _ ≤ Q_D.card + Q_D.card := add_le_add_right Finset.card_image_le Q_D.card
    _ = 2 * Q_D.card := by ring

/-- Degree form of the paper's cardinality bound for the envelope polynomial.

This is useful after changing fields: the roots in any target field are bounded by the
mapped polynomial's degree, which is the base envelope degree. -/
lemma protocolEnvelopePolynomial_natDegree_bound
    (g : ZMod p) {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree ≤
      2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := calc
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree
        = d_air * (airQ1 (p := p) (e := e) g Q_F).card +
          d_air * (airQ2 g d_air Q_D).card +
          (airQ3 Q_D).card :=
            protocolEnvelopePolynomial_natDegree (p := p) (e := e) g h_d_pos Q_F Q_D
    _ ≤ d_air * (2 * e * Q_F.card) + d_air * (2 * Q_D.card) + Q_D.card :=
        add_le_add
          (add_le_add
            (Nat.mul_le_mul_left _ (airQ1_card_bound (p := p) (e := e) g Q_F))
            (Nat.mul_le_mul_left _ (airQ2_card_bound g d_air Q_D)))
          (by simp [airQ3])
    _ = 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by ring


/-- Polynomial composition preserves divisibility.

This small algebra bridge is used below to pass from the linear factors of
`v_D(X)` to the `X^d - x` factors of the paper's `v_D(X^d)`. -/
lemma polynomial_comp_dvd_comp
    {F : Type*} [CommSemiring F] {f g q : Polynomial F}
    (h : f ∣ g) : f.comp q ∣ g.comp q := by
  rcases h with ⟨r, rfl⟩
  exact ⟨r.comp q, Polynomial.mul_comp f r q⟩


end BaseFieldQueryEnvironment

end ZkStarks
