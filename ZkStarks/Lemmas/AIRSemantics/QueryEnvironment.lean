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
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset (AIRProtocolField p e) :=
  Q_F.image (fun z => (algebraMap (ZMod p) (AIRProtocolField p e) g) * z)

/-- The paper's set `Q₁ = ⋃_{φ ∈ Gal(F/F_p)} φ(Q_F ∪ g·Q_F)`.

Here `galoisOrbit` already computes the union of Frobenius/Galois conjugates. -/
def airQ1
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset (AIRProtocolField p e) :=
  galoisOrbit (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)

/-- The paper's set `Q₂ = Q_D ∪ g^d · Q_D`. -/
def airQ2
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p)) :
    Finset (ZMod p) :=
  Q_D ∪ Q_D.image (fun x => (g ^ d_air) * x)

/-- The paper's set `Q₃ = Q_D`. -/
def airQ3
    (Q_D : Finset (ZMod p)) :
    Finset (ZMod p) :=
  Q_D

-- ================================================================================
-- Query Environment Membership Lemmas
-- ================================================================================

/-- A DEEP point belongs to the union expanded by Galois closure to form `Q₁`. -/
lemma mem_QF_union_deepQueryTranslate
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    z ∈ Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F := by
  exact Finset.mem_union_left _ h_z_in_QF

/-- A shifted DEEP point belongs to the translated query set. -/
lemma mem_gz_deepQueryTranslate
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
      deepQueryTranslate (p := p) (e := e) g Q_F := by
  unfold deepQueryTranslate
  exact Finset.mem_image_of_mem _ h_z_in_QF

/-- A DEEP point belongs to `Q₁ = GalOrbit(Q_F ∪ g·Q_F)`. -/
lemma mem_QF_airQ1
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    z ∈ airQ1 (p := p) (e := e) g Q_F := by
  have h_union : z ∈ Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F := by
    exact mem_QF_union_deepQueryTranslate (p := p) (e := e) g Q_F z h_z_in_QF
  unfold airQ1
  exact mem_galoisOrbit_of_mem_frobeniusOrbit h_union
    (self_mem_frobeniusOrbit (p := p) (e := e) z)

/-- A shifted DEEP point belongs to the Galois-expanded set `Q₁`. -/
lemma mem_gz_airQ1
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (z : AIRProtocolField p e)
    (h_z_in_QF : z ∈ Q_F) :
    (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
      airQ1 (p := p) (e := e) g Q_F := by
  have h_union :
      (algebraMap (ZMod p) (AIRProtocolField p e) g) * z ∈
        Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F := by
    apply Finset.mem_union_right
    exact mem_gz_deepQueryTranslate (p := p) (e := e) g Q_F z h_z_in_QF
  unfold airQ1
  exact mem_galoisOrbit_of_mem_frobeniusOrbit h_union
    (self_mem_frobeniusOrbit (p := p) (e := e)
      ((algebraMap (ZMod p) (AIRProtocolField p e) g) * z))

/-- A base-domain FRI point belongs to `Q₂ = Q_D ∪ g^d·Q_D`. -/
lemma mem_QD_airQ2
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p))
    (x : ZMod p)
    (h_x_in_QD : x ∈ Q_D) :
    x ∈ airQ2 g d_air Q_D := by
  unfold airQ2
  exact Finset.mem_union_left _ h_x_in_QD

omit [Fact (Nat.Prime p)] in
/-- **FRI query membership in Q₃**: `x ∈ Q_D` implies `x ∈ airQ3 Q_D`.

Since `Q₃ = Q_D`, this is immediate. -/
lemma mem_QD_airQ3
    (Q_D : Finset (ZMod p))
    (x : ZMod p)
    (h_x_in_QD : x ∈ Q_D) :
    x ∈ airQ3 Q_D := by
  unfold airQ3
  exact h_x_in_QD

/-- The paper's envelope polynomial over the base protocol field `F`. -/
def protocolEnvelopePolynomial
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    Polynomial (AIRProtocolField p e) :=
  airEnvelopePolynomial (K := AIRProtocolField p e)
    d_air
    (airQ1 (p := p) (e := e) g Q_F)
    (airQ2 g d_air Q_D)
    (airQ3 Q_D)

lemma protocolEnvelopePolynomial_monic
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).Monic := by
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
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
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D ≠ 0 := by
  exact (protocolEnvelopePolynomial_monic (p := p) (e := e) g h_d_pos Q_F Q_D).ne_zero

lemma protocolEnvelopePolynomial_natDegree
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree =
      d_air * (airQ1 (p := p) (e := e) g Q_F).card +
        d_air * (airQ2 g d_air Q_D).card +
        (airQ3 Q_D).card := by
  have h_prod1_ne :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_pow_sub_C_ne_zero h_d_pos _)
  have h_prod2_ne :
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air -
          Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_pow_sub_C_ne_zero h_d_pos _)
  have h_prod3_ne :
      (∏ x ∈ airQ3 Q_D,
        (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)
  have h_prod1_monic :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))).Monic := by
    exact Polynomial.monic_prod_of_monic _ _ (fun w _ =>
      Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos))
  have h_prod2_monic :
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air -
          Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))).Monic := by
    exact Polynomial.monic_prod_of_monic _ _ (fun x _ =>
      Polynomial.monic_X_pow_sub_C (embedBasePoint (K := AIRProtocolField p e) x)
        (Nat.ne_of_gt h_d_pos))
  have h_prod12_monic :
      ((∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
          (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))) *
        ∏ x ∈ airQ2 g d_air Q_D,
          (Polynomial.X ^ d_air -
            Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))).Monic := by
    exact h_prod1_monic.mul h_prod2_monic
  have h_prod1_deg :
      (∏ w ∈ airQ1 (p := p) (e := e) g Q_F,
        (Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))).natDegree =
        (airQ1 (p := p) (e := e) g Q_F).card * d_air := by
    rw [Polynomial.natDegree_prod_of_monic (f := fun w : AIRProtocolField p e =>
      Polynomial.X ^ d_air - Polynomial.C (w ^ d_air))]
    · simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const_nat]
    · intro w hw
      exact Polynomial.monic_X_pow_sub_C (w ^ d_air) (Nat.ne_of_gt h_d_pos)
  unfold protocolEnvelopePolynomial airEnvelopePolynomial airQ3
  rw [h_prod12_monic.natDegree_mul' (show
      (∏ x ∈ Q_D, (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0
        from h_prod3_ne)]
  rw [h_prod1_monic.natDegree_mul' (show
      (∏ x ∈ airQ2 g d_air Q_D,
        (Polynomial.X ^ d_air - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x))) ≠ 0
        from h_prod2_ne)]
  rw [h_prod1_deg]
  simp [Polynomial.natDegree_prod', h_d_pos]
  ring

lemma deepQueryTranslate_card_le
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    (deepQueryTranslate (p := p) (e := e) g Q_F).card ≤ Q_F.card := by
  exact Finset.card_image_le

lemma airQ1_card_bound
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e)) :
    (airQ1 (p := p) (e := e) g Q_F).card ≤ 2 * e * Q_F.card := by
  have h_union :
      (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card ≤
        Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card := by
    exact Finset.card_union_le _ _
  have h_translate :
      (deepQueryTranslate (p := p) (e := e) g Q_F).card ≤ Q_F.card := by
    exact deepQueryTranslate_card_le (p := p) (e := e) g Q_F
  calc
    (airQ1 (p := p) (e := e) g Q_F).card
      ≤ e * (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F).card := by
        simpa [airQ1] using galoisOrbit.card_bound (p := p) (e := e)
          (Q_F ∪ deepQueryTranslate (p := p) (e := e) g Q_F)
    _ ≤ e * (Q_F.card + (deepQueryTranslate (p := p) (e := e) g Q_F).card) := by
        gcongr
    _ ≤ e * (Q_F.card + Q_F.card) := by
        gcongr
    _ = 2 * e * Q_F.card := by ring

lemma airQ2_card_bound
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p)) :
    (airQ2 g d_air Q_D).card ≤ 2 * Q_D.card := by
  have h_img :
      (Q_D.image (fun x => (g ^ d_air) * x)).card ≤ Q_D.card := by
    exact Finset.card_image_le
  calc
    (airQ2 g d_air Q_D).card
      ≤ Q_D.card + (Q_D.image (fun x => (g ^ d_air) * x)).card := by
        exact Finset.card_union_le _ _
    _ ≤ Q_D.card + Q_D.card := by
        exact add_le_add_right h_img Q_D.card
    _ = 2 * Q_D.card := by ring

omit [Fact p.Prime] in
@[simp] lemma airQ3_card
    (Q_D : Finset (ZMod p)) :
    (airQ3 Q_D).card = Q_D.card := by
  rfl

/-- Degree form of the paper's cardinality bound for the envelope polynomial.

This is useful after changing fields: the roots in any target field are bounded by the
mapped polynomial's degree, which is the base envelope degree. -/
lemma protocolEnvelopePolynomial_natDegree_bound
    (g : ZMod p)
    {d_air : ℕ}
    (h_d_pos : 0 < d_air)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) :
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree ≤
      2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
  have h_Q1 :
      (airQ1 (p := p) (e := e) g Q_F).card ≤ 2 * e * Q_F.card := by
    exact airQ1_card_bound (p := p) (e := e) g Q_F
  have h_Q2 :
      (airQ2 g d_air Q_D).card ≤ 2 * Q_D.card := by
    exact airQ2_card_bound g d_air Q_D
  have h_sum12 :
      d_air * (airQ1 (p := p) (e := e) g Q_F).card +
        d_air * (airQ2 g d_air Q_D).card ≤
          d_air * (2 * e * Q_F.card) + d_air * (2 * Q_D.card) := by
    exact add_le_add (Nat.mul_le_mul_left _ h_Q1) (Nat.mul_le_mul_left _ h_Q2)
  calc
    (protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).natDegree
        = d_air * (airQ1 (p := p) (e := e) g Q_F).card +
          d_air * (airQ2 g d_air Q_D).card +
          (airQ3 Q_D).card := by
            rw [protocolEnvelopePolynomial_natDegree (p := p) (e := e) g h_d_pos Q_F Q_D]
    _ ≤ d_air * (2 * e * Q_F.card) + d_air * (2 * Q_D.card) + Q_D.card := by
        exact add_le_add h_sum12 (by simp [airQ3])
    _ = 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by ring

/-- The paper's pre-splitting-field query environment over `F`.

This packages the explicit `Q₁/Q₂/Q₃` objects and their cardinality bounds before passing to
the splitting field in which the envelope polynomial fully factors. -/
structure AIRBaseQueryEnvironment
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  Q1 : Finset (AIRProtocolField p e) := airQ1 (p := p) (e := e) g Q_F
  Q2 : Finset (ZMod p) := airQ2 g d_air Q_D
  Q3 : Finset (ZMod p) := airQ3 Q_D
  h_Q1_card :
    Q1.card ≤ 2 * e * Q_F.card := by
      simpa [Q1] using airQ1_card_bound (p := p) (e := e) g Q_F
  h_Q2_card :
    Q2.card ≤ 2 * Q_D.card := by
      simpa [Q2] using airQ2_card_bound g d_air Q_D
  h_Q3_card :
    Q3.card = Q_D.card := by
      simpa [Q3] using airQ3_card Q_D

/-- Paper splitting-field setup for Lemma 3 (Quotient components).

This structure corresponds to the paper's finite extension field `K` together
with the enlarged environment `Qbar`. In the paper, `K` is obtained by making
`v_D(X^d)` split, then `Qbar` is the root set of the envelope polynomial built
from `Q₁`, `Q₂`, and `Q₃`. The structure records exactly the facts consumed by
the formal Layer 2 reconstruction and measure arguments:
- the base query environment,
- the finite root set `Qbar`,
- the fact that `Qbar` is the envelope root set in `Ksplit`,
- the paper cardinality bound for `Qbar`. -/
structure AIRSplittingFieldSetup
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  baseEnv : AIRBaseQueryEnvironment (p := p) (e := e) g d_air Q_F Q_D
  Qbar : Finset Ksplit
  /-- `Qbar` is the root set of the envelope polynomial after base change to `Ksplit`. -/
  h_Qbar_roots_envelope :
    ∀ x : Ksplit,
      x ∈ Qbar ↔
        (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
          (algebraMap (AIRProtocolField p e) Ksplit)).eval x = 0)
  /-- The paper's cardinality target for the enlarged environment. -/
  h_Qbar_card :
    Qbar.card ≤ 2 * d_air * (e * n_F + n_D) + n_D

/-- Envelope-root setup over an arbitrary candidate paper field `Ksplit`.

This is the formal bridge used to align with the paper's construction: once a
candidate finite field `Ksplit` is supplied, for example the paper's splitting
field of `v_D(X^d)`, we take `Qbar` to be the roots in `Ksplit` of the
base-changed envelope polynomial. The cardinality bound follows from the degree
of the envelope polynomial and does not require using the envelope polynomial's
own Mathlib `SplittingField`. -/
def protocolEnvelopeRootSetSetup
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (h_d_pos : 0 < d_air)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D) :
    AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D where
  baseEnv :=
    { Q1 := airQ1 (p := p) (e := e) g Q_F
      Q2 := airQ2 g d_air Q_D
      Q3 := airQ3 Q_D
      h_Q1_card := by
        simpa using airQ1_card_bound (p := p) (e := e) g Q_F
      h_Q2_card := by
        simpa using airQ2_card_bound g d_air Q_D
      h_Q3_card := by
        rfl }
  Qbar := by
    classical
    exact (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
      (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset)
  h_Qbar_roots_envelope := by
    classical
    intro x
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have hP_ne : P ≠ 0 := by
      simpa [P] using
        protocolEnvelopePolynomial_ne_zero (p := p) (e := e) g h_d_pos Q_F Q_D
    have hmap_ne : P.map (algebraMap (AIRProtocolField p e) Ksplit) ≠ 0 := by
      exact Polynomial.map_ne_zero hP_ne
    change x ∈ (P.map (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset ↔
      (P.map (algebraMap (AIRProtocolField p e) Ksplit)).eval x = 0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
    exact IsRoot.def
  h_Qbar_card := by
    classical
    let P := protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D
    have h_roots_degree :
        (P.map (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset.card ≤
          (P.map (algebraMap (AIRProtocolField p e) Ksplit)).natDegree := by
      exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    have h_degree_bound :
        P.natDegree ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := by
      simpa [P] using
        protocolEnvelopePolynomial_natDegree_bound (p := p) (e := e) g h_d_pos Q_F Q_D
    have h_inner :
        e * Q_F.card + Q_D.card ≤ e * n_F + n_D := by
      exact add_le_add (Nat.mul_le_mul_left _ h_nF) h_nD
    calc
      (P.map (algebraMap (AIRProtocolField p e) Ksplit)).roots.toFinset.card
          ≤ (P.map (algebraMap (AIRProtocolField p e) Ksplit)).natDegree := h_roots_degree
      _ = P.natDegree := by simp
      _ ≤ 2 * d_air * (e * Q_F.card + Q_D.card) + Q_D.card := h_degree_bound
      _ ≤ 2 * d_air * (e * n_F + n_D) + n_D := by
          exact add_le_add (Nat.mul_le_mul_left _ h_inner) h_nD

/-- Any `d`-th root of an element from the paper's `Q₁` factor lies in the enlarged
environment `Qbar`.

This discharges the envelope-polynomial part of the DEEP/coset membership obligations:
the first product factor of the envelope is `∏_{w ∈ Q₁} (X^d - w^d)`. -/
lemma AIRSplittingFieldSetup.mem_Qbar_of_airQ1_pow_eq
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    {w : AIRProtocolField p e}
    (hw : w ∈ airQ1 (p := p) (e := e) g Q_F)
    {y : Ksplit}
    (hy : y ^ d_air = algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air)) :
    y ∈ setup.Qbar := by
  rw [setup.h_Qbar_roots_envelope]
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_left
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hw (by simp [hy])

/-- Any `d`-th root of an embedded element from the paper's `Q₂` factor lies in `Qbar`.

This is the envelope-polynomial source of FRI quotient-coset membership. -/
lemma AIRSplittingFieldSetup.mem_Qbar_of_airQ2_pow_eq
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    {x : ZMod p}
    (hx : x ∈ airQ2 g d_air Q_D)
    {y : Ksplit}
    (hy : y ^ d_air =
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x)) :
    y ∈ setup.Qbar := by
  rw [setup.h_Qbar_roots_envelope]
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_right
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hx (by simp [hy])

/-- Embedded elements from the paper's `Q₃` factor lie in `Qbar`.

This is the envelope-polynomial source of direct FRI query membership. -/
lemma AIRSplittingFieldSetup.mem_Qbar_of_airQ3_eq
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    {x : ZMod p}
    (hx : x ∈ airQ3 Q_D) :
    algebraMap (AIRProtocolField p e) Ksplit
      (embedBasePoint (K := AIRProtocolField p e) x) ∈ setup.Qbar := by
  rw [setup.h_Qbar_roots_envelope]
  unfold protocolEnvelopePolynomial airEnvelopePolynomial
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
  apply mul_eq_zero_of_right
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

/-- Factorwise trace-avoidance conditions for the AIR envelope polynomial.

This is the concrete geometric condition needed to upgrade recovery-coset
avoidance to global `Qbar` avoidance: every embedded trace-domain point must
avoid all factors of the paper envelope polynomial. Equivalently, the envelope
polynomial has no roots on the trace domain. -/
structure AIREnvelopeTraceAvoidance
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- Trace points avoid the `Q₁` root factors `X^d - w^d`. -/
  h_airQ1 :
    ∀ y ∈ embeddedTraceDomain (K := Ksplit) H,
      ∀ w ∈ airQ1 (p := p) (e := e) g Q_F,
        y ^ d_air ≠ algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air)
  /-- Trace points avoid the `Q₂` root factors `X^d - x`. -/
  h_airQ2 :
    ∀ y ∈ embeddedTraceDomain (K := Ksplit) H,
      ∀ x ∈ airQ2 g d_air Q_D,
        y ^ d_air ≠ algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x)
  /-- Trace points avoid the direct `Q₃` linear factors. -/
  h_airQ3 :
    ∀ y ∈ embeddedTraceDomain (K := Ksplit) H,
      ∀ x ∈ airQ3 Q_D,
        y ≠ algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x)

/-- The set of `d`-th powers of embedded trace-domain points. -/
def traceDthPowerSet
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (H : Finset (ZMod p))
    (d_air : ℕ) :
    Finset Ksplit :=
  (embeddedTraceDomain (K := Ksplit) H).image (fun y => y ^ d_air)

/-- The `Q₁` envelope values `w^d`, lifted to the splitting field. -/
def airQ1EnvelopeDthPowerValues
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset Ksplit :=
  (airQ1 (p := p) (e := e) g Q_F).image
    (fun w => algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air))

/-- The `Q₂` envelope values, lifted to the splitting field. -/
def airQ2EnvelopeValues
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (g : ZMod p)
    (d_air : ℕ)
    (Q_D : Finset (ZMod p)) :
    Finset Ksplit :=
  (airQ2 g d_air Q_D).image
    (fun x =>
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x))

/-- The direct `Q₃` envelope values, lifted to the splitting field. -/
def airQ3EnvelopeValues
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (Q_D : Finset (ZMod p)) :
    Finset Ksplit :=
  (airQ3 Q_D).image
    (fun x =>
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x))

/-- Finite disjointness form of the paper's final envelope trace-avoidance obligation.

This is more concrete than `AIREnvelopeTraceAvoidance`: it says the finite sets of
values appearing in the AIR envelope factors are disjoint from the corresponding
trace-domain value sets. -/
structure AIREnvelopeTraceExclusion
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- `Q₁` `d`-power envelope values avoid trace-domain `d`-powers. -/
  h_airQ1_disjoint :
    Disjoint
      (airQ1EnvelopeDthPowerValues (p := p) (e := e) Ksplit g d_air Q_F)
      (traceDthPowerSet (p := p) Ksplit H d_air)
  /-- `Q₂` envelope values avoid trace-domain `d`-powers. -/
  h_airQ2_disjoint :
    Disjoint
      (airQ2EnvelopeValues (p := p) (e := e) Ksplit g d_air Q_D)
      (traceDthPowerSet (p := p) Ksplit H d_air)
  /-- `Q₃` direct values avoid the embedded trace domain. -/
  h_airQ3_disjoint :
    Disjoint
      (airQ3EnvelopeValues (p := p) (e := e) Ksplit Q_D)
      (embeddedTraceDomain (K := Ksplit) H)

/-- DEEP-query bases whose full `Q₁` contribution hits the trace-domain `d`-power set.

Avoiding this finite set is the executable query-side condition that implies the
`Q₁` part of `AIREnvelopeTraceExclusion`. -/
def airQ1EnvelopeTraceBadBases
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (AIRProtocolField p e) := by
  classical
  exact (Finset.univ : Finset (AIRProtocolField p e)).filter
    (fun z =>
      ∃ w ∈ airQ1 (p := p) (e := e) g ({z} : Finset (AIRProtocolField p e)),
        algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) ∈
          traceDthPowerSet (p := p) Ksplit H d_air)

/-- FRI targets whose `Q₂ = Q_D ∪ g^d·Q_D` contribution hits the trace-domain
`d`-power set. -/
def airQ2EnvelopeTraceBadTargets
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (ZMod p) := by
  classical
  exact (Finset.univ : Finset (ZMod p)).filter
    (fun x =>
      ∃ y ∈ airQ2 g d_air ({x} : Finset (ZMod p)),
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) y) ∈
          traceDthPowerSet (p := p) Ksplit H d_air)

/-- FRI targets whose direct `Q₃` contribution lies in the embedded trace domain. -/
def airQ3EnvelopeTraceBadTargets
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p)) :
    Finset (ZMod p) := by
  classical
  exact (Finset.univ : Finset (ZMod p)).filter
    (fun x =>
      algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x) ∈
        embeddedTraceDomain (K := Ksplit) H)

/-- Combined FRI target bad set for the `Q₂` and `Q₃` envelope factors. -/
def airQ23EnvelopeTraceBadTargets
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (ZMod p) :=
  airQ2EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air ∪
    airQ3EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H

/-- Envelope-safe DEEP query domain: bases whose entire singleton `Q₁`
contribution avoids trace-domain envelope roots. -/
def airDeepEnvelopeQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (AIRProtocolField p e) :=
  (Finset.univ : Finset (AIRProtocolField p e)) \
    airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air

/-- Envelope-safe FRI target domain: targets whose `Q₂` and `Q₃` contributions
avoid trace-domain envelope roots. -/
def airFRIEnvelopeQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (H : Finset (ZMod p))
    (g : ZMod p)
    (d_air : ℕ) :
    Finset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)) \
    airQ23EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air

/-- Any element of `Q₁(Q_F)` comes from the singleton `Q₁({z})` for some
`z ∈ Q_F`. -/
lemma exists_mem_airQ1_singleton_of_mem_airQ1
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {w : AIRProtocolField p e}
    (hw : w ∈ airQ1 (p := p) (e := e) g Q_F) :
    ∃ z ∈ Q_F,
      w ∈ airQ1 (p := p) (e := e) g ({z} : Finset (AIRProtocolField p e)) := by
  classical
  simp only [airQ1, galoisOrbit, Finset.mem_biUnion, Finset.mem_union,
    deepQueryTranslate, Finset.mem_image, Finset.mem_range] at hw ⊢
  rcases hw with ⟨base, hbase, i, hi, hpow⟩
  rcases hbase with hbase | hbase
  · exact ⟨base, hbase, base, Or.inl (by simp), i, hi, hpow⟩
  · rcases hbase with ⟨z, hz, rfl⟩
    exact ⟨z, hz,
      (algebraMap (ZMod p) (AIRProtocolField p e) g) * z,
      Or.inr ⟨z, by simp, rfl⟩, i, hi, hpow⟩

/-- Any element of `Q₂(Q_D)` comes from the singleton `Q₂({x})` for some
`x ∈ Q_D`. -/
lemma exists_mem_airQ2_singleton_of_mem_airQ2
    {g : ZMod p}
    {d_air : ℕ}
    {Q_D : Finset (ZMod p)}
    {y : ZMod p}
    (hy : y ∈ airQ2 g d_air Q_D) :
    ∃ x ∈ Q_D, y ∈ airQ2 g d_air ({x} : Finset (ZMod p)) := by
  classical
  simp only [airQ2, Finset.mem_union, Finset.mem_image] at hy ⊢
  rcases hy with hy | hy
  · exact ⟨y, hy, Or.inl (by simp)⟩
  · rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, Or.inr ⟨x, by simp, rfl⟩⟩

/-- The `Q₁` envelope-value set is disjoint from trace `d`-powers if every
selected DEEP query base avoids `airQ1EnvelopeTraceBadBases`. -/
lemma airQ1EnvelopeDthPowerValues_disjoint_of_badBaseAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    (h_avoid :
      ∀ z ∈ Q_F,
        z ∉ airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air) :
    Disjoint
      (airQ1EnvelopeDthPowerValues (p := p) (e := e) Ksplit g d_air Q_F)
      (traceDthPowerSet (p := p) Ksplit H d_air) := by
  classical
  rw [Finset.disjoint_left]
  intro value hvalue htrace
  rcases Finset.mem_image.mp hvalue with ⟨w, hw, rfl⟩
  rcases exists_mem_airQ1_singleton_of_mem_airQ1
      (p := p) (e := e) (g := g) (Q_F := Q_F) hw with
    ⟨z, hz, hw_singleton⟩
  exact h_avoid z hz (by
    unfold airQ1EnvelopeTraceBadBases
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, ⟨w, hw_singleton, htrace⟩⟩)

/-- The `Q₂` envelope-value set is disjoint from trace `d`-powers if every
selected FRI target avoids `airQ2EnvelopeTraceBadTargets`. -/
lemma airQ2EnvelopeValues_disjoint_of_badTargetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_D : Finset (ZMod p)}
    (h_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ2EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air) :
    Disjoint
      (airQ2EnvelopeValues (p := p) (e := e) Ksplit g d_air Q_D)
      (traceDthPowerSet (p := p) Ksplit H d_air) := by
  classical
  rw [Finset.disjoint_left]
  intro value hvalue htrace
  rcases Finset.mem_image.mp hvalue with ⟨y, hy, rfl⟩
  rcases exists_mem_airQ2_singleton_of_mem_airQ2
      (g := g) (d_air := d_air) (Q_D := Q_D) hy with
    ⟨x, hx, hy_singleton⟩
  exact h_avoid x hx (by
    unfold airQ2EnvelopeTraceBadTargets
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, ⟨y, hy_singleton, htrace⟩⟩)

/-- The `Q₃` envelope-value set is disjoint from the trace domain if every
selected FRI target avoids `airQ3EnvelopeTraceBadTargets`. -/
lemma airQ3EnvelopeValues_disjoint_of_badTargetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {Q_D : Finset (ZMod p)}
    (h_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ3EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H) :
    Disjoint
      (airQ3EnvelopeValues (p := p) (e := e) Ksplit Q_D)
      (embeddedTraceDomain (K := Ksplit) H) := by
  classical
  rw [Finset.disjoint_left]
  intro value hvalue htrace
  rcases Finset.mem_image.mp hvalue with ⟨x, hx, rfl⟩
  have hx_QD : x ∈ Q_D := by
    simpa [airQ3] using hx
  exact h_avoid x hx_QD (by
    unfold airQ3EnvelopeTraceBadTargets
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, htrace⟩)

/-- Build finite envelope trace exclusions from bad-set avoidance by the sampled
DEEP and FRI query sets. -/
theorem AIREnvelopeTraceExclusion.ofBadSetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_avoid :
      ∀ z ∈ Q_F,
        z ∉ airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air)
    (h_QD_Q2_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ2EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air)
    (h_QD_Q3_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ3EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D where
  h_airQ1_disjoint :=
    airQ1EnvelopeDthPowerValues_disjoint_of_badBaseAvoidance
      (p := p) (e := e) h_QF_avoid
  h_airQ2_disjoint :=
    airQ2EnvelopeValues_disjoint_of_badTargetAvoidance
      (p := p) (e := e) h_QD_Q2_avoid
  h_airQ3_disjoint :=
    airQ3EnvelopeValues_disjoint_of_badTargetAvoidance
      (p := p) (e := e) h_QD_Q3_avoid

/-- Combined-target variant of `AIREnvelopeTraceExclusion.ofBadSetAvoidance`. -/
theorem AIREnvelopeTraceExclusion.ofCombinedBadSetAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_avoid :
      ∀ z ∈ Q_F,
        z ∉ airQ1EnvelopeTraceBadBases (p := p) (e := e) Ksplit H g d_air)
    (h_QD_avoid :
      ∀ x ∈ Q_D,
        x ∉ airQ23EnvelopeTraceBadTargets (p := p) (e := e) Ksplit H g d_air) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D :=
  AIREnvelopeTraceExclusion.ofBadSetAvoidance
    (p := p) (e := e) h_QF_avoid
    (by
      intro x hx hbad
      exact h_QD_avoid x hx (Finset.mem_union_left _ hbad))
    (by
      intro x hx hbad
      exact h_QD_avoid x hx (Finset.mem_union_right _ hbad))

/-- Build finite envelope trace exclusions from query sets contained in the
envelope-safe domains. -/
theorem AIREnvelopeTraceExclusion.ofEnvelopeQueryDomains
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_subset :
      Q_F ⊆ airDeepEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d_air)
    (h_QD_subset :
      Q_D ⊆ airFRIEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d_air) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D :=
  AIREnvelopeTraceExclusion.ofCombinedBadSetAvoidance
    (p := p) (e := e)
    (by
      intro z hz hbad
      have hz_domain := h_QF_subset hz
      exact (Finset.mem_sdiff.mp hz_domain).2 hbad)
    (by
      intro x hx hbad
      have hx_domain := h_QD_subset hx
      exact (Finset.mem_sdiff.mp hx_domain).2 hbad)

/-- Finite envelope-value exclusions imply the pointwise trace-avoidance predicate
used by the `Qbar` certificate. -/
theorem AIREnvelopeTraceAvoidance.ofTraceExclusion
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (exclusion : AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit
      H g d_air Q_F Q_D) :
    AIREnvelopeTraceAvoidance (p := p) (e := e) Ksplit
      H g d_air Q_F Q_D where
  h_airQ1 := by
    intro y hy w hw heq
    have hw_value :
        algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) ∈
          airQ1EnvelopeDthPowerValues (p := p) (e := e) Ksplit g d_air Q_F := by
      exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
    have hy_power :
        y ^ d_air ∈ traceDthPowerSet (p := p) Ksplit H d_air := by
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hw_bad :
        algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) ∈
          traceDthPowerSet (p := p) Ksplit H d_air := by
      simpa [← heq] using hy_power
    exact (Finset.disjoint_left.mp exclusion.h_airQ1_disjoint) hw_value hw_bad
  h_airQ2 := by
    intro y hy x hx heq
    have hx_value :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          airQ2EnvelopeValues (p := p) (e := e) Ksplit g d_air Q_D := by
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hy_power :
        y ^ d_air ∈ traceDthPowerSet (p := p) Ksplit H d_air := by
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hx_bad :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          traceDthPowerSet (p := p) Ksplit H d_air := by
      simpa [← heq] using hy_power
    exact (Finset.disjoint_left.mp exclusion.h_airQ2_disjoint) hx_value hx_bad
  h_airQ3 := by
    intro y hy x hx heq
    have hx_value :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          airQ3EnvelopeValues (p := p) (e := e) Ksplit Q_D := by
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hx_bad :
        algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x) ∈
          embeddedTraceDomain (K := Ksplit) H := by
      simpa [← heq] using hy
    exact (Finset.disjoint_left.mp exclusion.h_airQ3_disjoint) hx_value hx_bad

/-- If every envelope factor is nonzero on the embedded trace domain, then the
paper envelope root set `Qbar` is globally disjoint from the trace domain. -/
lemma AIRSplittingFieldSetup.qbar_trace_avoidance_of_envelopeTraceAvoidance
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (setup : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g d_air Q_F Q_D n_F n_D)
    (avoid : AIREnvelopeTraceAvoidance (p := p) (e := e) Ksplit
      H g d_air Q_F Q_D) :
    ∀ z : setup.Qbar, z.1 ∉ embeddedTraceDomain (K := Ksplit) H := by
  classical
  intro z hz_trace
  have hroot := (setup.h_Qbar_roots_envelope z.1).mp z.2
  have h_eval_ne :
      (((protocolEnvelopePolynomial (p := p) (e := e) g d_air Q_F Q_D).map
          (algebraMap (AIRProtocolField p e) Ksplit)).eval z.1) ≠ 0 := by
    unfold protocolEnvelopePolynomial airEnvelopePolynomial
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
    apply mul_ne_zero
    · apply mul_ne_zero
      · rw [Polynomial.map_prod, Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr (by
          intro w hw hzero
          have hsub :
              z.1 ^ d_air -
                  algebraMap (AIRProtocolField p e) Ksplit (w ^ d_air) = 0 := by
            simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, map_pow] using hzero
          exact avoid.h_airQ1 z.1 hz_trace w hw (sub_eq_zero.mp hsub))
      · rw [Polynomial.map_prod, Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr (by
          intro x hx hzero
          have hsub :
              z.1 ^ d_air -
                  algebraMap (AIRProtocolField p e) Ksplit
                    (embedBasePoint (K := AIRProtocolField p e) x) = 0 := by
            simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, map_pow] using hzero
          exact avoid.h_airQ2 z.1 hz_trace x hx (sub_eq_zero.mp hsub))
    · rw [Polynomial.map_prod, Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (by
        intro x hx hzero
        have hsub :
            z.1 -
                algebraMap (AIRProtocolField p e) Ksplit
                  (embedBasePoint (K := AIRProtocolField p e) x) = 0 := by
          simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hzero
        exact avoid.h_airQ3 z.1 hz_trace x hx (sub_eq_zero.mp hsub))
  exact h_eval_ne hroot

/-- The DEEP query set `Q_F` lifted from the protocol field into a splitting field. -/
def liftedProtocolQueries
    (Ksplit : Type*)
    [Semiring Ksplit]
    [DecidableEq Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (Q_F : Finset (AIRProtocolField p e)) :
    Finset Ksplit :=
  Q_F.image (fun z => algebraMap (AIRProtocolField p e) Ksplit z)

/-- Lifting Protocol 3 (IOP for AIR using DEEP-ALI) queries into the protocol
field itself is the identity on query sets. -/
lemma liftedProtocolQueries_self
    (Q_F : Finset (AIRProtocolField p e)) :
    liftedProtocolQueries (p := p) (e := e) (AIRProtocolField p e) Q_F = Q_F := by
  ext z
  simp [liftedProtocolQueries]

/-- Protocol-side assumptions that do not depend on the choice of splitting field.

These are the query-set and characteristic conditions expected from a concrete protocol
instance before any algebraic closure/splitting-field construction is chosen. -/
structure AIRProtocolSideConditions
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p)) where
  /-- The reduced degree must be nonzero in the base field so inverse-DFT division by `d`
      is valid after embedding into the splitting field. -/
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0
  /-- DEEP query bases avoid zero; FFT quotient-component recovery uses nonzero cosets. -/
  h_QF_zero_not_mem : (0 : AIRProtocolField p e) ∉ Q_F
  /-- FRI query targets avoid zero; their chosen `d`-th roots are then nonzero. -/
  h_QD_zero_not_mem : (0 : ZMod p) ∉ Q_D

/-- Algebraic root choices in the selected splitting field.

This separates existence/choice of the primitive FFT root and FRI root bases from the
protocol-side query-set assumptions. -/
structure AIRSplittingRootChoices
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (Q_D : Finset (ZMod p)) where
  /-- Primitive `d`-th root used as FFT support. -/
  ζ : Ksplit
  /-- The primitive-root proof for the AIR reduced degree. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree
  /-- Chosen `d`-th root of each FRI target `x ∈ Q_D`. -/
  friRootBase : Q_D → Ksplit
  /-- Each chosen root satisfies the required power equation. -/
  h_friRootBase_pow :
    ∀ x : Q_D, (friRootBase x) ^ air.reducedDegree =
      algebraMap (ZMod p) Ksplit x.1

/-- Global root provider for a paper-level sampling domain.

This corresponds to the paper's choice of the primitive `d`-th root subgroup
`U` and one `d`-th root for each base-field FRI target. Subset-specific
`AIRSplittingRootChoices` are then obtained by restriction, avoiding auxiliary
equality hypotheses between external root-choice functions and noncomputable
`Classical.choose` roots. -/
structure AIRGlobalRootProvider
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (D : Finset (ZMod p)) where
  /-- Primitive `d`-th root used by all sampled recovery cosets. -/
  ζ : Ksplit
  /-- Primitive-root proof for the AIR reduced degree. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree
  /-- A global choice of `d`-th root for each base-field FRI target. -/
  rootBase : ZMod p → Ksplit
  /-- The root equation on the ambient FRI domain. -/
  h_rootBase_pow :
    ∀ x ∈ D, (rootBase x) ^ air.reducedDegree =
      algebraMap (ZMod p) Ksplit x

/-- Restrict global paper root choices to a sampled FRI query set. -/
def AIRGlobalRootProvider.toSplittingRootChoices
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D Q_D : Finset (ZMod p)}
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_QD_subset_D : Q_D ⊆ D) :
    AIRSplittingRootChoices (p := p) Ksplit air Q_D where
  ζ := provider.ζ
  h_primitive := provider.h_primitive
  friRootBase := fun x => provider.rootBase x.1
  h_friRootBase_pow := by
    intro x
    exact provider.h_rootBase_pow x.1 (h_QD_subset_D x.2)

/-- Geometric separation conditions for recovery cosets.

These are the protocol/sampling obligations that ensure quotient values are recovered away
from the trace domain, equivalently where `Z_H` is nonzero. -/
structure AIRRecoveryCosetAvoidance
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) where
  /-- DEEP recovery cosets avoid the trace domain. -/
  h_deep_coset_not_mem_trace :
    ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
      ∀ (i : Fin air.reducedDegree),
      z * (roots.ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H
  /-- FRI recovery cosets avoid the trace domain. -/
  h_fri_coset_not_mem_trace :
    ∀ x : Q_D, ∀ (i : Fin air.reducedDegree),
      roots.friRootBase x * (roots.ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H

/-- Finite set of recovery-coset bases whose `d`-point FFT coset hits the trace domain.

If a base `b` is outside this set, then every `b * ζ^i` avoids `H`; this is exactly the
geometric condition needed for `Z_H` to be nonzero during quotient recovery. -/
def recoveryCosetTraceBadBases
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) :
    Finset Ksplit :=
  ((Finset.univ : Finset (Fin air.reducedDegree)).product
    (embeddedTraceDomain (K := Ksplit) H)).image
      (fun pair => pair.2 / (roots.ζ ^ (pair.1 : ℕ)))

/-- Generic bad-base set for a fixed recovery support root `ζ`.

This is the support-level version of `recoveryCosetTraceBadBases`; it is useful for
defining concrete query domains before packaging roots into `AIRSplittingRootChoices`. -/
def recoveryCosetTraceBadBasesForRoot
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (ζ : Ksplit) :
    Finset Ksplit :=
  ((Finset.univ : Finset (Fin d)).product
    (embeddedTraceDomain (K := Ksplit) H)).image
      (fun pair => pair.2 / (ζ ^ (pair.1 : ℕ)))

lemma recoveryCosetTraceBadBases_eq_forRoot
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) :
    recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots =
      recoveryCosetTraceBadBasesForRoot
        (p := p) Ksplit air.reducedDegree H roots.ζ := by
  rfl

lemma recoveryCosetTraceBadBases_card_le
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) :
    (recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots).card ≤
      air.reducedDegree * H.card := by
  classical
  have h_trace_card :
      (embeddedTraceDomain (K := Ksplit) H).card ≤ H.card := by
    unfold embeddedTraceDomain
    exact Finset.card_image_le
  calc
    (recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots).card
        ≤ ((Finset.univ : Finset (Fin air.reducedDegree)).product
            (embeddedTraceDomain (K := Ksplit) H)).card := by
          unfold recoveryCosetTraceBadBases
          exact Finset.card_image_le
    _ = (Finset.univ : Finset (Fin air.reducedDegree)).card *
          (embeddedTraceDomain (K := Ksplit) H).card := by
          exact
            Finset.card_product
              (Finset.univ : Finset (Fin air.reducedDegree))
              (embeddedTraceDomain (K := Ksplit) H)
    _ ≤ air.reducedDegree * H.card := by
          simpa using Nat.mul_le_mul_left air.reducedDegree h_trace_card

lemma recoveryCosetTraceBadBasesForRoot_card_le
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (ζ : Ksplit) :
    (recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ).card ≤
      d * H.card := by
  classical
  have h_trace_card :
      (embeddedTraceDomain (K := Ksplit) H).card ≤ H.card := by
    unfold embeddedTraceDomain
    exact Finset.card_image_le
  calc
    (recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ).card
        ≤ ((Finset.univ : Finset (Fin d)).product
            (embeddedTraceDomain (K := Ksplit) H)).card := by
          unfold recoveryCosetTraceBadBasesForRoot
          exact Finset.card_image_le
    _ = (Finset.univ : Finset (Fin d)).card *
          (embeddedTraceDomain (K := Ksplit) H).card := by
          exact
            Finset.card_product
              (Finset.univ : Finset (Fin d))
              (embeddedTraceDomain (K := Ksplit) H)
    _ ≤ d * H.card := by
          simpa using Nat.mul_le_mul_left d h_trace_card

/-- Base-field FRI targets embedded into the protocol extension field. -/
def embeddedFRITargetSet
    (D : Finset (ZMod p)) :
    Finset (AIRProtocolField p e) :=
  D.image (embedBasePoint (K := AIRProtocolField p e))

/-- The paper's polynomial `v_D(X^d)` over the protocol field.

In Lemma 3 (Quotient components), the analysis chooses an extension field `K`
over which this polynomial splits. Such a field contains the `d`-th roots needed
for FRI targets, and, together with a primitive `d`-th root, supports the
cosets used by the quotient-component FFT reconstruction. -/
def protocolVDPowerPolynomial
    (d : ℕ)
    (D : Finset (ZMod p)) :
    Polynomial (AIRProtocolField p e) :=
  (vanishingPoly (embeddedFRITargetSet (p := p) (e := e) D)).comp (Polynomial.X ^ d)

/-- Typed record for the paper's finite extension where `v_D(X^d)` splits.

This corresponds to the paper's construction of `K`: first make `v_D(X^d)`
split, then choose roots of unity and root bases in that field. The Layer 2
theorem path consumes `AIRSplittingFieldSetup` plus `AIRGlobalRootProvider`;
`protocolEnvelopeRootSetSetup` turns such a `Ksplit` into the envelope-root
`Qbar` setup used downstream. -/
structure AIRVDPowerSplittingFieldSetup
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (D : Finset (ZMod p)) where
  h_vD_power_splits :
    ((protocolVDPowerPolynomial (p := p) (e := e) d D).map
      (algebraMap (AIRProtocolField p e) Ksplit)).Splits

/-- Paper field package for Lemma 3 (Quotient components).

This is the paper-faithful abstraction for the finite extension field `K` used
in Protocol 3 (IOP for AIR using DEEP-ALI): `v_D(X^d)` splits in `K`, the
reduced degree is positive, and `K` contains the primitive `d`-th root `ζ`
used for quotient-component FFT recovery. This deliberately packages the
abstract field conditions from the paper rather than choosing concrete
production parameters. -/
structure AIRPaperFieldSetup
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (D : Finset (ZMod p)) where
  /-- The paper's polynomial `v_D(X^d)` splits in the selected finite field `K`. -/
  h_vD_power_splits :
    ((protocolVDPowerPolynomial (p := p) (e := e) air.reducedDegree D).map
      (algebraMap (AIRProtocolField p e) Ksplit)).Splits
  /-- The reduced degree `d` is positive. -/
  h_degree_pos : 0 < air.reducedDegree
  /-- Primitive `d`-th root used to form the quotient-recovery subgroup `U = {ζ^i}`. -/
  ζ : Ksplit
  /-- The chosen `ζ` is primitive of order `d`. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree

/-- Forget the paper field package down to the `v_D(X^d)` splitting setup. -/
theorem AIRPaperFieldSetup.toVDPowerSplittingFieldSetup
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D) :
    AIRVDPowerSplittingFieldSetup
      (p := p) (e := e) Ksplit air.reducedDegree D where
  h_vD_power_splits := fieldSetup.h_vD_power_splits

/-- Polynomial composition preserves divisibility.

This small algebra bridge is used below to pass from the linear factors of
`v_D(X)` to the `X^d - x` factors of the paper's `v_D(X^d)`. -/
lemma polynomial_comp_dvd_comp
    {F : Type*}
    [CommSemiring F]
    {f g q : Polynomial F}
    (h : f ∣ g) :
    f.comp q ∣ g.comp q := by
  rcases h with ⟨r, rfl⟩
  exact ⟨r.comp q, by rw [Polynomial.mul_comp]⟩

/-- The paper's `X^d - x` factor divides `v_D(X^d)` whenever `x ∈ D`. -/
lemma X_pow_sub_C_dvd_protocolVDPowerPolynomial_of_mem
    {d : ℕ}
    {D : Finset (ZMod p)}
    {x : ZMod p}
    (hx : x ∈ D) :
    (Polynomial.X ^ d -
        Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x)) ∣
      protocolVDPowerPolynomial (p := p) (e := e) d D := by
  classical
  have hx_embed :
      embedBasePoint (K := AIRProtocolField p e) x ∈
        embeddedFRITargetSet (p := p) (e := e) D := by
    unfold embeddedFRITargetSet
    exact Finset.mem_image_of_mem _ hx
  have h_linear :
      (Polynomial.X - Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x)) ∣
        vanishingPoly (embeddedFRITargetSet (p := p) (e := e) D) :=
    vanishingPoly.X_sub_C_dvd hx_embed
  have h_comp :=
    polynomial_comp_dvd_comp
      (q := (Polynomial.X : Polynomial (AIRProtocolField p e)) ^ d)
      h_linear
  simpa [protocolVDPowerPolynomial] using h_comp

/-- `v_D(X^d)` is monic when `d > 0`. -/
lemma protocolVDPowerPolynomial_monic
    {d : ℕ}
    (h_d_pos : 0 < d)
    (D : Finset (ZMod p)) :
    (protocolVDPowerPolynomial (p := p) (e := e) d D).Monic := by
  unfold protocolVDPowerPolynomial
  exact
    (vanishingPoly.monic (S := embeddedFRITargetSet (p := p) (e := e) D)).comp
      (Polynomial.monic_X_pow d)
      (by simpa [Polynomial.natDegree_X_pow] using Nat.ne_of_gt h_d_pos)

/-- `v_D(X^d)` is nonzero when `d > 0`. -/
lemma protocolVDPowerPolynomial_ne_zero
    {d : ℕ}
    (h_d_pos : 0 < d)
    (D : Finset (ZMod p)) :
    protocolVDPowerPolynomial (p := p) (e := e) d D ≠ 0 :=
  (protocolVDPowerPolynomial_monic (p := p) (e := e) h_d_pos D).ne_zero

/-- If `v_D(X^d)` splits over `Ksplit`, then every `x ∈ D` has a chosen
`d`-th root in `Ksplit`.

This is the direct formal version of the paper's use of the splitting field of
`v_D(X^d)` in Lemma 3 (Quotient components). -/
lemma AIRVDPowerSplittingFieldSetup.exists_rootBase
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {d : ℕ}
    {D : Finset (ZMod p)}
    (setup : AIRVDPowerSplittingFieldSetup (p := p) (e := e) Ksplit d D)
    (h_d_pos : 0 < d)
    (x : D) :
    ∃ y : Ksplit,
      y ^ d =
        algebraMap (AIRProtocolField p e) Ksplit
          (embedBasePoint (K := AIRProtocolField p e) x.1) := by
  classical
  let P := protocolVDPowerPolynomial (p := p) (e := e) d D
  let factor : Polynomial (AIRProtocolField p e) :=
    Polynomial.X ^ d -
      Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x.1)
  have h_factor_dvd_P : factor ∣ P := by
    simpa [factor, P] using
      X_pow_sub_C_dvd_protocolVDPowerPolynomial_of_mem
        (p := p) (e := e) (d := d) (D := D) x.2
  have hP_ne : P ≠ 0 := by
    simpa [P] using
      protocolVDPowerPolynomial_ne_zero (p := p) (e := e) h_d_pos D
  have hfactor_splits :
      (factor.map (algebraMap (AIRProtocolField p e) Ksplit)).Splits := by
    refine Polynomial.Splits.of_dvd setup.h_vD_power_splits ?_ ?_
    · exact (Polynomial.map_ne_zero_iff
        (algebraMap (AIRProtocolField p e) Ksplit).injective).mpr hP_ne
    · exact Polynomial.map_dvd (algebraMap (AIRProtocolField p e) Ksplit) h_factor_dvd_P
  have hfactor_degree_ne : factor.degree ≠ 0 := by
    change (Polynomial.X ^ d -
      Polynomial.C (embedBasePoint (K := AIRProtocolField p e) x.1)).degree ≠ 0
    rw [Polynomial.degree_X_pow_sub_C h_d_pos]
    exact_mod_cast (Nat.ne_of_gt h_d_pos)
  have hy := Polynomial.eval_rootOfSplits hfactor_splits (by
    simpa using hfactor_degree_ne)
  refine ⟨Polynomial.rootOfSplits hfactor_splits (by
    simpa using hfactor_degree_ne), ?_⟩
  rw [← sub_eq_zero]
  simpa [factor] using hy

/-- Noncomputable root-base function supplied by a splitting field of `v_D(X^d)`.

Outside `D` the function is arbitrary; downstream root equations only use points
known to lie in the ambient FRI target domain. -/
noncomputable def AIRVDPowerSplittingFieldSetup.rootBase
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {d : ℕ}
    {D : Finset (ZMod p)}
    (setup : AIRVDPowerSplittingFieldSetup (p := p) (e := e) Ksplit d D)
    (h_d_pos : 0 < d) :
    ZMod p → Ksplit :=
  fun x =>
    if hx : x ∈ D then
      Classical.choose
        (setup.exists_rootBase (p := p) (e := e) h_d_pos ⟨x, hx⟩)
    else
      0

lemma AIRVDPowerSplittingFieldSetup.rootBase_pow
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {d : ℕ}
    {D : Finset (ZMod p)}
    (setup : AIRVDPowerSplittingFieldSetup (p := p) (e := e) Ksplit d D)
    (h_d_pos : 0 < d)
    {x : ZMod p}
    (hx : x ∈ D) :
    (setup.rootBase (p := p) (e := e) h_d_pos x) ^ d =
      algebraMap (AIRProtocolField p e) Ksplit
        (embedBasePoint (K := AIRProtocolField p e) x) := by
  unfold AIRVDPowerSplittingFieldSetup.rootBase
  rw [dite_eq_left hx]
  exact Classical.choose_spec
    (setup.exists_rootBase (p := p) (e := e) h_d_pos ⟨x, hx⟩)

/-- A splitting field of `v_D(X^d)`, together with a primitive `d`-th root,
supplies the paper's global root provider.

The primitive root is still a separate input: the paper chooses the FFT support
`U = {ζ^i}` in the same field, while splitting `v_D(X^d)` supplies the FRI
root bases. -/
noncomputable def AIRGlobalRootProvider.ofVDPowerSplittingField
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (setup :
      AIRVDPowerSplittingFieldSetup
        (p := p) (e := e) Ksplit air.reducedDegree D)
    (h_d_pos : 0 < air.reducedDegree)
    (ζ : Ksplit)
    (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) :
    AIRGlobalRootProvider (p := p) Ksplit air D where
  ζ := ζ
  h_primitive := h_primitive
  rootBase := setup.rootBase (p := p) (e := e) h_d_pos
  h_rootBase_pow := by
    intro x hx
    calc
      (setup.rootBase (p := p) (e := e) h_d_pos x) ^ air.reducedDegree
          = algebraMap (AIRProtocolField p e) Ksplit
              (embedBasePoint (K := AIRProtocolField p e) x) := by
              exact setup.rootBase_pow (p := p) (e := e) h_d_pos hx
      _ = algebraMap (ZMod p) Ksplit x := by
              rw [embedBasePoint]
              exact (IsScalarTower.algebraMap_apply (ZMod p)
                (AIRProtocolField p e) Ksplit x).symm

/-- The paper field package directly supplies the global root provider. -/
noncomputable def AIRPaperFieldSetup.toGlobalRootProvider
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D) :
    AIRGlobalRootProvider (p := p) Ksplit air D :=
  AIRGlobalRootProvider.ofVDPowerSplittingField
    (p := p) (e := e)
    (air := air) (D := D)
    fieldSetup.toVDPowerSplittingFieldSetup
    fieldSetup.h_degree_pos
    fieldSetup.ζ
    fieldSetup.h_primitive

/-- Paper-style excluded preimage `\bar D = {z ∈ F : z^d ∈ D}` inside the protocol field. -/
def airDthRootPreimageInProtocolField
    (d : ℕ)
    (D : Finset (ZMod p)) :
    Finset (AIRProtocolField p e) :=
  (Finset.univ : Finset (AIRProtocolField p e)).filter
    (fun z => z ^ d ∈ embeddedFRITargetSet (p := p) (e := e) D)

/-- Paper-style DEEP sampling domain.

This formalizes the paper's `F \ (\bar D ∪ H)` condition, with the additional finite
bad-base exclusion needed by the quotient-component recovery proof. -/
def airDeepQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit) :
    Finset (AIRProtocolField p e) :=
  (Finset.univ : Finset (AIRProtocolField p e)).filter
    (fun z =>
      z ≠ 0 ∧
      z ∉ embeddedTraceDomain (K := AIRProtocolField p e) H ∧
      z ∉ airDthRootPreimageInProtocolField (p := p) (e := e) d D ∧
      algebraMap (AIRProtocolField p e) Ksplit z ∉
        recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ)

/-- Paper-style FRI sampling domain with the quotient-recovery bad-base exclusion. -/
def airFRIQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    Finset (ZMod p) :=
  D.filter
    (fun x =>
      x ≠ 0 ∧
      rootBase x ∉ recoveryCosetTraceBadBasesForRoot (p := p) Ksplit d H ζ)

lemma airFRIQueryDomain_subset_baseDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase ⊆ D := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

/-- Full paper-safe DEEP query domain.

This combines the recovery-coset safety conditions needed for quotient
reconstruction with the envelope safety conditions needed for the `Qbar`
measure certificate. -/
def airDeepFullQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit) :
    Finset (AIRProtocolField p e) :=
  airDeepQueryDomain (p := p) (e := e) Ksplit d H D ζ ∩
    airDeepEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d

/-- Full paper-safe FRI query domain.

This combines recovery-coset safety and envelope safety for in-domain quotient
targets. -/
def airFRIFullQueryDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    Finset (ZMod p) :=
  airFRIQueryDomain (p := p) Ksplit d H D ζ rootBase ∩
    airFRIEnvelopeQueryDomain (p := p) (e := e) Ksplit H g d

lemma airFRIFullQueryDomain_subset_baseDomain
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (d : ℕ)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (ζ : Ksplit)
    (rootBase : ZMod p → Ksplit) :
    airFRIFullQueryDomain (p := p) (e := e) Ksplit d H D g ζ rootBase ⊆ D := by
  intro x hx
  exact airFRIQueryDomain_subset_baseDomain
    (p := p) Ksplit d H D ζ rootBase (Finset.mem_inter.mp hx).1

/-- Build finite envelope trace exclusions from query sets contained in the full
paper-safe domains. -/
theorem AIREnvelopeTraceExclusion.ofFullQueryDomains
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {d_air : ℕ}
    {ζ : Ksplit}
    {rootBase : ZMod p → Ksplit}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    (h_QF_subset :
      Q_F ⊆ airDeepFullQueryDomain (p := p) (e := e) Ksplit d_air H D g ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIFullQueryDomain (p := p) (e := e) Ksplit d_air H D g ζ rootBase) :
    AIREnvelopeTraceExclusion (p := p) (e := e) Ksplit H g d_air Q_F Q_D :=
  AIREnvelopeTraceExclusion.ofEnvelopeQueryDomains
    (p := p) (e := e)
    (by
      intro z hz
      exact (Finset.mem_inter.mp (h_QF_subset hz)).2)
    (by
      intro x hx
      exact (Finset.mem_inter.mp (h_QD_subset hx)).2)

lemma coset_avoids_trace_of_not_mem_recoveryCosetTraceBadBases
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {Q_D : Finset (ZMod p)}
    {roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D}
    {base : Ksplit}
    (hbase :
      base ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots)
    (i : Fin air.reducedDegree) :
    base * (roots.ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H := by
  intro h_trace
  have h_d_pos : 0 < air.reducedDegree :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hζ_ne : roots.ζ ^ (i : ℕ) ≠ 0 :=
    pow_ne_zero _ (roots.h_primitive.ne_zero (Nat.ne_of_gt h_d_pos))
  apply hbase
  unfold recoveryCosetTraceBadBases
  refine Finset.mem_image.mpr ?_
  refine ⟨(i, base * (roots.ζ ^ (i : ℕ))), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ i, h_trace⟩
  · simp only
    exact mul_div_cancel_right₀ base hζ_ne

/-- Build trace-domain avoidance from finite bad-base exclusion.

Lifted DEEP query bases and chosen FRI root bases must avoid
`recoveryCosetTraceBadBases`. The quantified recovery-coset avoidance then follows. -/
theorem AIRRecoveryCosetAvoidance.ofBadBaseExclusion
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (h_deep_bad_exclusion :
      ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
        z ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots)
    (h_fri_bad_exclusion :
      ∀ x : Q_D,
        roots.friRootBase x ∉
          recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots) :
    AIRRecoveryCosetAvoidance (p := p) (e := e) Ksplit air H Q_F Q_D roots where
  h_deep_coset_not_mem_trace := by
    intro z hz i
    exact coset_avoids_trace_of_not_mem_recoveryCosetTraceBadBases
      (p := p) (Ksplit := Ksplit) (air := air) (H := H) (Q_D := Q_D)
      (roots := roots) (base := z) (h_deep_bad_exclusion z hz) i
  h_fri_coset_not_mem_trace := by
    intro x i
    exact coset_avoids_trace_of_not_mem_recoveryCosetTraceBadBases
      (p := p) (Ksplit := Ksplit) (air := air) (H := H) (Q_D := Q_D)
      (roots := roots) (base := roots.friRootBase x) (h_fri_bad_exclusion x) i

/-- Query-set side conditions supplied by a concrete sampler.

This is the protocol-instantiation contract after the algebraic reconstruction work:
cardinality bookkeeping, zero avoidance, and finite bad-base exclusion. From this single
object we derive both `AIRProtocolSideConditions` and `AIRRecoveryCosetAvoidance`. -/
structure AIRQuerySamplingConditions
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D) where
  h_nF : Q_F.card ≤ n_F
  h_nD : Q_D.card ≤ n_D
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0
  h_QF_zero_not_mem : (0 : AIRProtocolField p e) ∉ Q_F
  h_QD_zero_not_mem : (0 : ZMod p) ∉ Q_D
  h_deep_bad_exclusion :
    ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
      z ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots
  h_fri_bad_exclusion :
    ∀ x : Q_D,
      roots.friRootBase x ∉ recoveryCosetTraceBadBases (p := p) Ksplit air H Q_D roots

theorem AIRQuerySamplingConditions.toProtocolSideConditions
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D}
    (sampling :
      AIRQuerySamplingConditions
        (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots) :
    AIRProtocolSideConditions (p := p) (e := e) Ksplit air Q_F Q_D where
  h_degree_base_nonzero := sampling.h_degree_base_nonzero
  h_QF_zero_not_mem := sampling.h_QF_zero_not_mem
  h_QD_zero_not_mem := sampling.h_QD_zero_not_mem

theorem AIRQuerySamplingConditions.toRecoveryCosetAvoidance
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D}
    (sampling :
      AIRQuerySamplingConditions
        (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots) :
    AIRRecoveryCosetAvoidance (p := p) (e := e) Ksplit air H Q_F Q_D roots :=
  AIRRecoveryCosetAvoidance.ofBadBaseExclusion
    (p := p) (e := e) (Ksplit := Ksplit) air H Q_F Q_D roots
    sampling.h_deep_bad_exclusion
    sampling.h_fri_bad_exclusion

/-- Build the concrete sampling contract from paper-style query domains.

The sampler supplies concrete `Q_F ⊆ F \ (\bar D ∪ H ∪ bad)` and
`Q_D ⊆ D \ bad`. The FRI root-base function may be global; it only has to agree with
the packaged root choices on the selected `Q_D`. -/
theorem AIRQuerySamplingConditions.ofPaperQueryDomains
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (rootBase : ZMod p → Ksplit)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_rootBase_eq : ∀ x : Q_D, roots.friRootBase x = rootBase x.1)
    (h_QF_subset :
      Q_F ⊆ airDeepQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D roots.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIQueryDomain
        (p := p) Ksplit air.reducedDegree H D roots.ζ rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots where
  h_nF := h_nF
  h_nD := h_nD
  h_degree_base_nonzero := h_degree_base_nonzero
  h_QF_zero_not_mem := by
    intro h_zero_mem
    have h_allowed := h_QF_subset h_zero_mem
    have h_nonzero :=
      (Finset.mem_filter.mp h_allowed).2.1
    exact h_nonzero rfl
  h_QD_zero_not_mem := by
    intro h_zero_mem
    have h_allowed := h_QD_subset h_zero_mem
    have h_nonzero :=
      (Finset.mem_filter.mp h_allowed).2.1
    exact h_nonzero rfl
  h_deep_bad_exclusion := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    have h_allowed := h_QF_subset hz0
    exact (Finset.mem_filter.mp h_allowed).2.2.2.2
  h_fri_bad_exclusion := by
    intro x
    have h_allowed := h_QD_subset x.2
    have h_root_bad :
        rootBase x.1 ∉
          recoveryCosetTraceBadBasesForRoot
            (p := p) Ksplit air.reducedDegree H roots.ζ :=
      (Finset.mem_filter.mp h_allowed).2.2
    rw [h_rootBase_eq x]
    exact h_root_bad

/-- Build the concrete sampling contract from the full paper-safe query domains.

The full domains combine the existing recovery-coset restrictions with the
envelope-safe restrictions required by the `Qbar` measure certificate. -/
theorem AIRQuerySamplingConditions.ofPaperFullQueryDomains
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (rootBase : ZMod p → Ksplit)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_rootBase_eq : ∀ x : Q_D, roots.friRootBase x = rootBase x.1)
    (h_QF_subset :
      Q_F ⊆ airDeepFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g roots.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g roots.ζ rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D roots :=
  AIRQuerySamplingConditions.ofPaperQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D Q_F Q_D n_F n_D roots rootBase
    h_nF h_nD h_degree_base_nonzero h_rootBase_eq
    (by
      intro z hz
      exact (Finset.mem_inter.mp (h_QF_subset hz)).1)
    (by
      intro x hx
      exact (Finset.mem_inter.mp (h_QD_subset hx)).1)

/-- Paper-style query-domain constructor using a global root provider.

This is the paper-facing version of `ofPaperQueryDomains`: the sampler and the
semantic reconstruction environment use the same abstractly supplied root data,
so no equality bridge to a separately chosen root package is needed. -/
theorem AIRQuerySamplingConditions.ofPaperQueryDomainsProvider
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_QF_subset :
      Q_F ⊆ airDeepQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D provider.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIQueryDomain
        (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D
      (provider.toSplittingRootChoices
        (p := p)
        (by
          intro x hx
          exact airFRIQueryDomain_subset_baseDomain
            (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase
            (h_QD_subset hx))) :=
  AIRQuerySamplingConditions.ofPaperQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D Q_F Q_D n_F n_D
    (provider.toSplittingRootChoices
      (p := p)
      (by
        intro x hx
        exact airFRIQueryDomain_subset_baseDomain
          (p := p) Ksplit air.reducedDegree H D provider.ζ provider.rootBase
          (h_QD_subset hx)))
    provider.rootBase
    h_nF h_nD h_degree_base_nonzero
    (by intro x; rfl)
    h_QF_subset h_QD_subset

/-- Full paper-safe query-domain constructor using a global root provider. -/
theorem AIRQuerySamplingConditions.ofPaperFullQueryDomainsProvider
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (provider : AIRGlobalRootProvider (p := p) Ksplit air D)
    (h_nF : Q_F.card ≤ n_F)
    (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0)
    (h_QF_subset :
      Q_F ⊆ airDeepFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ)
    (h_QD_subset :
      Q_D ⊆ airFRIFullQueryDomain
        (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D
      (provider.toSplittingRootChoices
        (p := p)
        (by
          intro x hx
          exact airFRIFullQueryDomain_subset_baseDomain
            (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
            (h_QD_subset hx))) :=
  AIRQuerySamplingConditions.ofPaperFullQueryDomains
    (p := p) (e := e) (Ksplit := Ksplit) air H D g Q_F Q_D n_F n_D
    (provider.toSplittingRootChoices
      (p := p)
      (by
        intro x hx
        exact airFRIFullQueryDomain_subset_baseDomain
          (p := p) (e := e) Ksplit air.reducedDegree H D g provider.ζ provider.rootBase
          (h_QD_subset hx)))
    provider.rootBase
    h_nF h_nD h_degree_base_nonzero
    (by intro x; rfl)
    h_QF_subset h_QD_subset

/-- Paper query-set package for Lemma 3 (Quotient components).

This is the paper-faithful abstraction for query selection in Protocol 3 (IOP for AIR using DEEP-ALI).
It does not commit to an executable sampler. Instead it records that the
abstract query sets have the requested cardinality bounds and lie in the
paper-safe domains determined by the field package `AIRPaperFieldSetup`. -/
structure AIRPaperQuerySetSetup
    {M C : ℕ}
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (D : Finset (ZMod p))
    (g : ZMod p)
    (fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ) where
  /-- DEEP query cardinality bound. -/
  h_nF : Q_F.card ≤ n_F
  /-- FRI query cardinality bound. -/
  h_nD : Q_D.card ≤ n_D
  /-- The reduced degree is nonzero in the base field; needed for inverse FFT. -/
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0
  /-- FRI query targets are selected from the paper's base domain `D`. -/
  h_QD_subset_D : Q_D ⊆ D
  /-- DEEP queries lie in the full paper-safe domain. -/
  h_QF_subset_safe :
    Q_F ⊆ airDeepFullQueryDomain
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
  /-- FRI queries lie in the full paper-safe domain. -/
  h_QD_subset_safe :
    Q_D ⊆ airFRIFullQueryDomain
      (p := p) (e := e) Ksplit air.reducedDegree H D g fieldSetup.ζ
        (fieldSetup.toGlobalRootProvider (p := p) (e := e)).rootBase

/-- The paper query-set package implies the existing sampling-condition
interface used by the reconstruction machinery. -/
theorem AIRPaperQuerySetSetup.toSamplingConditions
    {M C : ℕ}
    {Ksplit : Type*}
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {D : Finset (ZMod p)}
    {g : ZMod p}
    {fieldSetup : AIRPaperFieldSetup (p := p) (e := e) Ksplit air D}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    (querySetup :
      AIRPaperQuerySetSetup
        (p := p) (e := e) Ksplit air H D g fieldSetup Q_F Q_D n_F n_D) :
    AIRQuerySamplingConditions
      (p := p) (e := e) Ksplit air H Q_F Q_D n_F n_D
      ((fieldSetup.toGlobalRootProvider (p := p) (e := e)).toSplittingRootChoices
        (p := p) querySetup.h_QD_subset_D) :=
  AIRQuerySamplingConditions.ofPaperFullQueryDomainsProvider
    (p := p) (e := e)
    (Ksplit := Ksplit)
    air H D g Q_F Q_D n_F n_D
    (fieldSetup.toGlobalRootProvider (p := p) (e := e))
    querySetup.h_nF
    querySetup.h_nD
    querySetup.h_degree_base_nonzero
    querySetup.h_QF_subset_safe
    querySetup.h_QD_subset_safe

-- ================================================================================
-- Splitting-field environment for witness and quotient reconstruction
-- ================================================================================

/-- The splitting-field environment for full AIR Layer 2 transcript determination.

This structure extends `AIRSplittingFieldSetup` with the remaining non-envelope data needed
to instantiate the three blocker interfaces:
- `AIRPrimitiveRootFFTEnvironment`
- `AIRFRIRootBaseEnvironment`
- `AIRLayerTwoQbarCompatibility`

It serves as the concrete handoff target for the paper's actual splitting-field
construction. Qbar membership is now derived from the envelope polynomial factors; the
mathematical obligations that remain as fields are root choices, reduced-degree
nonzeroness in the base field, zero-avoidance for query sets, and trace-domain avoidance
for the recovery cosets.

The algebra tower is: ZMod p → AIRProtocolField p e → Ksplit -/
structure AIRLayerTwoSplittingFieldEnvironment
    (M C : ℕ)
    (Ksplit : Type*)
    [Field Ksplit]
    [DecidableEq Ksplit]
    [Algebra (ZMod p) Ksplit]
    [Algebra (AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit]
    (air : AIRConstraintSystem p Ksplit M C)
    (H : Finset (ZMod p))
    (g : ZMod p)
    (Q_F : Finset (AIRProtocolField p e))
    (Q_D : Finset (ZMod p))
    (n_F n_D : ℕ)
    (h_d_pos : 0 < air.reducedDegree) where
  /-- The base splitting field setup with Qbar and envelope root facts.
      Note: We use Ksplit from the type parameters to ensure typeclass coherence. -/
  splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
    g air.reducedDegree Q_F Q_D n_F n_D

  /-- The primitive d-th root of unity in Ksplit powering the FFT. -/
  ζ : Ksplit

  /-- ζ is primitive for the AIR reduced degree. -/
  h_primitive : IsPrimitiveRoot ζ air.reducedDegree

  /-- The reduced degree is nonzero in the base field, hence in Ksplit.
      This is the characteristic-side condition needed for inverse-DFT. -/
  h_degree_base_nonzero : (air.reducedDegree : ZMod p) ≠ 0

  /-- The original DEEP query set avoids zero before lifting to Ksplit.
      Lifted nonzeroness is derived from injectivity of the field embedding. -/
  h_QF_zero_not_mem : (0 : AIRProtocolField p e) ∉ Q_F

  /-- For each x ∈ Q_D, a chosen d-th root of embed(x) in Ksplit.
      These are the coset bases for FRI (in-domain) quotient reconstruction. -/
  friRootBase : Q_D → Ksplit

  /-- Each friRootBase satisfies the d-th power equation. -/
  h_friRootBase_pow :
    ∀ x : Q_D, (friRootBase x) ^ air.reducedDegree =
      algebraMap (ZMod p) Ksplit x.1

  /-- The FRI target set avoids zero before embedding into Ksplit.
      Root-base nonzeroness is derived from this and `h_friRootBase_pow`. -/
  h_QD_zero_not_mem : (0 : ZMod p) ∉ Q_D

  /-- DEEP recovery cosets avoid the embedded trace domain.
      This implies `Z_H` is nonzero where quotient values are recovered. -/
  h_deep_coset_not_mem_trace :
    ∀ z ∈ liftedProtocolQueries (p := p) (e := e) Ksplit Q_F,
      ∀ (i : Fin air.reducedDegree),
      z * (ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H

  /-- FRI recovery cosets avoid the embedded trace domain.
      This implies `Z_H` is nonzero where quotient values are recovered. -/
  h_fri_coset_not_mem_trace :
    ∀ x : Q_D, ∀ (i : Fin air.reducedDegree),
      friRootBase x * (ζ ^ (i : ℕ)) ∉ embeddedTraceDomain (K := Ksplit) H

/-- Assemble the splitting-field environment from the smaller obligation packages.

This constructor assembles the quantified paper-side obligation packages:
field-independent protocol side conditions, required roots in the splitting
field, recovery-coset trace avoidance, and the envelope-root setup. -/
def AIRLayerTwoSplittingFieldEnvironment.ofComponents
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (splitting : AIRSplittingFieldSetup (p := p) (e := e) Ksplit
      g air.reducedDegree Q_F Q_D n_F n_D)
    (side : AIRProtocolSideConditions (p := p) (e := e) Ksplit air Q_F Q_D)
    (roots : AIRSplittingRootChoices (p := p) Ksplit air Q_D)
    (avoidance : AIRRecoveryCosetAvoidance (p := p) (e := e) Ksplit air H Q_F Q_D roots) :
    AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos where
  splitting := splitting
  ζ := roots.ζ
  h_primitive := roots.h_primitive
  h_degree_base_nonzero := side.h_degree_base_nonzero
  h_QF_zero_not_mem := side.h_QF_zero_not_mem
  friRootBase := roots.friRootBase
  h_friRootBase_pow := roots.h_friRootBase_pow
  h_QD_zero_not_mem := side.h_QD_zero_not_mem
  h_deep_coset_not_mem_trace := avoidance.h_deep_coset_not_mem_trace
  h_fri_coset_not_mem_trace := avoidance.h_fri_coset_not_mem_trace

/-- Construct `AIRPrimitiveRootFFTEnvironment` from the splitting-field environment.

The primitive root comes directly from the environment. Degree nonzeroness is lifted from
the base-field condition `h_degree_base_nonzero`.
The lifted query nonzeroness is derived from `h_QF_zero_not_mem` and injectivity of the
field embedding. -/
def AIRLayerTwoSplittingFieldEnvironment.toPrimitiveRootFFTEnvironment
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRPrimitiveRootFFTEnvironment (K := Ksplit) air
      (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) where
  ζ := env.ζ
  h_primitive := env.h_primitive
  h_degree_nonzero := by
    intro h_zero
    have h_map_zero :
        (algebraMap (ZMod p) Ksplit) (air.reducedDegree : ZMod p) =
          (algebraMap (ZMod p) Ksplit) 0 := by
      simpa using h_zero
    exact env.h_degree_base_nonzero ((algebraMap (ZMod p) Ksplit).injective h_map_zero)
  h_query_nonzero := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    intro h_zero
    have h_map_zero :
        (algebraMap (AIRProtocolField p e) Ksplit) z0 =
          (algebraMap (AIRProtocolField p e) Ksplit) 0 := by
      simpa using h_zero
    have h_z0_zero : z0 = 0 :=
      (algebraMap (AIRProtocolField p e) Ksplit).injective h_map_zero
    exact env.h_QF_zero_not_mem (by simpa [h_z0_zero] using hz0)

/-- Construct `AIRFRIRootBaseEnvironment` from the splitting-field environment.

The root bases and power equations come from `friRootBase` and `h_friRootBase_pow`.
Root-base nonzeroness is derived from `h_QD_zero_not_mem`. -/
def AIRLayerTwoSplittingFieldEnvironment.toFRIRootBaseEnvironment
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRFRIRootBaseEnvironment (K := Ksplit) air Q_D where
  rootBase := env.friRootBase
  h_root_pow := env.h_friRootBase_pow
  h_root_nonzero := by
    intro x
    exact rootBase_nonzero_of_pow_eq_nonzero
      (K := Ksplit)
      (Nat.ne_of_gt h_d_pos)
      (env.h_friRootBase_pow x)
      (by
        intro h_zero
        have h_map_zero :
            (algebraMap (ZMod p) Ksplit) x.1 =
              (algebraMap (ZMod p) Ksplit) 0 := by
          simpa using h_zero
        have h_x_zero : x.1 = 0 := (algebraMap (ZMod p) Ksplit).injective h_map_zero
        exact env.h_QD_zero_not_mem (by simpa [h_x_zero] using x.2))

/-- Construct `AIRLayerTwoQbarCompatibility` from the splitting-field environment.

This derives all Qbar membership facts from the envelope polynomial factors in
`AIRSplittingFieldSetup`, and derives `Z_H` nonvanishing from the trace-domain avoidance
facts supplied by the splitting-field environment.

The primitive-root support for coset indexing is `U = {ζ^i | i : Fin d}`. -/
def AIRLayerTwoSplittingFieldEnvironment.toQbarCompatibility
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRLayerTwoQbarCompatibility
      (K := Ksplit)
      air H g (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D
      (AIRLayerTwoSplittingFieldEnvironment.toPrimitiveRootFFTEnvironment env).toFFTInterface
      (AIRLayerTwoSplittingFieldEnvironment.toFRIRootBaseEnvironment env) where
  Qbar := env.splitting.Qbar
  h_deep_query_mem := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_QF_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by simp)
  h_deep_shifted_query_mem := by
    intro z hz
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_gz_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by
        unfold embedBasePoint
        rw [IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit g]
        simp)
  h_deep_coset_mem := by
    intro z hz u
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_QF_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by simp [mul_pow, hζ_pow])
  h_deep_shifted_coset_mem := by
    intro z hz u
    unfold liftedProtocolQueries at hz
    rcases Finset.mem_image.mp hz with ⟨z0, hz0, rfl⟩
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ1_pow_eq
      (mem_gz_airQ1 (p := p) (e := e) g Q_F z0 hz0)
      (by
        unfold embedBasePoint
        rw [IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit g]
        simp [mul_pow, hζ_pow, mul_assoc, mul_comm])
  h_deep_vanishing_ne_zero := by
    intro z hz u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    intro h_zero
    exact env.h_deep_coset_not_mem_trace z hz i
      (vanishingPoly.eval_eq_zero_iff_mem.mp h_zero)
  h_fri_query_mem := by
    intro x
    simpa [airQ3, embedBasePoint,
      ← IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit x.1] using
      env.splitting.mem_Qbar_of_airQ3_eq (x := x.1) x.2
  h_fri_coset_mem := by
    intro x u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ2_pow_eq
      (Finset.mem_union_left _ x.2)
      (by
        change (env.friRootBase x * env.ζ ^ (i : ℕ)) ^ air.reducedDegree =
          algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) x.1)
        rw [mul_pow, hζ_pow, env.h_friRootBase_pow x, mul_one, embedBasePoint]
        exact IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit x.1)
  h_fri_shifted_coset_mem := by
    intro x u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    have hx_shift : (g ^ air.reducedDegree) * x.1 ∈ airQ2 g air.reducedDegree Q_D := by
      unfold airQ2
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.2)
    have hζ_pow : (env.ζ ^ (i : ℕ)) ^ air.reducedDegree = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, env.h_primitive.pow_eq_one, one_pow]
    exact env.splitting.mem_Qbar_of_airQ2_pow_eq hx_shift
      (by
        change (algebraMap (ZMod p) Ksplit g * (env.friRootBase x * env.ζ ^ (i : ℕ))) ^
            air.reducedDegree =
          algebraMap (AIRProtocolField p e) Ksplit
            (embedBasePoint (K := AIRProtocolField p e) ((g ^ air.reducedDegree) * x.1))
        calc
          (algebraMap (ZMod p) Ksplit g * (env.friRootBase x * env.ζ ^ (i : ℕ))) ^
              air.reducedDegree
              = (algebraMap (ZMod p) Ksplit g) ^ air.reducedDegree *
                  ((env.friRootBase x) ^ air.reducedDegree *
                    (env.ζ ^ (i : ℕ)) ^ air.reducedDegree) := by
                    rw [mul_pow, mul_pow]
          _ = (algebraMap (ZMod p) Ksplit g) ^ air.reducedDegree *
                ((algebraMap (ZMod p) Ksplit x.1) * 1) := by
                rw [env.h_friRootBase_pow x, hζ_pow]
          _ = algebraMap (ZMod p) Ksplit ((g ^ air.reducedDegree) * x.1) := by
                simp [map_mul, map_pow]
          _ = algebraMap (AIRProtocolField p e) Ksplit
                (embedBasePoint (K := AIRProtocolField p e) ((g ^ air.reducedDegree) * x.1)) := by
                rw [embedBasePoint]
                exact IsScalarTower.algebraMap_apply (ZMod p) (AIRProtocolField p e) Ksplit
                  ((g ^ air.reducedDegree) * x.1))
  h_fri_vanishing_ne_zero := by
    intro x u
    have hu : u.1 ∈ primitiveRootSupport (K := Ksplit) air.reducedDegree env.ζ := u.2
    rw [primitiveRootSupport] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _hi, heq⟩
    rw [← heq]
    intro h_zero
    exact env.h_fri_coset_not_mem_trace x i
      (vanishingPoly.eval_eq_zero_iff_mem.mp h_zero)

/-- Construct the full Layer 2 reconstruction datum from a splitting-field environment.

This is the direct handoff object consumed by
`airTranscriptDeterminedByCosetReconstructionData`; the three intermediate interfaces are
still available separately, but downstream users should usually consume this accessor. -/
def AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRLayerTwoCosetReconstructionData
      (K := Ksplit)
      air H g (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D :=
  AIRLayerTwoCosetReconstructionData.ofEnvironments
    (K := Ksplit)
    air H g (liftedProtocolQueries (p := p) (e := e) Ksplit Q_F) Q_D
    (AIRLayerTwoSplittingFieldEnvironment.toPrimitiveRootFFTEnvironment env)
    (AIRLayerTwoSplittingFieldEnvironment.toFRIRootBaseEnvironment env)
    (AIRLayerTwoSplittingFieldEnvironment.toQbarCompatibility env)

/-- Protocol-field specialization of `toCosetReconstructionData`.

When the splitting field is the Protocol 3 (IOP for AIR using DEEP-ALI)
ambient field itself, `liftedProtocolQueries` is definitionally transported
back to the original query set. This is the handoff shape expected by the
theorem wrappers over `GaloisField p e`. -/
def AIRLayerTwoSplittingFieldEnvironment.toProtocolFieldCosetReconstructionData
    {M C : ℕ}
    {air : AIRConstraintSystem p (AIRProtocolField p e) M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C (AIRProtocolField p e)
      air H g Q_F Q_D n_F n_D h_d_pos) :
    AIRLayerTwoCosetReconstructionData
      (K := AIRProtocolField p e) air H g Q_F Q_D := by
  simpa [liftedProtocolQueries_self] using
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData
      (p := p) (e := e) env)

/-- The reconstruction datum produced by a splitting-field environment inherits the paper's
cardinality bound for `Qbar`. -/
lemma AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData_Qbar_card
    {M C : ℕ}
    {Ksplit : Type*}
    {FieldK : Field Ksplit}
    {DecidableEqK : DecidableEq Ksplit}
    {AlgZMod : Algebra (ZMod p) Ksplit}
    {AlgBase : Algebra (AIRProtocolField p e) Ksplit}
    {ScalarTower : IsScalarTower (ZMod p) (AIRProtocolField p e) Ksplit}
    {air : AIRConstraintSystem p Ksplit M C}
    {H : Finset (ZMod p)}
    {g : ZMod p}
    {Q_F : Finset (AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)}
    {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (env : AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos) :
    (AIRLayerTwoSplittingFieldEnvironment.toCosetReconstructionData env).Qbar.card ≤
      2 * air.reducedDegree * (e * n_F + n_D) + n_D := by
  exact env.splitting.h_Qbar_card

end BaseFieldQueryEnvironment

end ZkStarks
