module
public import ZkStarks.Framework.AIRBatchClaims
public section
@[expose] section

noncomputable section
open scoped Classical
open Polynomial

namespace ZkStarks.FFTBatch

variable {p e : ℕ} [Fact p.Prime]
variable {M d : ℕ} {QF : Finset (GaloisField p e)} {QD : Finset (ZMod p)}

def nodeSet {A F : Type*} [Fintype A] [DecidableEq F] (point : A → F) : Finset F :=
  Finset.univ.image point

def nodeAt {A F : Type*} [Fintype A] [DecidableEq F] (point : A → F)
    (z : nodeSet point) : A :=
  Classical.choose (Finset.mem_image.mp z.property)

lemma nodeAt_point {A F : Type*} [Fintype A] [DecidableEq F] (point : A → F)
    (z : nodeSet point) : point (nodeAt point z) = z.val :=
  (Classical.choose_spec (Finset.mem_image.mp z.property)).2

def witnessPoint (g : ZMod p) : (QF × Bool) ⊕ QD → GaloisField p e
  | .inl (z, shifted) => if shifted then algebraMap (ZMod p) (GaloisField p e) g * z.val else z.val
  | .inr x => algebraMap (ZMod p) (GaloisField p e) x.val

def quotientPoint (d : ℕ) : QF ⊕ QD → GaloisField p e
  | .inl z => z.val ^ d
  | .inr x => algebraMap (ZMod p) (GaloisField p e) x.val

def witnessValue (v : AIRLayerTwoQueryTranscript (GaloisField p e) M d QF QD)
    (i : Fin M) : (QF × Bool) ⊕ QD → GaloisField p e
  | .inl (z, shifted) => if shifted then (v.deep_values z).shifted_witness_values i
      else (v.deep_values z).witness_values i
  | .inr x => (v.fri_values x).witness_values i

def quotientValue (v : AIRLayerTwoQueryTranscript (GaloisField p e) M d QF QD)
    (i : Fin d) : QF ⊕ QD → GaloisField p e
  | .inl z => (v.deep_values z).quotient_values i
  | .inr x => (v.fri_values x).quotient_values i

def querySets (g : ZMod p) (d : ℕ) (QF : Finset (GaloisField p e)) (QD : Finset (ZMod p)) :
    Fin (M + d) → Finset (GaloisField p e) :=
  Fin.addCases (fun _ => nodeSet (witnessPoint (QF := QF) (QD := QD) g))
    (fun _ => nodeSet (quotientPoint (QF := QF) (QD := QD) d))

def values (g : ZMod p) (v : AIRLayerTwoQueryTranscript (GaloisField p e) M d QF QD) :
    (i : Fin (M + d)) → querySets g d QF QD i → GaloisField p e :=
  Fin.addCases
    (fun i z => witnessValue v i (nodeAt (witnessPoint g)
      ⟨z.val, by simpa only [querySets, Fin.addCases_left] using z.property⟩))
    (fun i z => quotientValue v i (nodeAt (quotientPoint d)
      ⟨z.val, by simpa only [querySets, Fin.addCases_right] using z.property⟩))

lemma polynomials_values
    {C : ℕ} (air : AIRConstraintSystem p (GaloisField p e) M C)
    (H : Finset (ZMod p)) (g : ZMod p) (w : Fin M → Polynomial (ZMod p))
    (challenges : AIRChallenges (GaloisField p e)) (qw : AIRQuotientWitness air H g w challenges)
    (i : Fin (M + air.reducedDegree)) (z : querySets g air.reducedDegree QF QD i) :
    (Fin.append (fun j => (w j).map (algebraMap (ZMod p) (GaloisField p e))) qw.components i).eval z.val =
      values g (layerTwoQueryTranscriptMap air H g w challenges qw QF QD) i z := by
  revert z
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro z
    simp only [Fin.append_left, values, Fin.addCases_left]
    let a := nodeAt (witnessPoint (QF := QF) (QD := QD) g) ⟨z.val, by
      simpa only [querySets, Fin.addCases_left] using z.property⟩
    have ha : witnessPoint g a = z.val := nodeAt_point _ _
    change ((w j).map _).eval z.val = witnessValue _ j a
    rw [← ha, Polynomial.eval_map]
    rcases a with ⟨x, b⟩ | x
    · cases b <;> rfl
    · rfl
  · intro z
    simp only [Fin.append_right, values, Fin.addCases_right]
    let a := nodeAt (quotientPoint (QF := QF) (QD := QD) air.reducedDegree) ⟨z.val, by
      simpa only [querySets, Fin.addCases_right] using z.property⟩
    have ha : quotientPoint air.reducedDegree a = z.val := nodeAt_point _ _
    change (qw.components j).eval z.val = quotientValue _ j a
    rw [← ha]
    cases a <;> rfl

lemma point_mem {nF : ℕ} (g : ZMod p) (points : Fin nF → QF)
    (j : AIRBatch.Claim M d nF) :
    AIRBatch.point (algebraMap (ZMod p) (GaloisField p e) g) d (fun j => (points j).val) j ∈
      querySets g d QF QD (AIRBatch.family j) := by
  rcases j with ⟨i, j, b⟩ | ⟨i, j⟩
  · simp only [querySets, AIRBatch.family, Fin.addCases_left]
    exact Finset.mem_image.mpr ⟨Sum.inl (points j, b), Finset.mem_univ _, rfl⟩
  · simp only [querySets, AIRBatch.family, Fin.addCases_right]
    exact Finset.mem_image.mpr ⟨Sum.inl (points j), Finset.mem_univ _, rfl⟩

lemma fri_mem (g : ZMod p) (i : Fin (M + d)) (x : QD) :
    algebraMap (ZMod p) (GaloisField p e) x.val ∈ querySets g d QF QD i := by
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
  · simp only [querySets, Fin.addCases_left]
    exact Finset.mem_image.mpr ⟨Sum.inr x, Finset.mem_univ _, rfl⟩
  · simp only [querySets, Fin.addCases_right]
    exact Finset.mem_image.mpr ⟨Sum.inr x, Finset.mem_univ _, rfl⟩

lemma querySets_card (g : ZMod p) (i : Fin (M + d)) :
    (querySets g d QF QD i).card ≤ 2 * QF.card + QD.card := by
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
  · simp only [querySets, Fin.addCases_left, nodeSet]
    exact Finset.card_image_le.trans (by simp [mul_comm])
  · simp only [querySets, Fin.addCases_right, nodeSet]
    exact Finset.card_image_le.trans (by simp; omega)

end ZkStarks.FFTBatch
