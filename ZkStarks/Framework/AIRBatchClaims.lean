module
public import ZkStarks.Theorems.CanonicalAIRIntegration
public import ZkStarks.Framework.IdealOracle
public section
@[expose] section

noncomputable section
open scoped Classical

namespace ZkStarks.AIRBatch

/-- Both witness shifts and every quotient component occur in the batch. -/
abbrev Claim (M d nF : ℕ) := (Fin M × Fin nF × Bool) ⊕ (Fin d × Fin nF)

def family {M d nF : ℕ} : Claim M d nF → Fin (M + d)
  | .inl (i, _, _) => Fin.castAdd d i
  | .inr (i, _) => Fin.natAdd M i

def point {F : Type*} [Field F] {M d nF : ℕ}
    (g : F) (quotientPower : ℕ) (points : Fin nF → F) : Claim M d nF → F
  | .inl (_, j, shifted) => if shifted then g * points j else points j
  | .inr (_, j) => points j ^ quotientPower

variable {p e : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)} {h M n n_F n_D : ℕ}

/-- Canonical and Lagrange quotient claims use the unpowered DEEP points. -/
def querySets (g : ZMod p) (qs : QuerySet' p e H h n_F n_D) :
    Fin (M + (n + 1)) → Finset (GaloisField p e) :=
  Fin.addCases (fun _ => canonicalAIRWitnessQueries g qs) (fun _ => toyWitnessQuerySet qs)

def values (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (v : CanonicalAIREnlargedOpenings g qs M n) :
    (i : Fin (M + (n + 1))) → querySets g qs i → GaloisField p e :=
  Fin.addCases
    (fun i z => v.1 i ⟨z.val, lagrange_mem_galoisClosure_of_mem
      (by simpa only [querySets, Fin.addCases_left] using z.property)⟩)
    (fun i z => v.2 i ⟨z.val, by simpa only [querySets, Fin.addCases_right] using z.property⟩)

lemma point_mem (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (points : Fin n_F → qs.Q_F) (j : Claim M (n + 1) n_F) :
    point (algebraMap (ZMod p) (GaloisField p e) g) 1 (fun j => (points j).val) j ∈
      querySets g qs (family j) := by
  rcases j with ⟨i, j, b⟩ | ⟨i, j⟩
  · cases b
    · simpa only [point, family, querySets, Bool.false_eq_true, ↓reduceIte, Fin.addCases_left] using
        canonicalAIRQuery_mem g qs ⟨_, Finset.mem_union_left _ (points j).property⟩
    · simpa only [point, family, querySets, ↓reduceIte, Fin.addCases_left] using
        canonicalAIRShiftedQuery_mem g qs ⟨_, Finset.mem_union_left _ (points j).property⟩
  · simp only [point, family, querySets, Fin.addCases_right, pow_one]
    exact Finset.mem_union_left _ (points j).property

lemma fri_mem (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (i : Fin (M + (n + 1))) (x : ZMod p) (hx : x ∈ qs.Q_D) :
    algebraMap (ZMod p) (GaloisField p e) x ∈ querySets g qs i := by
  have hz : algebraMap (ZMod p) (GaloisField p e) x ∈ toyWitnessQuerySet qs :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
  · simpa only [querySets, Fin.addCases_left] using canonicalAIRQuery_mem g qs ⟨_, hz⟩
  · simpa only [querySets, Fin.addCases_right] using hz

lemma querySets_card (g : ZMod p) (qs : QuerySet' p e H h n_F n_D)
    (hbudget : 2 * (e * n_F + n_D) ≤ h) (i : Fin (M + (n + 1))) :
    (querySets g qs i).card ≤ h := by
  have he : 1 ≤ e := Nat.succ_le_of_lt (Fact.out : 0 < e)
  have hcounts : 2 * n_F + 2 * n_D ≤ h := by
    nlinarith [Nat.mul_le_mul_right n_F he]
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
  · simp only [querySets, Fin.addCases_left]
    have hD : (qs.Q_D ∪ qs.Q_D.image (g * ·)).card ≤ 2 * n_D := by
      have := Finset.card_union_le qs.Q_D (qs.Q_D.image (g * ·))
      have := Finset.card_image_le (s := qs.Q_D) (f := (g * ·))
      have := qs.h_Q_D_card
      omega
    exact (lagrangeFullWitnessQuerySet_card_le_counts _ _ _ qs.h_Q_F_card hD).trans hcounts
  · simp only [querySets, Fin.addCases_right]
    have hc : (toyWitnessQuerySet qs).card ≤ qs.Q_F.card + qs.Q_D.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have := qs.h_Q_F_card
    have := qs.h_Q_D_card
    omega

end ZkStarks.AIRBatch
