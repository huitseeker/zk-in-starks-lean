module
public import ZkStarks.Theorems.AIRZK
public section
@[expose] section

noncomputable section
open scoped Classical ENNReal
open ZkStarks.Prob

namespace ZkStarks.Auxiliary

variable {p h M N : ℕ} [Fact p.Prime]

/-- The two packets of masks together have exactly the single-round source
law, with separate coordinates even if their unmasked columns agree. -/
theorem append_masks :
    ((witnessMaskPMF p h M).bind fun r =>
      (witnessMaskPMF p h N).map (Fin.append r)) = witnessMaskPMF p h (M + N) := by
  let f := Fin.appendEquiv (α := PolynomialsDegreeLt p h) M N
  ext x
  obtain ⟨⟨s,t⟩, rfl⟩ := f.surjective x
  rw [PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single t]
    · rw [ite_eq_left (show f (s,t) = Fin.append s t from rfl)]
      simp only [witnessMaskPMF, FiniteLaw.uniform, PMF.ofFintype_apply,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
      rw [pow_add]
    · intro u hu
      apply ite_eq_right
      exact fun he => hu (congrArg Prod.snd (f.injective (show f (s,t) = f (s,u) from he))).symm
  · intro r hr
    rw [PMF.map_apply]
    have hne (u : Fin N → PolynomialsDegreeLt p h) : f (s,t) ≠ Fin.append r u :=
      fun he => hr (congrArg Prod.fst (f.injective (show f (s,t) = f (r,u) from he))).symm
    simp only [hne, ↓reduceIte, tsum_zero, mul_zero]

/-- The public challenge is independent of the first masks. The second
packet and the remaining experiment may use that challenge. -/
def twoRounds {A V : Type*} (coins : PMF A)
    (run : A → (Fin (M + N) → PolynomialsDegreeLt p h) → PMF V) : PMF (A × V) :=
  (witnessMaskPMF p h M).bind fun r => coins.bind fun a =>
    (witnessMaskPMF p h N).bind fun t => (run a (Fin.append r t)).map (a, ·)

/-- Corollary 1. The conditional proof is needed only on the verifier's
support. In particular an abort at a possible challenge cannot be omitted. -/
theorem twoRounds_eq {A V : Type*} (coins : PMF A)
    (run : A → (Fin (M + N) → PolynomialsDegreeLt p h) → PMF V)
    (sim : A → PMF V)
    (fixed : ∀ a ∈ coins.support, (witnessMaskPMF p h (M + N)).bind (run a) = sim a) :
    twoRounds (M := M) (N := N) coins run =
      coins.bind fun a => (sim a).map (a, ·) := by
  rw [twoRounds, PMF.bind_comm]
  ext v
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ coins.support
  swap
  · simp [show coins a = 0 from not_ne_iff.mp ha]
  rw [← fixed a ha, ← append_masks, PMF.bind_bind, PMF.map_bind]
  simp only [PMF.bind_map, PMF.map_bind, Function.comp_def]

/-- Instantiate the fixed challenge with the residue version of Protocol 3.
The auxiliary trace depends on the original witness and the public challenge.
Both dimensions and the masking budget are fixed before sampling. -/
-- span: paper=cor:auxiliary-columns
theorem fixed_challenge {e C n_F n_D : ℕ} [Fact (e > 0)] {H D : Finset (ZMod p)}
    {A Coins V : Type*} (alpha : A)
    (w : Fin M → Polynomial (ZMod p))
    (aux : A → (Fin M → Polynomial (ZMod p)) → Fin N → Polynomial (ZMod p))
    (air : AIRConstraintSystem p (GaloisField p e) (M + N) C) (g : ZMod p)
    (QF : GaloisField p e → Coins → Finset (GaloisField p e))
    (QD : GaloisField p e → Coins → Finset (ZMod p))
    (P : Fin C → AIRConstraintPoly (GaloisField p e) (M + N))
    (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
    (rules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
    (sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
    (dom : Residue.Domain H D g air.reducedDegree)
    (qs : ∀ a c, Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)
    (budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (points : ∀ a c, Fin n_F → QF a c)
    (beta : GaloisField p e → Coins → GaloisField p e)
    (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)
    (hw : airTraceSatisfiesOnH air g (Fin.append w (aux alpha w)) H)
    (degree : ∀ i, (Fin.append w (aux alpha w) i).degree < H.card)
    (run : FFTIdeal.View air QF QD → PMF V) :
    (FFTIdeal.honestLaw (h := h) air g QF QD P dom tied points beta early coins
      (Fin.append w (aux alpha w)) hw).bind run =
      (FFTIdeal.simulatorLaw (h := h) air g QF QD P dom qs points beta early coins).bind run :=
  theorem6_protocol3_hvzk air g QF QD P tied rules sel pos dom qs budget points beta
    early coins _ hw degree run

/-- Compose the two-round mask concatenation with Protocol 3 over the
first-round public challenge `chal`. The augmented AIR, its constraints,
query domains, and continuation may all depend on the challenge `alpha`. -/
theorem twoRounds_protocol3_hvzk {e C n_F n_D : ℕ} [Fact (e > 0)] {H D : Finset (ZMod p)}
    {A Coins V : Type*} (chal : PMF A)
    (w : Fin M → Polynomial (ZMod p))
    (aux : A → (Fin M → Polynomial (ZMod p)) → Fin N → Polynomial (ZMod p))
    (air : A → AIRConstraintSystem p (GaloisField p e) (M + N) C) (g : ZMod p)
    (QF : A → GaloisField p e → Coins → Finset (GaloisField p e))
    (QD : A → GaloisField p e → Coins → Finset (ZMod p))
    (P : A → Fin C → AIRConstraintPoly (GaloisField p e) (M + N))
    (tied : ∀ alpha i, AIRConstraintEvaluatorTied ((air alpha).constraint i) (P alpha i))
    (rules : ∀ alpha i, (P alpha i).totalDegree ≤ (air alpha).reducedDegree + 1)
    (sel : ∀ alpha i, ((air alpha).selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
    (dom : ∀ alpha, Residue.Domain H D g (air alpha).reducedDegree)
    (qs : ∀ alpha a c,
      Residue.Queries H D (air alpha).reducedDegree (QF alpha a c) (QD alpha a c) n_F n_D)
    (budget : ∀ alpha, 2 * (air alpha).reducedDegree * (e * n_F + n_D) + n_D ≤ h)
    (points : ∀ alpha a c, Fin n_F → QF alpha a c)
    (beta : A → GaloisField p e → Coins → GaloisField p e)
    (early : A → PMF (GaloisField p e)) (coins : A → GaloisField p e → PMF Coins)
    (hw : ∀ alpha, airTraceSatisfiesOnH (air alpha) g (Fin.append w (aux alpha w)) H)
    (degree : ∀ alpha i, (Fin.append w (aux alpha w) i).degree < H.card)
    (run : ∀ alpha, FFTIdeal.View (air alpha) (QF alpha) (QD alpha) → PMF V) :
    twoRounds (M := M) (N := N) chal
      (fun alpha s => (FFTIdeal.honestFromMasks (h := h) (air alpha) g (QF alpha) (QD alpha)
        (P alpha) (dom alpha) (tied alpha) (points alpha) (beta alpha) (early alpha) (coins alpha)
        (Fin.append w (aux alpha w)) (hw alpha) s).bind (run alpha)) =
      chal.bind fun alpha =>
        ((FFTIdeal.simulatorLaw (h := h) (air alpha) g (QF alpha) (QD alpha) (P alpha)
          (dom alpha) (qs alpha) (points alpha) (beta alpha) (early alpha) (coins alpha)).bind
          (run alpha)).map (alpha, ·) := by
  apply twoRounds_eq
  intro alpha _
  rw [← PMF.bind_bind]
  exact fixed_challenge alpha w aux (air alpha) g (QF alpha) (QD alpha) (P alpha)
    (tied alpha) (rules alpha) (sel alpha) pos (dom alpha) (qs alpha) (budget alpha)
    (points alpha) (beta alpha) (early alpha) (coins alpha) (hw alpha) (degree alpha) (run alpha)

end ZkStarks.Auxiliary
