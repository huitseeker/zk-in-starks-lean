module
public import ZkStarks.Prob.Finite
public import ZkStarks.Prob.Uniform
public import Mathlib.RingTheory.AdjoinRoot
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob
open scoped Classical

namespace ZkStarks

lemma FiniteLaw.uniform_equiv {S : Type*} [Fintype S] [Nonempty S] (f : S ≃ S) :
    (uniform (A := S)).map f = uniform := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (f.symm y)]
  · simp [uniform]
  · intro x hx
    exact ite_eq_right (fun h => hx ((f.symm_apply_eq.mpr h).symm))

/-- A finite law invariant under every translation is uniform. Average over
an independent uniform translation and exchange the order of the two draws. -/
lemma FiniteLaw.uniform_of_translate {S : Type*} [AddCommGroup S] [Fintype S]
    (μ : PMF S) (hinv : ∀ y, μ.map (· + y) = μ) : μ = uniform := by
  calc
    μ = uniform.bind (fun y : S => μ.map (· + y)) := by simp [hinv, PMF.bind_const]
    _ = μ.bind (fun x => uniform.map (x + ·)) := PMF.bind_comm _ _ (fun y x => PMF.pure (x + y))
    _ = uniform := by
      have ht (x : S) : uniform.map (x + ·) = uniform := uniform_equiv (Equiv.addLeft x)
      simp [ht, PMF.bind_const]

namespace Residue

variable {p h M : ℕ} [Fact p.Prime] {A : (ZMod p)[X]}

abbrev finite (hm : A.Monic) : Fintype (AdjoinRoot A) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm

/-- Joint uniformity in the entire quotient ring. Repeated and inseparable
factors are allowed. The only inverse used is that of the trace mask. -/
theorem uniform (hm : A.Monic) (hsize : A.natDegree ≤ h)
    (v : (ZMod p)[X]) (hv : IsCoprime v A) (w : Fin M → (ZMod p)[X]) :
    letI := finite hm
    (FiniteLaw.uniform (A := Fin M → PolynomialsDegreeLt p h)).map
      (fun r i => AdjoinRoot.mk A (w i + v * (r i).val)) =
      (FiniteLaw.uniform (A := Fin M → AdjoinRoot A)) := by
  let := finite hm
  obtain ⟨u, b, hu⟩ := hv
  have hi : AdjoinRoot.mk A v * AdjoinRoot.mk A u = 1 := by
    have he := congrArg (AdjoinRoot.mk A) hu
    simpa only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_mul, add_zero, map_one,
      mul_comm] using he
  apply FiniteLaw.uniform_of_translate
  intro y
  let δ : Fin M → PolynomialsDegreeLt p h := fun i =>
    ⟨AdjoinRoot.modByMonicHom hm (AdjoinRoot.mk A u * y i), by
      obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (AdjoinRoot.mk A u * y i)
      rw [← hq, AdjoinRoot.modByMonicHom_mk]
      exact (degree_modByMonic_lt _ hm).trans_le
        (degree_le_natDegree.trans (by exact_mod_cast hsize))⟩
  let f := fun (r : Fin M → PolynomialsDegreeLt p h) i =>
    AdjoinRoot.mk A (w i + v * (r i).val)
  let translate : (Fin M → PolynomialsDegreeLt p h) ≃ (Fin M → PolynomialsDegreeLt p h) :=
    { toFun := fun r i => PolynomialsDegreeLt.add (r i) (δ i)
      invFun := fun r i => PolynomialsDegreeLt.sub (r i) (δ i)
      left_inv := fun r => funext fun i => Subtype.ext (by simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub])
      right_inv := fun r => funext fun i => Subtype.ext (by simp [PolynomialsDegreeLt.add, PolynomialsDegreeLt.sub]) }
  have step : (· + y) ∘ f = f ∘ translate := by
    funext r i
    change f r i + y i = AdjoinRoot.mk A (w i + v * ((r i).val + (δ i).val))
    have hd : AdjoinRoot.mk A (δ i).val = AdjoinRoot.mk A u * y i :=
      AdjoinRoot.mk_leftInverse hm _
    simp only [f, map_add, map_mul, hd, mul_add, ← mul_assoc, hi, one_mul, add_assoc]
  rw [PMF.map_comp, step, ← PMF.map_comp, FiniteLaw.uniform_equiv]

end Residue
end ZkStarks
