module
public import ZkStarks.Lemmas.CoordinateOpenings
public import ZkStarks.Lemmas.ExtraQuotient
public import ZkStarks.Theorems.CanonicalIdealOracle
public import ZkStarks.Theorems.LagrangeIdealOracle
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob
open scoped Classical

namespace ZkStarks.Coordinates

variable {p e M n C h hp nF nD m : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H : Finset (ZMod p)}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

section Openings

local instance : MeasurableSpace (GaloisField p e) := ⊤
local instance : MeasurableSpace (Polynomial.degreeLT (GaloisField p e) hp) := ⊤
local instance (Q : Finset (GaloisField p e)) : Fintype (JointEvaluationSpace p e Q M) := by
  unfold JointEvaluationSpace
  infer_instance

variable (air : AIRConstraintSystem p (GaloisField p e) M C)
variable (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
variable (qs : QuerySet' p e H h nF nD)
variable (witness : (Prob.galoisClosure (canonicalAIRWitnessQueries g qs)).card ≤ h)
variable (masks : (toyWitnessQuerySet qs).card ≤ hp)
variable (a : AIRChallenges (GaloisField p e))
variable (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
variable (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
variable (w : Fin M → Polynomial (ZMod p)) (hw : airTraceSatisfiesOnH air g w H)

include hg witness masks

/-- Take the component set in qs to be the conjugates of the requested
points. The larger set for the trace also includes their translates. -/
theorem canonical :
    (CanonicalIdeal.sourcePMF p e h hp M n).map (CanonicalIdeal.observe g qs w
      (CanonicalIdeal.maskedComponents air g hH a P tied w hw)) =
      CanonicalIdeal.openingPMF air g qs a (canonicalBlockSize H.card h n) n hp := by
  apply PMF.toMeasure_inj.mp
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, CanonicalIdeal.sourcePMF_toMeasure,
    CanonicalIdeal.openingPMF_toMeasure]
  unfold CanonicalIdeal.maskedComponents
  rw [CanonicalIdeal.observe_law, canonicalAIR_openings_of_reduction air g hg hH qs
    (witness_budget _ witness) masks a P tied w (canonicalBlockSize H.card h n)]

/-- Includes the extra quotient by taking the last interpolation set empty
and its constant equal to one. No degree cost is paid for its selector. -/
theorem lagrange (G : LagrangeCosetGeometry F n) :
    (LagrangeIdeal.sourcePMF p e h hp M n).map (LagrangeIdeal.observe g qs w
      (LagrangeIdeal.maskedComponents G air g hH a P tied w hw)) =
      LagrangeIdeal.openingPMF G air g qs a hp := by
  apply PMF.toMeasure_inj.mp
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, LagrangeIdeal.sourcePMF_toMeasure,
    LagrangeIdeal.openingPMF_toMeasure]
  unfold LagrangeIdeal.maskedComponents
  rw [LagrangeIdeal.observe_law, lagrangeAIR_openings_of_reduction G air g hg hH qs
    (witness_budget _ witness) masks a P tied w hw]

end Openings

/-- Leave trace oracles unchanged. Each coordinate oracle selects a public
base-linear functional, for example a row of the inverse basis matrix. -/
def oracle (l : Option (F →ₗ[ZMod p] ZMod p)) (f : F[X]) : F[X] :=
  match l with
  | none => f
  | some u => (project u f).map ι

omit [Fact (e > 0)] in
lemma oracle_degree (l : Option (F →ₗ[ZMod p] ZMod p)) (f : F[X]) :
    (oracle l f).degree ≤ f.degree := by
  cases l with
  | none => exact le_rfl
  | some u => exact degree_map_le.trans (degree_project u f)

def values (Q : Finset F) (l : Option (F →ₗ[ZMod p] ZMod p))
    (v : Prob.galoisClosure Q → F) (z : Q) : F :=
  (oracle l (Lagrange.interpolate (Finset.univ : Finset (Prob.galoisClosure Q))
    Subtype.val v)).eval z.val

lemma oracle_values (Q : Finset F) (l : Option (F →ₗ[ZMod p] ZMod p))
    (f : F[X]) (v : Prob.galoisClosure Q → F) (hv : ∀ z, f.eval z.val = v z) (z : Q) :
    (oracle l f).eval z.val = values Q l v z := by
  let r := Lagrange.interpolate (Finset.univ : Finset (Prob.galoisClosure Q)) Subtype.val v
  have he (x : F) (hx : x ∈ Prob.galoisClosure Q) : f.eval x = r.eval x := by
    rw [hv ⟨x, hx⟩]
    exact (Lagrange.eval_interpolate_at_node v (fun _ _ _ _ hab => Subtype.ext hab)
      (Finset.mem_univ ⟨x, hx⟩)).symm
  cases l with
  | none => exact he _ (lagrange_mem_galoisClosure_of_mem z.property)
  | some u =>
    simp only [oracle, values, eval_map]
    exact from_closure Q u f r he z

/-- Corollary 2, parameterized by the joint opening law on conjugates.
Repeated slots in polys allow every coordinate of one masked component to
use the same source. The transcript retains the enlarged observations so
a continuation can restrict them to just the requested coordinates. -/
-- span: paper=cor:lagrange:coordinates
theorem fullLaw {Early Coins S I : Type*} [Fintype I] {V : Early → Coins → Type*}
    (Q : Early → Coins → Fin m → Finset F) (T : Early → Coins → Finset (ZMod p))
    (beta : Early → Coins → F) (family : Early → Coins → I → Fin m)
    (points : Early → Coins → I → F) (l : Fin m → Option (F →ₗ[ZMod p] ZMod p))
    (size : ∀ a c i, (Q a c i).card ≤ H.card + h)
    (claims : ∀ a c j, points a c j ∈ Q a c (family a c j))
    (fri : ∀ a c i x, x ∈ T a c → ι x ∈ Q a c i)
    (safe : ∀ a c (x : T a c) j, ι x.val ≠ points a c j)
    (source : PMF S) (early : PMF Early) (coins : Early → PMF Coins)
    (observe : ∀ a c, S → V a c) (polys : Early → S → Fin m → F[X])
    (sim : ∀ a c, PMF (V a c))
    (read : ∀ a c, V a c → (i : Fin m) → Prob.galoisClosure (Q a c i) → F)
    (degree : ∀ a s i, (polys a s i).degree < H.card + h)
    (agree : ∀ a c s i z, (polys a s i).eval z.val = read a c (observe a c s) i z)
    (openings : ∀ a c, source.map (observe a c) = sim a c) :
    IdealOraclePMF.honestLaw (H := H) (hdeg := h) T beta family points source early coins
      observe (fun a s i => oracle (l i) (polys a s i)) =
    IdealOraclePMF.simulatorLaw (H := H) (hdeg := h) Q T beta family points early coins sim
      (fun a c v i => values (Q a c i) (l i) (read a c v i)) :=
  IdealOraclePMF.honestLaw_eq_simulatorLaw Q T beta family points size claims fri safe
    source early coins observe _ sim _
    (fun a s i => (oracle_degree _ _).trans_lt (degree a s i))
    (fun a c s i => oracle_values _ _ _ _ (agree a c s i)) openings

end ZkStarks.Coordinates
