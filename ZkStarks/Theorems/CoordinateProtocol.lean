module
public import ZkStarks.Theorems.CoordinateBatch
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob ZkStarks.IdealOraclePMF
open scoped Classical

namespace ZkStarks.Coordinates

variable {p e M d nF k : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

/-- Fix the public basis once, independently of the verifier coins. -/
def basis (p e : ℕ) [Fact p.Prime] [Fact (e > 0)] :
    Module.Basis (Fin e) (ZMod p) (GaloisField p e) :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p (Fact.out : e > 0).ne')

/-- Each pair (basis index, component index) uses the original component. -/
def slot : Fin (M + e * d) → Fin (M + d) :=
  Fin.addCases (Fin.castAdd d) (fun i => Fin.natAdd M (finProdFinEquiv.symm i).2)

def coordinate : Fin (M + e * d) → Option (F →ₗ[ZMod p] ZMod p) :=
  Fin.addCases (fun _ => none) (fun i => some ((basis p e).coord (finProdFinEquiv.symm i).1))

/-- Keep draw indices for batching, even when the DEEP points repeat. -/
structure Draw (p e nF : ℕ) [Fact p.Prime] where
  z : Fin nF → GaloisField p e
  T : Finset (ZMod p)

namespace Draw

variable (q : Draw p e nF) (g : ZMod p) (power : ℕ) (both : Bool)

def traceNodes : Finset F :=
  support q.z ∪ (support q.z).image (ι g * ·) ∪ q.T.image ι

/-- Only the unpowered variants can request both shifts. -/
def nodes : Finset F :=
  if both then q.traceNodes g else (support q.z).image (· ^ power) ∪ q.T.image ι

def sets : Fin (M + e * d) → Finset F :=
  Fin.addCases (fun _ => q.traceNodes g) (fun _ => q.nodes g power both)

abbrev Claim (M e d nF : ℕ) (both : Bool) :=
  (Fin M × Fin nF × Bool) ⊕ (Fin (e * d) × Fin nF × {b : Bool // b = true → both = true})

def family : Claim M e d nF both → Fin (M + e * d)
  | .inl (i, _, _) => Fin.castAdd _ i
  | .inr (i, _, _) => Fin.natAdd _ i

def point : Claim M e d nF both → F
  | .inl (_, j, b) => if b then ι g * q.z j else q.z j
  | .inr (_, j, b) => if both then (if b.val then ι g * q.z j else q.z j) else q.z j ^ power

omit [Fact (e > 0)] in
lemma trace_mem (j : Fin nF) (b : Bool) :
    (if b then ι g * q.z j else q.z j) ∈ q.traceNodes g := by
  have hz := (ordered q.z j).property
  apply Finset.mem_union_left
  split
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  · exact Finset.mem_union_left _ hz

omit [Fact (e > 0)] in
lemma point_mem (j : Claim M e d nF both) :
    q.point g power both j ∈ q.sets g power both (family both j) := by
  rcases j with ⟨i, j, b⟩ | ⟨i, j, b⟩
  · simpa only [point, sets, family, Fin.addCases_left] using q.trace_mem g j b
  · simp only [point, sets, family, Fin.addCases_right, nodes]
    split
    · exact q.trace_mem g j b.val
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ordered q.z j).property)

omit [Fact (e > 0)] in
lemma fri_mem (i : Fin (M + e * d)) (x : ZMod p) (hx : x ∈ q.T) :
    ι x ∈ q.sets g power both i := by
  have hx' := Finset.mem_image_of_mem ι hx
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
  · simp only [sets, Fin.addCases_left]
    exact Finset.mem_union_right _ hx'
  · simp only [sets, Fin.addCases_right, nodes]
    split <;> exact Finset.mem_union_right _ hx'

omit [Fact (e > 0)] in
lemma safe (hg : g ≠ 0) (domain : D.image (g * ·) = D)
    (deep : ∀ z ∈ support q.z, z ∉ D.image ι ∧ z ^ power ∉ D.image ι)
    (fri : q.T ⊆ D) (x : q.T) (j : Claim M e d nF both) :
    ι x.val ≠ q.point g power both j := by
  have hx := fri x.property
  have sep (i : Fin nF) (b : Bool) : ι x.val ≠ if b then ι g * q.z i else q.z i := by
    have hz := (deep _ (ordered q.z i).property).1
    split
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (domain.symm ▸ hx : x.val ∈ D.image (g * ·))
      rw [← he, map_mul]
      have hne : ι g ≠ 0 := by simpa using (ι).injective.ne hg
      exact fun eq => hz (Finset.mem_image.mpr ⟨y, hy, mul_left_cancel₀ hne eq⟩)
    · exact fun eq => hz (Finset.mem_image.mpr ⟨_, hx, eq⟩)
  rcases j with ⟨_, i, b⟩ | ⟨_, i, b⟩
  · exact sep i b
  · simp only [point]
    split
    · exact sep i b.val
    · exact fun eq => (deep _ (ordered q.z i).property).2 (Finset.mem_image.mpr ⟨_, hx, eq⟩)

/-- Internal observations before restricting to the verifier's actual queries. -/
abbrev Raw (M d : ℕ) :=
  (Fin M → galoisClosure (q.traceNodes g) → F) ×
  (Fin d → galoisClosure (q.nodes g power both) → F)

def observe (f : Fin (M + d) → F[X]) : q.Raw g power both M d :=
  (fun i x => (f (Fin.castAdd d i)).eval x.val,
   fun i x => (f (Fin.natAdd M i)).eval x.val)

def read (v : q.Raw g power both M d) :
    (i : Fin (M + e * d)) → galoisClosure (q.sets g power both i) → F :=
  Fin.addCases
    (fun i z => v.1 i ⟨z.val, by simpa only [sets, Fin.addCases_left] using z.property⟩)
    (fun i z => v.2 (finProdFinEquiv.symm i).2
      ⟨z.val, by simpa only [sets, Fin.addCases_right] using z.property⟩)

omit [Fact (e > 0)] in
lemma agree (f : Fin (M + d) → F[X]) (i : Fin (M + e * d))
    (z : galoisClosure (q.sets g power both i)) :
    (f (slot i)).eval z.val = q.read g power both (q.observe g power both f) i z := by
  revert z
  refine Fin.addCases (fun _ z => ?_) (fun _ z => ?_) i <;>
    simp only [slot, read, observe, Fin.addCases_left, Fin.addCases_right]

def restrict (v : q.Raw g power both M d) (i : Fin (M + e * d)) :=
  values (q.sets g power both i) (coordinate i) (q.read g power both v i)

lemma restrict_observe (f : Fin (M + d) → F[X]) (i : Fin (M + e * d))
    (z : q.sets g power both i) :
    q.restrict g power both (q.observe g power both f) i z =
      (oracle (coordinate i) (f (slot i))).eval z.val :=
  (oracle_values _ _ _ _ (q.agree g power both f i) z).symm

end Draw

section Protocol

variable {Coins S : Type*}
variable (g : ZMod p) (power : ℕ) (both : Bool)
variable (q : GaloisField p e → Coins → Draw p e nF)
variable (beta : GaloisField p e → Coins → GaloisField p e)
variable (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)

abbrev View (M d : ℕ) :=
  IdealOraclePMF.View (p := p) (e := e) (fun a c => (q a c).T)
    (fun a c => (i : Fin (M + e * d)) → (q a c).sets g power both i → F)

def visible (v : IdealOraclePMF.View (p := p) (e := e) (fun a c => (q a c).T)
    (fun a c => (q a c).Raw g power both M d)) : View g power both q M d :=
  ⟨v.1, v.2.1, (q v.1 v.2.1).restrict g power both v.2.2.1, v.2.2.2⟩

/-- The batch and the openings use a single sample of the original polynomials.
`Draw.restrict_observe` identifies each visible value with direct evaluation. -/
def honest (H : Finset (ZMod p)) (k : ℕ) (source : PMF S)
    (f : F → S → Fin (M + d) → F[X]) : PMF (View g power both q M d) :=
  (IdealOraclePMF.honestLaw (H := H) (hdeg := k) (fun a c => (q a c).T) beta
    (fun _ _ => Draw.family both) (fun a c => (q a c).point g power both)
    source early coins (fun a c s => (q a c).observe g power both (f a s))
    (fun a s i => oracle (coordinate i) (f a s (slot i)))).map (visible g power both q)

def simulator (H : Finset (ZMod p)) (k : ℕ)
    (sim : ∀ a c, PMF ((q a c).Raw g power both M d)) : PMF (View g power both q M d) :=
  (IdealOraclePMF.simulatorLaw (H := H) (hdeg := k)
    (fun a c => (q a c).sets g power both) (fun a c => (q a c).T) beta
    (fun _ _ => Draw.family both) (fun a c => (q a c).point g power both)
    early coins sim (fun a c => (q a c).restrict g power both)).map (visible g power both q)

theorem protocol (hg : g ≠ 0) (domain : D.image (g * ·) = D)
    (deep : ∀ a c z, z ∈ support (q a c).z → z ∉ D.image ι ∧ z ^ power ∉ D.image ι)
    (fri : ∀ a c, (q a c).T ⊆ D)
    (size : ∀ a c, ((q a c).traceNodes g).card ≤ H.card + k ∧
      ((q a c).nodes g power both).card ≤ H.card + k)
    (source : PMF S) (f : F → S → Fin (M + d) → F[X])
    (sim : ∀ a c, PMF ((q a c).Raw g power both M d))
    (degree : ∀ a s i, (f a s i).degree < H.card + k)
    (openings : ∀ a c, source.map (fun s => (q a c).observe g power both (f a s)) = sim a c) :
    honest g power both q beta early coins H k source f =
      simulator g power both q beta early coins H k sim := by
  have bound (a : F) (c : Coins) (i : Fin (M + e * d)) :
      ((q a c).sets g power both i).card ≤ H.card + k := by
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
    · simpa only [Draw.sets, Fin.addCases_left] using (size a c).1
    · simpa only [Draw.sets, Fin.addCases_right] using (size a c).2
  unfold honest simulator
  apply congrArg (PMF.map (visible g power both q))
  exact fullLaw _ _ beta (fun _ _ => Draw.family both) _ coordinate bound
    (fun a c => (q a c).point_mem g power both) (fun a c => (q a c).fri_mem g power both)
    (fun a c => (q a c).safe g power both hg domain (deep a c) (fri a c))
    source early coins (fun a c s => (q a c).observe g power both (f a s))
    (fun a s i => f a s (slot i)) sim (fun a c => (q a c).read g power both)
    (fun a s i => degree a s (slot i)) (fun a c s => (q a c).agree g power both (f a s)) openings

end Protocol
end ZkStarks.Coordinates
