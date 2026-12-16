module
public import ZkStarks.Theorems.CoordinateProtocol
public section
@[expose] section

noncomputable section
open Polynomial ZkStarks.Prob ZkStarks.IdealOraclePMF
open scoped Classical

namespace ZkStarks.Coordinates

variable {p e M n nF C h hp : ℕ} [Fact p.Prime] [Fact (e > 0)]
variable {H D : Finset (ZMod p)} {g : ZMod p} {both : Bool}
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F

namespace Draw

variable {q : Draw p e nF}

/-- The full witness budget in Corollary 2 includes the translate of every
conjugate, even for the shifted component variant. -/
def rows (q : Draw p e nF) (g : ZMod p) (both : Bool) :=
  let Y := galoisClosure (q.nodes g 1 both)
  Y ∪ Y.image (ι g * ·)

structure Bounds (q : Draw p e nF) (H D : Finset (ZMod p)) (g : ZMod p)
    (both : Bool) (h hp : ℕ) : Prop where
  deep : ∀ z ∈ support q.z, z ∉ H.image ι ∧ z ∉ D.image ι
  fri : q.T ⊆ D
  masks : (galoisClosure (q.nodes g 1 both)).card ≤ hp
  witness : (q.rows g both).card ≤ h

lemma rows_closed : galoisClosure (q.rows g both) = q.rows g both := by
  have step (x : F) (hx : x ∈ galoisClosure (q.nodes g 1 both)) :
      x ^ p ∈ galoisClosure (q.nodes g 1 both) := by
    let : DecidableEq F := galoisFieldDecidableEq
    unfold galoisClosure
    rw [← galoisOrbit_image_pow_eq]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have closed (x : F) (hx : x ∈ q.rows g both) : x ^ p ∈ q.rows g both := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (step _ hx)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [mul_pow, ← map_pow, ZMod.pow_card]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (step _ hy))
  refine Finset.Subset.antisymm ?_ (fun _ hx => lagrange_mem_galoisClosure_of_mem hx)
  intro x hx
  simp only [galoisClosure, galoisOrbit, Finset.mem_biUnion, Finset.mem_image] at hx
  obtain ⟨y, hy, i, hi, rfl⟩ := hx
  clear hi
  induction i with
  | zero => simpa using hy
  | succ i ih => rw [pow_succ, pow_mul]; exact closed _ ih

lemma trace_rows : q.traceNodes g ⊆ q.rows g both := by
  cases both
  · have base (x : F) (hx : x ∈ support q.z ∪ q.T.image ι) :
        x ∈ galoisClosure (q.nodes g 1 false) := by
      apply lagrange_mem_galoisClosure_of_mem
      simpa [nodes] using hx
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (base x (Finset.mem_union_left _ hx))
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (base y (Finset.mem_union_left _ hy)))
    · exact Finset.mem_union_left _ (base x (Finset.mem_union_right _ hx))
  · exact fun _ hx => Finset.mem_union_left _ (lagrange_mem_galoisClosure_of_mem hx)

lemma trace_closure_rows : galoisClosure (q.traceNodes g) ⊆ q.rows g both := by
  rw [← rows_closed]
  intro x hx
  simp only [galoisClosure, galoisOrbit, Finset.mem_biUnion] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, trace_rows hy, hxy⟩

namespace Bounds

variable (b : q.Bounds H D g both h hp) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
variable (disj : Disjoint H D)
include b

lemma size : (q.traceNodes g).card ≤ h ∧ (q.nodes g 1 both).card ≤ h := by
  refine ⟨(Finset.card_le_card trace_rows).trans b.witness, (Finset.card_le_card ?_).trans b.witness⟩
  exact fun _ hx => Finset.mem_union_left _ (lagrange_mem_galoisClosure_of_mem hx)

include hg hH disj in
omit [Fact (e > 0)] in
lemma avoids : ∀ z ∈ q.nodes g 1 both, z ∉ H.image ι := by
  have base (z : F) (hz : z ∈ q.T.image ι) : z ∉ H.image ι := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    intro he
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp he
    exact Finset.disjoint_left.mp disj ((ι).injective hyx ▸ hy) (b.fri hx)
  intro z hz
  cases both
  · simp [nodes] at hz
    rcases hz with hz | ⟨x, hx, rfl⟩
    · exact (b.deep _ hz).1
    · exact base _ (Finset.mem_image_of_mem _ hx)
  · rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact (b.deep _ hz).1
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact fun he => (b.deep _ hx).1 ((canonicalAIR_shift_mem_iff g hg hH x).mp he)
    · exact base _ hz

/-- Put all component nodes, including embedded FRI points, in the first set.
The existing simulators then request exactly the union in the witness budget. -/
def enlarged (b : q.Bounds H D g both h hp) (hg : g ≠ 0)
    (hH : H.image (g * ·) = H) (disj : Disjoint H D) : QuerySet' p e H h hp 0 where
  Q_F := galoisClosure (q.nodes g 1 both)
  Q_D := ∅
  h_Q_F_card := b.masks
  h_Q_D_card := le_rfl
  h_Q_F_disjoint := galoisClosure_disjoint_from_trace_image _ _ (b.avoids hg hH disj)
  h_Q_D_disjoint := by simp

include hg hH disj

lemma witness_size :
    (galoisClosure (canonicalAIRWitnessQueries g (b.enlarged hg hH disj))).card ≤ h := by
  have eq : canonicalAIRWitnessQueries g (b.enlarged hg hH disj) = q.rows g both := by
    simp [canonicalAIRWitnessQueries, lagrangeFullWitnessQuerySet, enlarged, rows]
  rw [eq, rows_closed]
  exact b.witness

lemma mask_size : (toyWitnessQuerySet (b.enlarged hg hH disj)).card ≤ hp := by
  simpa [toyWitnessQuerySet, enlarged] using b.masks

def narrow (b : q.Bounds H D g both h hp) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
    (disj : Disjoint H D) (v : CanonicalAIREnlargedOpenings g (b.enlarged hg hH disj) M n) :
    q.Raw g 1 both M (n + 1) :=
  (fun i x => v.1 i ⟨x.val, by
    apply lagrange_mem_galoisClosure_of_mem
    simpa [canonicalAIRWitnessQueries, lagrangeFullWitnessQuerySet, enlarged, rows] using
      (trace_closure_rows (both := both) x.property)⟩,
   fun i x => v.2 i ⟨x.val, Finset.mem_union_left _ x.property⟩)

lemma narrow_observe (w : Fin M → (ZMod p)[X]) (s : Fin M → PolynomialsDegreeLt p h)
    (u : Fin (n + 1) → F[X]) :
    b.narrow hg hH disj
      (jointRandomizedWitnessEvaluationFun H w
        (canonicalAIRWitnessQueries g (b.enlarged hg hH disj)) s,
        fun i z => (u i).eval z.val) =
    q.observe g 1 both (Fin.append (protocol1OraclePolynomials (H := H) w s) u) := by
  apply Prod.ext
  · funext i z
    simp [narrow, observe, protocol1OraclePolynomials, canonicalAIRRandomizedWitness,
      jointRandomizedWitnessEvaluationFun, randomizedWitnessEvaluationFun,
      randomizedWitnessEval, Polynomial.aeval_def]
  · funext i z
    simp [narrow, observe]

end Bounds
end Draw
section Components

variable {Coins Next : Type*}
variable (g : ZMod p) (hg : g ≠ 0) (hH : H.image (g * ·) = H)
variable (disj : Disjoint H D) (domain : D.image (g * ·) = D)
variable (both : Bool) (q : GaloisField p e → Coins → Draw p e nF)
variable (bounds : ∀ a c, (q a c).Bounds H D g both h hp)
variable (beta : GaloisField p e → Coins → GaloisField p e)
variable (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins)
variable (w : Fin M → Polynomial (ZMod p))
variable (run : View g 1 both q M (n + 1) → PMF Next)

include domain in
private theorem components {k : ℕ} (hk : h ≤ H.card + k)
    (u : F → CanonicalIdeal.Source p e h hp M n → Fin (n + 1) → F[X])
    (sim : ∀ a c, PMF (CanonicalAIREnlargedOpenings g
      ((bounds a c).enlarged hg hH disj) M n))
    (degree : ∀ a (s : CanonicalIdeal.Source p e h hp M n) i,
      (Fin.append (protocol1OraclePolynomials (H := H) w s.1) (u a s) i).degree < H.card + k)
    (law : ∀ a c, (CanonicalIdeal.sourcePMF p e h hp M n).map
      (CanonicalIdeal.observe g ((bounds a c).enlarged hg hH disj) w (u a)) = sim a c) :
    (honest g 1 both q beta early coins H k (CanonicalIdeal.sourcePMF p e h hp M n)
      (fun a s => Fin.append (protocol1OraclePolynomials (H := H) w s.1) (u a s))).bind run =
    (simulator g 1 both q beta early coins H k
      (fun a c => (sim a c).map ((bounds a c).narrow hg hH disj))).bind run := by
  apply congrArg (PMF.bind · run)
  refine protocol g 1 both q beta early coins hg domain ?_ (fun a c => (bounds a c).fri)
    ?_ _ _ _ degree ?_
  · intro a c z hz
    have he := ((bounds a c).deep z hz).2
    exact ⟨he, by simpa using he⟩
  · intro a c
    exact ⟨(bounds a c).size.1.trans hk, (bounds a c).size.2.trans hk⟩
  · intro a c
    rw [← law a c, PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext s
    exact ((bounds a c).narrow_observe hg hH disj w s.1 (u a s)).symm

variable (air : AIRConstraintSystem p (GaloisField p e) M C)
variable (P : Fin C → AIRConstraintPoly (GaloisField p e) M)
variable (tied : ∀ i, AIRConstraintEvaluatorTied (air.constraint i) (P i))
variable (rules : ∀ i, (P i).totalDegree ≤ air.reducedDegree + 1)
variable (sel : ∀ i, (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
variable (hw : airTraceSatisfiesOnH air g w H) (deg : ∀ i, (w i).degree < H.card)

include domain rules sel pos deg

/-- Canonical masked blocks, with either choice of coordinate query set. -/
theorem canonical_hvzk (reduced : air.reducedDegree = n + 1) :
    (honest g 1 both q beta early coins H (CanonicalIdeal.batchFreedom h hp n)
      (CanonicalIdeal.sourcePMF p e h hp M n)
      (fun a => CanonicalIdeal.polynomials air g hH ⟨a⟩ P tied w hw)).bind run =
    (simulator g 1 both q beta early coins H (CanonicalIdeal.batchFreedom h hp n)
      (fun a c => (CanonicalIdeal.openingPMF air g ((bounds a c).enlarged hg hH disj)
        ⟨a⟩ (canonicalBlockSize H.card h n) n hp).map ((bounds a c).narrow hg hH disj))).bind run := by
  have hr : ∀ i, (P i).totalDegree ≤ n + 2 := by simpa [reduced, Nat.add_assoc] using rules
  refine components g hg hH disj domain both q bounds beta early coins w run ?_
    (fun a => CanonicalIdeal.maskedComponents air g hH ⟨a⟩ P tied w hw) _
    (fun a => CanonicalIdeal.polynomials_degree air g hH ⟨a⟩ P tied hr sel pos w hw deg) ?_
  · have hcover := canonicalBlockSize_covers_witness H.card h n
    simp only [canonicalBlockSize] at hcover
    unfold CanonicalIdeal.batchFreedom
    omega
  · exact fun a c => canonical air g hg hH _ ((bounds a c).witness_size hg hH disj)
      ((bounds a c).mask_size hg hH disj) ⟨a⟩ P tied w hw

/-- Ordinary Lagrange decomposition with a full final coset. -/
theorem lagrange_hvzk (G : LagrangeCosetGeometry F n)
    (card : ∀ i, (G.cosets i).card = H.card) (reduced : air.reducedDegree = n + 1) :
    (honest g 1 both q beta early coins H (max ((n + 2) * h) hp)
      (LagrangeIdeal.sourcePMF p e h hp M n)
      (fun a => LagrangeIdeal.polynomials G air g hH ⟨a⟩ P tied w hw)).bind run =
    (simulator g 1 both q beta early coins H (max ((n + 2) * h) hp)
      (fun a c => (LagrangeIdeal.openingPMF G air g ((bounds a c).enlarged hg hH disj)
        ⟨a⟩ hp).map ((bounds a c).narrow hg hH disj))).bind run := by
  have hr : ∀ i, (P i).totalDegree ≤ n + 2 := by simpa [reduced, Nat.add_assoc] using rules
  refine components g hg hH disj domain both q bounds beta early coins w run ?_
    (fun a => LagrangeIdeal.maskedComponents G air g hH ⟨a⟩ P tied w hw) _
    (fun a => LagrangeIdeal.polynomials_degree G card air g hH ⟨a⟩ P tied hr sel pos w hw deg) ?_
  · have : h ≤ (n + 2) * h := by nlinarith
    omega
  · exact fun a c => lagrange air g hg hH _ ((bounds a c).witness_size hg hH disj)
      ((bounds a c).mask_size hg hH disj) ⟨a⟩ P tied w hw G

/-- Equation (18) uses the extra quotient in place of a final coset. The
batch parameter is the excess of the common degree bound over the trace size. -/
def extraFreedom (N h hp d : ℕ) := max (max h hp) ((d + 1) * h - N)

omit [Fact (e > 0)] domain rules sel pos deg in
lemma extraFreedom_eq (N h hp d : ℕ) :
    N + extraFreedom N h hp d = max (max (N + h) (N + hp)) ((d + 1) * h) := by
  unfold extraFreedom
  omega

/-- Interpolation on all n cosets plus the extra quotient. -/
theorem extra_hvzk (G : LagrangeCosetGeometry F n)
    (extra : G.Extra H.card) (reduced : air.reducedDegree = n) :
    (honest g 1 both q beta early coins H (extraFreedom H.card h hp n)
      (LagrangeIdeal.sourcePMF p e h hp M n)
      (fun a => LagrangeIdeal.polynomials G air g hH ⟨a⟩ P tied w hw)).bind run =
    (simulator g 1 both q beta early coins H (extraFreedom H.card h hp n)
      (fun a c => (LagrangeIdeal.openingPMF G air g ((bounds a c).enlarged hg hH disj)
        ⟨a⟩ hp).map ((bounds a c).narrow hg hH disj))).bind run := by
  have hr : ∀ i, (P i).totalDegree ≤ n + 1 := by simpa [reduced] using rules
  refine components g hg hH disj domain both q bounds beta early coins w run
    (k := extraFreedom H.card h hp n) ?_
    (fun a => LagrangeIdeal.maskedComponents G air g hH ⟨a⟩ P tied w hw) _ ?_ ?_
  · rw [extraFreedom_eq]
    omega
  · intro a s i
    rw [← Nat.cast_add, extraFreedom_eq]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (protocol1OraclePolynomials_degree w deg s.1 j).trans_le
        (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
    · rw [Fin.append_right]
      let u := canonicalAIRRandomizedWitness H w s.1
      let dq := AIRDerivedQuotient.ofSatisfaction air H g ⟨a⟩ P tied u
        (canonicalAIRRandomizedWitness_satisfies air g hH w hw s.1)
      have hu : ∀ j, (u j).natDegree < H.card + h :=
        canonicalAIRRandomizedWitness_natDegree_lt w s.1 deg pos
      have hq : dq.quotient.degree < (n * H.card + (n + 1) * h : ℕ) :=
        degree_le_natDegree.trans_lt (by exact_mod_cast
          dq.quotient_degree_lt_paper_budget air H g ⟨a⟩ P u h hr sel hu pos)
      exact (G.extra_masked_degree extra dq.quotient hq s.2 j).trans_le
        (by exact_mod_cast max_le_max (le_max_right _ _) le_rfl)
  · exact fun a c => lagrange air g hg hH _ ((bounds a c).witness_size hg hH disj)
      ((bounds a c).mask_size hg hH disj) ⟨a⟩ P tied w hw G

end Components
end ZkStarks.Coordinates
