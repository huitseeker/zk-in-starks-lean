module
public import ZkStarks.Theorems.CoordinateProtocol
public section
@[expose] section

noncomputable section
open MvPolynomial
open scoped Classical
namespace ZkStarks.Auxiliary

variable {p e M N c : ℕ} [Fact p.Prime] [Fact (e > 0)]
local notation "F" => GaloisField p e
local notation "ι" => algebraMap (ZMod p) F
local notation "B" => Coordinates.basis p e

/-- Replace only the extension columns. The same basis serves both rows. -/
def row (v : Fin (M + e * N) → AIRConstraintVar (M + e * N)) :
    Fin (M + N) → AIRConstraintPoly F (M + e * N) :=
  Fin.append (fun i => X (v (i.castAdd _))) fun j =>
    ∑ k : Fin e, X (v (Fin.natAdd M (finProdFinEquiv (k, j)))) * C (B k)

def subst : AIRConstraintVar (M + N) → AIRConstraintPoly F (M + e * N)
  | .selector => X .selector
  | .currentWitness i => row .currentWitness i
  | .nextWitness i => row .nextWitness i

private lemma linear (v : AIRConstraintVar (M + N)) :
    (subst (p := p) (e := e) v).totalDegree ≤ 1 := by
  have hr (r : Fin (M + e * N) → AIRConstraintVar (M + e * N)) (i : Fin (M + N)) :
      (row (p := p) r i).totalDegree ≤ 1 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [row]
    · rw [row, Fin.append_right]
      exact totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (by simp)
  cases v with
  | selector => simp [subst]
  | currentWitness i => exact hr _ i
  | nextWitness i => exact hr _ i

/-- One base-field constraint per basis coordinate of the substituted polynomial. -/
def expand (P : AIRConstraintPoly F (M + N)) (k : Fin e) :
    AIRConstraintPoly (ZMod p) (M + e * N) :=
  let R := aeval (subst (p := p) (e := e)) P
  ∑ m ∈ R.support, monomial m ((B).coord k (R.coeff m))

/-- Linear substitution and coordinate projection cannot raise total degree. -/
theorem expand_degree (P : AIRConstraintPoly F (M + N)) (k : Fin e) :
    (expand P k).totalDegree ≤ P.totalDegree := by
  apply le_trans (b := (aeval (subst (p := p) (e := e)) P).totalDegree)
  · unfold expand
    exact totalDegree_finsetSum_le fun m hm =>
      (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  conv_lhs => rw [as_sum P, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (m i) (linear (p := p) (e := e) i))

private lemma expand_eval (P : AIRConstraintPoly F (M + N)) (k : Fin e)
    (x : AIRConstraintVar (M + e * N) → ZMod p) :
    aeval (ι ∘ x) (MvPolynomial.map ι (expand P k)) =
      ι ((B).coord k (aeval (ι ∘ x) (aeval (subst (p := p) (e := e)) P))) := by
  rw [aeval_eq_eval, ← map_eval]
  apply congrArg ι
  conv_rhs => rw [eval_eq, map_sum]
  simp only [expand, map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Function.comp_apply, Finsupp.prod, ← map_pow, ← map_prod]
  rw [mul_comm _ (ι _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The auxiliary trace contains e base columns for each extension column. -/
def columns (u : Fin N → Polynomial F) (i : Fin (e * N)) : Polynomial (ZMod p) :=
  let (k, j) := finProdFinEquiv.symm i
  Coordinates.project ((B).coord k) (u j)

theorem columns_degree (w : Fin M → Polynomial (ZMod p)) (u : Fin N → Polynomial F)
    {n : ℕ} (hw : ∀ i, (w i).degree < n) (hu : ∀ j, (u j).degree < n)
    (i : Fin (M + e * N)) : (Fin.append w (columns u) i).degree < n := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hw j
  · rw [Fin.append_right]
    exact (Coordinates.degree_project _ _).trans_lt (hu _)

omit [Fact (e > 0)] in
private lemma eval_project (l : F →ₗ[ZMod p] ZMod p) (f : Polynomial F) (x : ZMod p) :
    (Coordinates.project l f).eval x = l (f.eval (ι x)) := by
  rw [Coordinates.project, Polynomial.eval_eq_sum (p := f)]
  simp only [Polynomial.sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_pow, mul_comm _ (ι _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable (w : Fin M → Polynomial (ZMod p)) (u : Fin N → Polynomial (GaloisField p e))

/-- Values of the original mixed trace on a base-field row. -/
def mixed (x : ZMod p) : Fin (M + N) → F :=
  Fin.append (fun i => ι ((w i).eval x)) (fun j => (u j).eval (ι x))

private lemma row_eval (x : ZMod p) (v : Fin (M + e * N) → AIRConstraintVar (M + e * N))
    (a : AIRConstraintVar (M + e * N) → ZMod p)
    (ha : ∀ i, a (v i) = (Fin.append w (columns u) i).eval x) (i : Fin (M + N)) :
    aeval (ι ∘ a) (row (p := p) v i) = mixed w u x i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [row, mixed, Fin.append_left, aeval_X, Function.comp_apply, ha]
  · simp only [row, mixed, Fin.append_right, map_sum, map_mul, aeval_X, aeval_C,
      Function.comp_apply, ha, columns, Equiv.symm_apply_apply, eval_project]
    simpa only [Module.Basis.coord_apply, Algebra.smul_def, Algebra.algebraMap_self_apply] using
      (B).sum_repr ((u j).eval (ι x))

variable (P : Fin c → AIRConstraintPoly (GaloisField p e) (M + N))
variable (s : Fin c → Polynomial (ZMod p)) (d : ℕ)

/-- Protocol 3 evaluates the base constraints in the ambient field. -/
def poly (i : Fin (e * c)) : AIRConstraintPoly F (M + e * N) :=
  let (k, j) := finProdFinEquiv.symm i
  MvPolynomial.map ι (expand (P j) k)

def system : AIRConstraintSystem p F (M + e * N) (e * c) where
  selector i := s (finProdFinEquiv.symm i).2
  constraint i := ⟨airConstraintPolyEval (poly P i)⟩
  reducedDegree := d

theorem tied (i : Fin (e * c)) :
    AIRConstraintEvaluatorTied ((system P s d).constraint i) (poly P i) :=
  ⟨fun _ _ _ _ => rfl⟩

theorem rules (hP : ∀ j, (P j).totalDegree ≤ d + 1) (i : Fin (e * c)) :
    (poly P i).totalDegree ≤ (system P s d).reducedDegree + 1 := by
  unfold poly
  rw [totalDegree, support_map_of_injective _ (ι).injective]
  exact (expand_degree _ _).trans (hP _)

private lemma eval_constraint (g x : ZMod p) (j : Fin c) (k : Fin e) :
    let air := system P s d
    let i := finProdFinEquiv (k, j)
    let t := Fin.append w (columns u)
    (air.constraint i).eval (ι x) (selectorEval air i (ι x))
      (witnessEvalAt t (ι x)) (shiftedWitnessEvalAt g t (ι x)) =
    ι ((B).coord k (airConstraintPolyEval (P j) (ι x) (ι ((s j).eval x))
      (mixed w u x) (mixed w u (g * x)))) := by
  let t := Fin.append w (columns u)
  let a : AIRConstraintVar (M + e * N) → ZMod p
    | .selector => (s j).eval x
    | .currentWitness i => (t i).eval x
    | .nextWitness i => (t i).eval (g * x)
  simp only [system, poly, selectorEval, Equiv.symm_apply_apply, airConstraintPolyEval,
    shiftedWitnessEvalAt, witnessEvalAt, embedBasePoint, ← map_mul, Polynomial.eval₂_at_apply]
  refine Eq.trans ?_ ((expand_eval (P j) k a).trans ?_)
  · apply congrArg (fun f => aeval f _)
    funext v
    cases v <;> rfl
  · rw [comp_aeval_apply]
    apply congrArg ι
    apply congrArg ((B).coord k)
    apply congrArg (fun f => aeval f (P j))
    funext v
    cases v with
    | selector => exact aeval_X _ _
    | currentWitness i => exact row_eval w u x .currentWitness a (fun _ => rfl) i
    | nextWitness i => exact row_eval w u (g * x) .nextWitness a (fun _ => rfl) i

/-- For each fixed public challenge, vanishing on H is equivalent to
vanishing of every coordinate constraint on the expanded trace. -/
theorem satisfies_iff (g : ZMod p) (H : Finset (ZMod p)) :
    airTraceSatisfiesOnH (system P s d) g (Fin.append w (columns u)) H ↔
      ∀ j x, x ∈ H → airConstraintPolyEval (P j) (ι x) (ι ((s j).eval x))
        (mixed w u x) (mixed w u (g * x)) = 0 := by
  constructor
  · intro h j x hx
    apply (B).repr.injective
    ext k
    rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply]
    apply (ι).injective
    rw [map_zero, ← eval_constraint w u P s d g x j k]
    exact h _ ⟨ι x, Finset.mem_image_of_mem (embedBasePoint (K := F)) hx⟩
  · intro h i x
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp x.property
    rw [← he, embedBasePoint, eval_constraint w u P s d g x j k, h j x hx, map_zero, map_zero]

end ZkStarks.Auxiliary
