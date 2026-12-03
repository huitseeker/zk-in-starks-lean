module
public import ZkStarks.Lemmas.LagrangeMasking
public section
@[expose] section

noncomputable section
open scoped BigOperators
open Polynomial

namespace ZkStarks

/-- Public decomposition domains and their normalized product-form selectors.
These hypotheses concern only the domains, without referring to a quotient or
its component polynomials. Multiplicative cosets supply such selectors. -/
structure LagrangeCosetGeometry (F : Type*) [Field F] (n : ℕ) where
  cosets : Fin (n + 1) → Finset F
  constants : Fin (n + 1) → F
  constants_ne_zero : ∀ i, constants i ≠ 0
  disjoint : ∀ i j, i ≠ j → Disjoint (cosets i) (cosets j)
  normalized : ∀ i x, x ∈ cosets i →
    (lagrangeSelectorPolynomial (fun j => Lagrange.nodal (cosets j) id)
      constants i).eval x = 1

namespace LagrangeCosetGeometry

variable {F : Type*} [Field F] {n : ℕ} (G : LagrangeCosetGeometry F n)

local instance : DecidableEq F := Classical.decEq F

def vanishing (i : Fin (n + 1)) : Polynomial F := Lagrange.nodal (G.cosets i) id

def selector (i : Fin (n + 1)) : Polynomial F :=
  lagrangeSelectorPolynomial G.vanishing G.constants i

lemma selector_eval_self (i : Fin (n + 1)) {x : F} (hx : x ∈ G.cosets i) :
    (G.selector i).eval x = 1 := G.normalized i x hx

lemma selector_eval_other {i j : Fin (n + 1)} (hij : i ≠ j)
    {x : F} (hx : x ∈ G.cosets j) : (G.selector i).eval x = 0 := by
  simp only [selector, lagrangeSelectorPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    (Lagrange.eval_nodal_at_node (v := (id : F → F)) hx), mul_zero]

lemma vanishing_eval_ne_zero (i : Fin (n + 1)) {x : F} (hx : x ∉ G.cosets i) :
    (G.vanishing i).eval x ≠ 0 :=
  Lagrange.eval_nodal_not_at_node (fun _ hy h => hx (h ▸ hy))

lemma vanishing_isCoprime {i j : Fin (n + 1)} (hij : i ≠ j) :
    IsCoprime (G.vanishing i) (G.vanishing j) := by
  classical
  unfold vanishing Lagrange.nodal
  apply IsCoprime.prod_left
  intro x hx
  apply IsCoprime.prod_right
  intro y hy
  have hxy : x ≠ y := fun h =>
    Finset.disjoint_left.mp (G.disjoint i j hij) hx (h ▸ hy)
  exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit

/-- The first `n` components interpolate the actual quotient on their cosets. -/
def firstComponents (q : Polynomial F) (i : Fin n) : Polynomial F :=
  Lagrange.interpolate (G.cosets i.castSucc) id q.eval

lemma firstComponents_eval (q : Polynomial F) (i : Fin n)
    {x : F} (hx : x ∈ G.cosets i.castSucc) : (G.firstComponents q i).eval x = q.eval x :=
  Lagrange.eval_interpolate_at_node q.eval (fun _ _ _ _ h => h) hx

lemma firstComponents_degree (q : Polynomial F) (i : Fin n) :
    (G.firstComponents q i).degree < (G.cosets i.castSucc).card :=
  Lagrange.degree_interpolate_lt q.eval (fun _ _ _ _ h => h)

def firstSum (q : Polynomial F) : Polynomial F :=
  ∑ i : Fin n, G.selector i.castSucc * G.firstComponents q i

def firstProduct : Polynomial F := ∏ i : Fin n, G.vanishing i.castSucc

lemma firstProduct_monic : G.firstProduct.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Lagrange.nodal_monic

lemma firstSum_eval (q : Polynomial F) (i : Fin n)
    {x : F} (hx : x ∈ G.cosets i.castSucc) : (G.firstSum q).eval x = q.eval x := by
  rw [firstSum, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · rw [Polynomial.eval_mul, G.selector_eval_self i.castSucc hx,
      G.firstComponents_eval q i hx, one_mul]
  · intro j _ hji
    rw [Polynomial.eval_mul, G.selector_eval_other (fun h => hji (Fin.castSucc_inj.mp h)) hx,
      zero_mul]
  · simp

lemma firstProduct_dvd_remainder (q : Polynomial F) :
    G.firstProduct ∣ q - G.firstSum q := by
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij =>
    G.vanishing_isCoprime (fun h => hij (Fin.castSucc_inj.mp h))) ?_
  · intro i _
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit
    · intro x hx
      apply Polynomial.dvd_iff_isRoot.mpr
      simp [Polynomial.eval_sub, G.firstSum_eval q i hx]

/-- The final component absorbs the entire remaining quotient. Its degree may
exceed the trace size when witness randomization raises the quotient degree. -/
def components (q : Polynomial F) : Fin (n + 1) → Polynomial F :=
  Fin.snoc (G.firstComponents q)
    (Polynomial.C (G.constants (Fin.last n))⁻¹ * ((q - G.firstSum q) /ₘ G.firstProduct))

lemma selector_last : G.selector (Fin.last n) =
    Polynomial.C (G.constants (Fin.last n)) * G.firstProduct := by
  unfold selector lagrangeSelectorPolynomial firstProduct
  congr 1
  apply mul_right_cancel₀ (show G.vanishing (Fin.last n) ≠ 0 from Lagrange.nodal_ne_zero)
  rw [Finset.prod_erase_mul _ _ (Finset.mem_univ _), Fin.prod_univ_castSucc]

/-- Every polynomial has the required decomposition. No degree bound on the
unrandomized quotient is assumed. -/
theorem decomposition (q : Polynomial F) :
    ∑ i, G.selector i * G.components q i = q := by
  have hdiv : G.firstProduct * ((q - G.firstSum q) /ₘ G.firstProduct) =
      q - G.firstSum q := by
    simpa [(Polynomial.modByMonic_eq_zero_iff_dvd G.firstProduct_monic).mpr
      (G.firstProduct_dvd_remainder q)] using
      Polynomial.modByMonic_add_div (q - G.firstSum q) G.firstProduct
  simp only [Fin.sum_univ_castSucc, components, Fin.snoc_castSucc, Fin.snoc_last]
  rw [G.selector_last]
  have hc : Polynomial.C (G.constants (Fin.last n)) *
      Polynomial.C (G.constants (Fin.last n))⁻¹ = (1 : Polynomial F) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ (G.constants_ne_zero _), Polynomial.C_1]
  calc
    _ = G.firstSum q + G.firstProduct * ((q - G.firstSum q) /ₘ G.firstProduct) := by
      congr 1
      simp only [mul_comm, mul_left_comm, hc, one_mul]
    _ = q := by rw [hdiv]; ring

lemma firstProduct_natDegree (N : ℕ) (hcard : ∀ i, (G.cosets i).card = N) :
    G.firstProduct.natDegree = n * N := by
  simp [firstProduct, vanishing,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Lagrange.nodal_monic), hcard]

lemma selector_degree (N : ℕ) (hcard : ∀ i, (G.cosets i).card = N)
    (i : Fin (n + 1)) : (G.selector i).degree = (n * N : ℕ) := by
  rw [selector, lagrangeSelectorPolynomial, Polynomial.degree_C_mul (G.constants_ne_zero i)]
  have hmonic : (∏ j ∈ Finset.univ.erase i, G.vanishing j).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Lagrange.nodal_monic)
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]
  simp [vanishing, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Lagrange.nodal_monic), hcard]

lemma firstSum_degree (q : Polynomial F) (N : ℕ)
    (hcard : ∀ i, (G.cosets i).card = N) : (G.firstSum q).degree < ((n + 1) * N : ℕ) :=
  (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => by
      have hi := G.firstComponents_degree q i
      rw [hcard] at hi
      calc
        (G.selector i.castSucc * G.firstComponents q i).degree =
            (n * N : ℕ) + (G.firstComponents q i).degree := by
          rw [Polynomial.degree_mul, G.selector_degree N hcard]
        _ < (n * N : ℕ) + (N : WithBot ℕ) := WithBot.add_lt_add_left WithBot.coe_ne_bot hi
        _ = ((n + 1) * N : ℕ) := by push_cast; ring)

/-- The final component has precisely the larger degree budget needed for the
zero-knowledge quotient. The first components retain degree below `N`. -/
theorem components_last_degree (q : Polynomial F) (N extra : ℕ)
    (hcard : ∀ i, (G.cosets i).card = N)
    (hq : q.degree < ((n + 1) * N + extra : ℕ)) :
    (G.components q (Fin.last n)).degree < (N + extra : ℕ) := by
  have hs : (G.firstSum q).degree < ((n + 1) * N + extra : ℕ) :=
    (G.firstSum_degree q N hcard).trans_le (by exact_mod_cast Nat.le_add_right _ _)
  have hnum : (q - G.firstSum q).degree < ((n + 1) * N + extra : ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt hq hs)
  simp only [components, Fin.snoc_last]
  rw [Polynomial.degree_C_mul (inv_ne_zero (G.constants_ne_zero _))]
  by_cases hz : (q - G.firstSum q) /ₘ G.firstProduct = 0
  · rw [hz, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hnonzero : q - G.firstSum q ≠ 0 := by
    intro h
    exact hz (by rw [h, Polynomial.zero_divByMonic])
  have hge : G.firstProduct.degree ≤ (q - G.firstSum q).degree :=
    le_of_not_gt (fun h => hz ((Polynomial.divByMonic_eq_zero_iff G.firstProduct_monic).mpr h))
  have hnat : G.firstProduct.natDegree ≤ (q - G.firstSum q).natDegree :=
    Polynomial.natDegree_le_natDegree hge
  rw [Polynomial.degree_eq_natDegree hnonzero] at hnum
  rw [Polynomial.degree_eq_natDegree hz, Polynomial.natDegree_divByMonic _ G.firstProduct_monic,
    G.firstProduct_natDegree N hcard]
  rw [G.firstProduct_natDegree N hcard] at hnat
  have hbound : (q - G.firstSum q).natDegree < (n + 1) * N + extra := by
    exact_mod_cast hnum
  rw [Nat.add_mul, one_mul] at hbound
  exact_mod_cast (show (q - G.firstSum q).natDegree - n * N < N + extra by omega)

/-- The full masked component family fits the paper's common degree budget.
The final component accounts for both the enlarged quotient and free masks. -/
theorem maskedComponents_degree (q : Polynomial F) (N extra hp : ℕ)
    (hcard : ∀ i, (G.cosets i).card = N) (hq : q.degree < ((n + 1) * N + extra : ℕ))
    (t : Fin n → Polynomial.degreeLT F hp) (i : Fin (n + 1)) :
    (lagrangeMaskPolynomials G.vanishing G.constants (G.components q)
      (fun j => (t j).val) i).degree < (N + max extra hp : ℕ) := by
  have hmask (j : Fin (n + 1)) (u : Polynomial F) (hu : u.degree < hp) :
      (G.vanishing j * u).degree < (N + hp : ℕ) := by
    simpa only [Polynomial.degree_mul, vanishing, Lagrange.degree_nodal, hcard, Nat.cast_add] using
      WithBot.add_lt_add_left (x := (↑N : WithBot ℕ)) WithBot.coe_ne_bot hu
  have hsum : (Polynomial.C ((G.constants (Fin.last n))⁻¹) *
      ∑ j : Fin n, Polynomial.C (G.constants j.castSucc) * (t j).val).degree < hp := by
    rw [Polynomial.degree_C_mul (inv_ne_zero (G.constants_ne_zero _))]
    exact (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ => by
        simpa [Polynomial.degree_C_mul (G.constants_ne_zero _)] using
          Polynomial.mem_degreeLT.mp (t j).property)
  have hright : (N + hp : ℕ) ≤ (N + max extra hp : WithBot ℕ) := by
    exact_mod_cast Nat.add_le_add_left (le_max_right extra hp) N
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [lagrangeMaskPolynomials, Fin.snoc_last, Nat.cast_add] using
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt
        ((G.components_last_degree q N extra hcard hq).trans_le
          (by exact_mod_cast Nat.add_le_add_left (le_max_left extra hp) N))
        ((hmask _ _ hsum).trans_le hright))
  · simpa only [lagrangeMaskPolynomials, Fin.snoc_castSucc, Nat.cast_add] using
      (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (by
        have hj := G.firstComponents_degree q j
        rw [hcard] at hj
        simpa only [components, Fin.snoc_castSucc] using
          hj.trans_le (by exact_mod_cast Nat.le_add_right N (max extra hp)))
      ((hmask _ _ (Polynomial.mem_degreeLT.mp (t j).property)).trans_le hright))

theorem masked_decomposition (q : Polynomial F) (t : Fin n → Polynomial F) :
    ∑ i, G.selector i *
      lagrangeMaskPolynomials G.vanishing G.constants (G.components q) t i = q := by
  change (∑ i, lagrangeSelectorPolynomial G.vanishing G.constants i *
    lagrangeMaskPolynomials G.vanishing G.constants (G.components q) t i) = q
  rw [lagrangeMaskPolynomials_preserves_decomposition _ _ _ _ (G.constants_ne_zero _)]
  exact G.decomposition q

end LagrangeCosetGeometry
end ZkStarks
