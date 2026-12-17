module
public import VersoManual
public import ZkStarks
public import ZkStarksCompare.Layout
public section
@[expose] section

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.deepTerms true

-- Verso generates range-free syntax in this proof-free document. Mathlib's
-- tactic-suggestion linters cannot inspect it, so only those linters are disabled.
set_option linter.tacticAnalysis false
set_option linter.tacticAnalysis.introMerge false
set_option linter.tacticAnalysis.rwMerge false
set_option linter.tacticAnalysis.mergeWithGrind false
set_option linter.tacticAnalysis.terminalToGrind false
set_option linter.tacticAnalysis.omegaToLia false
set_option linter.tacticAnalysis.regressions.linarithToGrind false
set_option linter.tacticAnalysis.regressions.omegaToLia false
set_option linter.tacticAnalysis.regressions.ringToGrind false
#doc (Manual) "Paper claim ledger" =>

This chapter follows the paper's section and statement order. Each item
shows its coverage status, source locator, scope, paper text, and exact
Lean declarations. The signatures and printed definitions below are checked by Lean.

The ledger contains `69` items. Of these, `56` are checked,
`10` are documented, `0` are gaps, and
`3` are excluded. Formal coverage is `56/56`.
This fraction counts checked rows among rows marked checked or gap. It does
not count documented rows or measure how much of each mathematical claim is proved.

Span's native environment inventory reports `24` paper objects,
`22` fully formalized matches, and `91.7%` coverage.
Its `36` alignment entries include `22` coherent,
`0` paper-only, `12` Lean-only, and `2` incoherent spans.
The curated ledger also tracks supporting equations, section containers, and
unlabeled claims. Local regeneration writes native Span diagnostics to
`build/span/compare.txt` and `build/span/stats.json` for separate inspection.

# BSCR randomization and extension fields

## BSCR randomization and extension fields

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:BSCR`.

This is a section container. Its protocols, formulas, lemmas, remarks, and theorem have separate ledger entries.

:::

::::claimComparison
:::paperColumn
Paper statement

BSCR randomization and extension fields

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Protocol 1 (Toy IOP using FRI)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `prot:toy`.

The verifier can draw with replacement and keep the full tuple in its coins. For Protocol 2, `firstOccurrence` enumerates each distinct point once, in order of first appearance. The same witness polynomials supply the openings and the batch.

:::

::::claimComparison
:::paperColumn
Paper statement

Let $`F` be an extension field of $`\mathbb F_p`, of degree $`e = [F:\mathbb F_p]`, and take $`h\leq |H|` satisfying

$$`e\cdot n_F + n_D \leq h,`

where $`n_F, n_D\geq 1` are the number of DEEP queries and FRI queries, respectively, as used below. The oracles are the values of the respective polynomials over $`D`.

* Given polynomials

$$`w_1(X),\ldots, w_M(X)\in \mathbb F_p[X]^{\lt |H|},`

the prover samples $`r_i(X)\leftarrow \mathbb F_p[X]^{\lt  h}`, $`i=1,\ldots, M`, and sends the oracles for

$$`\hat w_i(X) = w_i(X) + v_H(X) \cdot r_i(X),`

$`i= 1, \ldots, M`, to the verifier.

* The verifier samples $`n_F\geq 1` queries $`z_1, \ldots z_{n_F}\leftarrow F\setminus (D\cup H)` and sends them to the prover, which responds with the values

$$`\vec v_{i,F} = \hat w_i(z)|_{z\in Q_F} \in F^{Q_F}`

for every $`i=1, \ldots, M`, where $`Q_F = \{z_1,\ldots, z_{n_F}\}`. Then, the prover and verifier run Protocol 2 with $`n_D` query rounds on the DEEP quotients of $`\hat w_1(X), \ldots, \hat w_M(X)` with respect to the claims $`\vec v_{i,F}`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_2_1)
#check ZkStarks.Protocol1Ideal.honestLaw
```

```leanOutput lean_output_2_1
ZkStarks.Protocol1Ideal.honestLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin (queries c).Q_F.card ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e)
  (coins : PMF Coins) (w : Fin M → Polynomial (ZMod p)) : PMF (ZkStarks.Protocol1Ideal.View queries)
```

```lean -show (name := lean_output_2_2)
#check ZkStarks.Protocol1Ideal.simulatorLaw
```

```leanOutput lean_output_2_2
ZkStarks.Protocol1Ideal.simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin (queries c).Q_F.card ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e)
  (coins : PMF Coins) : PMF (ZkStarks.Protocol1Ideal.View queries)
```

```lean -show (name := lean_output_2_3)
#check ZkStarks.Protocol1Ideal.honestLaw_eq_simulatorLaw
```

```leanOutput lean_output_2_3
ZkStarks.Protocol1Ideal.honestLaw_eq_simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin (queries c).Q_F.card ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e)
  (coins : PMF Coins) (hbudget : e * n_F + n_D ≤ h)
  (hsafe :
    ∀ (c : Coins) (x : ↥(queries c).Q_D) (j : Fin (queries c).Q_F.card),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ↑((points c) j))
  (w : Fin M → Polynomial (ZMod p)) (hw : ∀ (i : Fin M), (w i).degree < ↑H.card) :
  ZkStarks.Protocol1Ideal.honestLaw queries points lambda coins w =
    ZkStarks.Protocol1Ideal.simulatorLaw queries points lambda coins
```

```lean -show (name := lean_output_2_4)
#check ZkStarks.IdealOraclePMF.draws_mass
```

```leanOutput lean_output_2_4
ZkStarks.IdealOraclePMF.draws_mass.{u_2} {A : Type u_2} {n : ℕ} (S : Finset A) [Nonempty ↥S] (z : Fin n → ↥S) :
  (ZkStarks.IdealOraclePMF.draws S n) z = (↑S.card)⁻¹ ^ n
```

```lean -show (name := lean_output_2_5)
#check ZkStarks.IdealOraclePMF.support_card
```

```leanOutput lean_output_2_5
ZkStarks.IdealOraclePMF.support_card.{u_2} {A : Type u_2} [DecidableEq A] {n : ℕ} (z : Fin n → A) :
  (ZkStarks.IdealOraclePMF.support z).card ≤ n
```

```lean -show (name := lean_output_2_6)
#check ZkStarks.IdealOraclePMF.ordered_surjective
```

```leanOutput lean_output_2_6
ZkStarks.IdealOraclePMF.ordered_surjective.{u_2} {A : Type u_2} [DecidableEq A] {n : ℕ} (z : Fin n → A) :
  Function.Surjective (ZkStarks.IdealOraclePMF.ordered z)
```

```lean -show (name := lean_output_2_7)
#check ZkStarks.IdealOraclePMF.firstOccurrence
```

```leanOutput lean_output_2_7
ZkStarks.IdealOraclePMF.firstOccurrence.{u_2} {A : Type u_2} [DecidableEq A] {n : ℕ} (z : Fin n → A) :
  Fin (ZkStarks.IdealOraclePMF.support z).card ≃ ↥(ZkStarks.IdealOraclePMF.support z)
```

Lean context

```lean -show (name := lean_context_2_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_2_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_2_2)
#print ZkStarks.Protocol1Ideal.View
```

```leanOutput lean_context_2_2
@[reducible, expose] def ZkStarks.Protocol1Ideal.View.{u_1} : {p e : ℕ} →
  [inst : Fact (Nat.Prime p)] →
    [inst_1 : Fact (e > 0)] →
      {H : Finset (ZMod p)} →
        {h n_F n_D : ℕ} →
          {M : ℕ} → {Coins : Type u_1} → (Coins → ZkStarks.QuerySet' p e H h n_F n_D) → Type (max u_1 0) :=
fun {p e} [Fact (Nat.Prime p)] [Fact (e > 0)] {H} {h n_F n_D M} {Coins} queries =>
  (c : Coins) × ZkStarks.Protocol1Ideal.Observation queries c × ZkStarks.MaskBatchTranscript p e (queries c).Q_D
```

```lean -show (name := lean_context_2_3)
#check ZkStarks.IdealOraclePMF.draws
```

```leanOutput lean_context_2_3
ZkStarks.IdealOraclePMF.draws.{u_2} {A : Type u_2} (S : Finset A) [Nonempty ↥S] (n : ℕ) : PMF (Fin n → ↥S)
```

```lean -show (name := lean_context_2_4)
#check ZkStarks.IdealOraclePMF.support
```

```leanOutput lean_context_2_4
ZkStarks.IdealOraclePMF.support.{u_2} {A : Type u_2} [DecidableEq A] {n : ℕ} (z : Fin n → A) : Finset A
```

:::
::::

## Protocol 1 masking budget

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:size:S`, PDF Equation (1).

The inequality `e * n_F + n_D ≤ h` is an explicit hypothesis used by both the mixed-query opening law and the coupled Protocol 1 simulation theorem.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`e\cdot n_F + n_D \leq h,`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_3_1)
#check ZkStarks.lemma1_extension_field_evaluation
```

```leanOutput lean_output_3_1
ZkStarks.lemma1_extension_field_evaluation {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {h M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H h n_F n_D) (hbudget : e * n_F + n_D ≤ h)
  (w w' : Fin M → Polynomial (ZMod p)) :
  (∀ (i : Fin M),
      ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure H (w i) (ZkStarks.toyWitnessQuerySet qs) h =
        MeasureTheory.Measure.map (ZkStarks.Prob.EvaluationRange.inclusion (ZkStarks.toyWitnessQuerySet qs) h)
          (ZkStarks.Prob.uniformEvaluationRangeProbabilityMeasure (ZkStarks.toyWitnessQuerySet qs) h)) ∧
    ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure H w (ZkStarks.toyWitnessQuerySet qs) h =
      ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure H w' (ZkStarks.toyWitnessQuerySet qs) h
```

```lean -show (name := lean_output_3_2)
#check ZkStarks.Protocol1Ideal.honestLaw_eq_simulatorLaw
```

```leanOutput lean_output_3_2
ZkStarks.Protocol1Ideal.honestLaw_eq_simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin (queries c).Q_F.card ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e)
  (coins : PMF Coins) (hbudget : e * n_F + n_D ≤ h)
  (hsafe :
    ∀ (c : Coins) (x : ↥(queries c).Q_D) (j : Fin (queries c).Q_F.card),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ↑((points c) j))
  (w : Fin M → Polynomial (ZMod p)) (hw : ∀ (i : Fin M), (w i).degree < ↑H.card) :
  ZkStarks.Protocol1Ideal.honestLaw queries points lambda coins w =
    ZkStarks.Protocol1Ideal.simulatorLaw queries points lambda coins
```

Lean context

```lean -show (name := lean_context_3_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_3_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_3_2)
#check ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure
```

```leanOutput lean_context_3_2
ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  (H : Finset (ZMod p)) (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] : MeasureTheory.Measure (ZkStarks.Prob.EvaluationSpace Q)
```

```lean -show (name := lean_context_3_3)
#check ZkStarks.toyWitnessQuerySet
```

```leanOutput lean_context_3_3
ZkStarks.toyWitnessQuerySet {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
  (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) : Finset (GaloisField p e)
```

```lean -show (name := lean_context_3_4)
#check ZkStarks.Prob.EvaluationRange.inclusion
```

```leanOutput lean_context_3_4
ZkStarks.Prob.EvaluationRange.inclusion {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  (Q : Finset (GaloisField p e)) (h : ℕ) : ZkStarks.Prob.EvaluationRange Q h → ZkStarks.Prob.EvaluationSpace Q
```

:::
::::

## Protocol 1 randomized witness formula

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:toy:randomized-witness`.

This support row shows the paper formula for the randomized witness evaluations used by Lemma 1.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\hat w_i(X) = w_i(X) + v_H(X) \cdot r_i(X),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_4_1)
#check ZkStarks.Prob.randomizedWitnessEval
```

```leanOutput lean_output_4_1
ZkStarks.Prob.randomizedWitnessEval {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (w r : Polynomial (ZMod p)) (q : GaloisField p e) : GaloisField p e
```

```lean -show (name := lean_output_4_2)
#check ZkStarks.Prob.randomizedWitnessEvaluationFun
```

```leanOutput lean_output_4_2
ZkStarks.Prob.randomizedWitnessEvaluationFun {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) : Polynomial (ZMod p) → ZkStarks.Prob.EvaluationSpace Q
```

Lean context

```lean -show (name := lean_context_4_1)
#print ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_4_1
@[expose] def ZkStarks.Prob.EvaluationSpace : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] → {e : ℕ} → [Fact (e > 0)] → Finset (GaloisField p e) → Type :=
fun {p} [Fact (Nat.Prime p)] {e} [Fact (e > 0)] Q => ↥(ZkStarks.Prob.galoisClosure Q) → GaloisField p e
```

:::
::::

## Protocol 2 (FRI batch evaluation proof with zk)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `prot:batchFRI`.

Equation (2) includes one divided difference per polynomial and distinct query point. The number of claims can depend on the verifier's draws. Lemma 2 gives the same masked batch law for the simulator's interpolants. Remark 1 covers the split and first-fold reads.

:::

::::claimComparison
:::paperColumn
Paper statement

Given oracles for $`\hat w_i(X) \in \mathbb F_p[X]^{\lt |H| + h}`, $`i=1,\ldots,M`, and evaluation claims

$$`\vec v_{i,F} = \hat w_i(z)|_{z\in Q_F}, \qquad Q_F = \{z_1,\ldots, z_{|Q_F|}\},`

where $`Q_F \subset F\setminus (D\cup H)` and $`|Q_F|\leq n_F`. We write $`v_i(z_j)` for the entry of $`\vec v_{i,F}` indexed by $`z_j`.

* The prover samples a mask polynomial $`R(X)\leftarrow F[X]^{\lt |H| + h - 1}` and sends its oracle to the verifier, which responds with a batching randomness $`\lambda \leftarrow F`.

* The prover provides the coefficient split $`h_0(X), h_1(X)\in F[X]^{\lt |H|}` of the masked batch, defined below, subject to

$$`\begin{aligned} h(X) &= h_0(X) + X^{h-1}\cdot h_1(X) \\ &= R(X) + \sum_{i=1}^M \lambda^{|Q_F|\cdot (i-1)} \cdot \sum_{j = 1}^{|Q_F|} \lambda^{j} \cdot \frac{\hat w_i(X) - v_i(z_j)}{X - z_j}, \end{aligned}`

and both prover and verifier run FRI on $`h_0(X), h_1(X)` for $`\mathsf{RS}[F, D, |H|]` with $`n_D` query rounds. In each query round the verifier reads $`R` and the $`\hat w_i` only at the sampled position $`x\in D`, where it checks (2). It reads $`h_0` and $`h_1` at $`x` and at every other position folded with $`x` in the first FRI step.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_5_1)
#check ZkStarks.protocol2ClaimBatch
```

```leanOutput lean_output_5_1
ZkStarks.protocol2ClaimBatch.{u_1, u_2} {F : Type u_1} {I : Type u_2} [Field F] [Fintype I] {m : ℕ} (lambda : F)
  (family : I → Fin m) (points : I → F) (polynomials : Fin m → Polynomial F) : Polynomial F
```

```lean -show (name := lean_output_5_2)
#check ZkStarks.protocol2ClaimSurrogates
```

```leanOutput lean_output_5_2
ZkStarks.protocol2ClaimSurrogates.{u_1} {F : Type u_1} [Field F] {m : ℕ} (Q : Fin m → Finset F)
  (values : (i : Fin m) → ↥(Q i) → F) (i : Fin m) : Polynomial F
```

```lean -show (name := lean_output_5_3)
#check ZkStarks.protocol2ClaimMaskLaw_eq
```

```leanOutput lean_output_5_3
ZkStarks.protocol2ClaimMaskLaw_eq.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg m : ℕ}
  {I : Type u_1} [Fintype I] (Q_D : Finset (ZMod p)) (lambda : GaloisField p e) (family : I → Fin m)
  (points : I → GaloisField p e) (polynomials polynomials' : Fin m → Polynomial (GaloisField p e))
  (hdegree : ∀ (i : Fin m), (polynomials i).degree < ↑H.card + ↑hdeg)
  (hdegree' : ∀ (i : Fin m), (polynomials' i).degree < ↑H.card + ↑hdeg)
  (hsafe : ∀ (x : ↥Q_D) (j : I), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (hdeep :
    ∀ (j : I),
      Polynomial.eval (points j) (polynomials (family j)) = Polynomial.eval (points j) (polynomials' (family j)))
  (hfri :
    ∀ (i : Fin m) (x : ↥Q_D),
      Polynomial.eval ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (polynomials i) =
        Polynomial.eval ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (polynomials' i)) :
  ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D
      (ZkStarks.protocol2ClaimBatch lambda family points polynomials) =
    ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D
      (ZkStarks.protocol2ClaimBatch lambda family points polynomials')
```

```lean -show (name := lean_output_5_4)
#check ZkStarks.IdealOraclePMF.honestLaw_eq_simulatorLaw
```

```leanOutput lean_output_5_4
ZkStarks.IdealOraclePMF.honestLaw_eq_simulatorLaw.{u_2, u_3, u_4, u_5, u_6} {p e : ℕ} [Fact (Nat.Prime p)]
  [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg m : ℕ} {S : Type u_2} {Early : Type u_3} {Coins : Type u_4}
  {V : Early → Coins → Type u_5} {J : Early → Coins → Type u_6} [(a : Early) → (c : Coins) → Fintype (J a c)]
  (Q : Early → Coins → Fin m → Finset (GaloisField p e)) (QD : Early → Coins → Finset (ZMod p))
  (lambda : Early → Coins → GaloisField p e) (family : (a : Early) → (c : Coins) → J a c → Fin m)
  (points : (a : Early) → (c : Coins) → J a c → GaloisField p e)
  (hQ : ∀ (a : Early) (c : Coins) (i : Fin m), (Q a c i).card ≤ H.card + hdeg)
  (hpoints : ∀ (a : Early) (c : Coins) (j : J a c), points a c j ∈ Q a c (family a c j))
  (hQD : ∀ (a : Early) (c : Coins) (i : Fin m), ∀ x ∈ QD a c, (algebraMap (ZMod p) (GaloisField p e)) x ∈ Q a c i)
  (hsafe :
    ∀ (a : Early) (c : Coins) (x : ↥(QD a c)) (j : J a c), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points a c j)
  (source : PMF S) (early : PMF Early) (coins : Early → PMF Coins) (observe : (a : Early) → (c : Coins) → S → V a c)
  (polynomials : Early → S → Fin m → Polynomial (GaloisField p e)) (openings : (a : Early) → (c : Coins) → PMF (V a c))
  (values : (a : Early) → (c : Coins) → V a c → (i : Fin m) → ↥(Q a c i) → GaloisField p e)
  (hdegree : ∀ (a : Early) (s : S) (i : Fin m), (polynomials a s i).degree < ↑H.card + ↑hdeg)
  (hvalues :
    ∀ (a : Early) (c : Coins) (s : S) (i : Fin m) (z : ↥(Q a c i)),
      Polynomial.eval (↑z) (polynomials a s i) = values a c (observe a c s) i z)
  (hopenings : ∀ (a : Early) (c : Coins), PMF.map (observe a c) source = openings a c) :
  ZkStarks.IdealOraclePMF.honestLaw QD lambda family points source early coins observe polynomials =
    ZkStarks.IdealOraclePMF.simulatorLaw Q QD lambda family points early coins openings values
```

Lean context

```lean -show (name := lean_context_5_1)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure
```

```leanOutput lean_context_5_1
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  MeasureTheory.Measure (ZkStarks.MaskBatchTranscript p e Q_D)
```

```lean -show (name := lean_context_5_2)
#check ZkStarks.IdealOraclePMF.honestLaw
```

```leanOutput lean_context_5_2
ZkStarks.IdealOraclePMF.honestLaw.{u_2, u_3, u_4, u_5, u_6} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m : ℕ} {S : Type u_2} {Early : Type u_3} {Coins : Type u_4} {V : Early → Coins → Type u_5}
  {J : Early → Coins → Type u_6} [(a : Early) → (c : Coins) → Fintype (J a c)] (QD : Early → Coins → Finset (ZMod p))
  (lambda : Early → Coins → GaloisField p e) (family : (a : Early) → (c : Coins) → J a c → Fin m)
  (points : (a : Early) → (c : Coins) → J a c → GaloisField p e) (source : PMF S) (early : PMF Early)
  (coins : Early → PMF Coins) (observe : (a : Early) → (c : Coins) → S → V a c)
  (polynomials : Early → S → Fin m → Polynomial (GaloisField p e)) : PMF (ZkStarks.IdealOraclePMF.View QD V)
```

```lean -show (name := lean_context_5_3)
#check ZkStarks.IdealOraclePMF.simulatorLaw
```

```leanOutput lean_context_5_3
ZkStarks.IdealOraclePMF.simulatorLaw.{u_3, u_4, u_5, u_6} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m : ℕ} {Early : Type u_3} {Coins : Type u_4} {V : Early → Coins → Type u_5}
  {J : Early → Coins → Type u_6} [(a : Early) → (c : Coins) → Fintype (J a c)]
  (Q : Early → Coins → Fin m → Finset (GaloisField p e)) (QD : Early → Coins → Finset (ZMod p))
  (lambda : Early → Coins → GaloisField p e) (family : (a : Early) → (c : Coins) → J a c → Fin m)
  (points : (a : Early) → (c : Coins) → J a c → GaloisField p e) (early : PMF Early) (coins : Early → PMF Coins)
  (openings : (a : Early) → (c : Coins) → PMF (V a c))
  (values : (a : Early) → (c : Coins) → V a c → (i : Fin m) → ↥(Q a c i) → GaloisField p e) :
  PMF (ZkStarks.IdealOraclePMF.View QD V)
```

:::
::::

## Protocol 2 batch polynomial

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:batching`, PDF Equation (2).

Each polynomial gets a block of `|Q_F|` consecutive powers of the batching challenge. With zero-based indices, the exponent for polynomial `i` and distinct point `j` is `|Q_F| * i + j + 1`. The theorem `batch_eq_sum` identifies the unmasked sum in Equation (2).

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} h(X) &= h_0(X) + X^{h-1}\cdot h_1(X) \\ &= R(X) + \sum_{i=1}^M \lambda^{|Q_F|\cdot (i-1)} \cdot \sum_{j = 1}^{|Q_F|} \lambda^{j} \cdot \frac{\hat w_i(X) - v_i(z_j)}{X - z_j}, \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_6_1)
#check ZkStarks.protocol2ClaimBatch
```

```leanOutput lean_output_6_1
ZkStarks.protocol2ClaimBatch.{u_1, u_2} {F : Type u_1} {I : Type u_2} [Field F] [Fintype I] {m : ℕ} (lambda : F)
  (family : I → Fin m) (points : I → F) (polynomials : Fin m → Polynomial F) : Polynomial F
```

```lean -show (name := lean_output_6_2)
#check ZkStarks.Protocol1Ideal.batch_eq_sum
```

```leanOutput lean_output_6_2
ZkStarks.Protocol1Ideal.batch_eq_sum.{u_2} {M : ℕ} {F : Type u_2} [Field F] {Q : Finset F} (points : Fin Q.card ≃ ↥Q)
  (lambda : F) (w : Fin M → Polynomial F) :
  ZkStarks.protocol2ClaimBatch lambda (fun j => (ZkStarks.Protocol1Ideal.claimOrder j).1)
      (fun j => ↑(points (ZkStarks.Protocol1Ideal.claimOrder j).2)) w =
    ∑ i, lambda ^ (Q.card * ↑i) • ∑ j, lambda ^ (↑j + 1) • ZkStarks.protocol2FamilyQuotient (w i) ↑(points j)
```

```lean -show (name := lean_output_6_3)
#check ZkStarks.protocol2ClaimBatch_mem_degreeLT
```

```leanOutput lean_output_6_3
ZkStarks.protocol2ClaimBatch_mem_degreeLT.{u_1, u_2} {F : Type u_1} {I : Type u_2} [Field F] [Fintype I] {m B : ℕ}
  (lambda : F) (family : I → Fin m) (points : I → F) (polynomials : Fin m → Polynomial F)
  (hdegree : ∀ (i : Fin m), (polynomials i).degree < ↑B) :
  ZkStarks.protocol2ClaimBatch lambda family points polynomials ∈ Polynomial.degreeLT F (B - 1)
```

Lean context

```lean -show (name := lean_context_6_1)
#check ZkStarks.Protocol1Ideal.claimOrder
```

```leanOutput lean_context_6_1
ZkStarks.Protocol1Ideal.claimOrder {M q : ℕ} : Fin M × Fin q ≃ Fin M × Fin q
```

```lean -show (name := lean_context_6_2)
#check ZkStarks.protocol2FamilyQuotient
```

```leanOutput lean_context_6_2
ZkStarks.protocol2FamilyQuotient.{u_1} {F : Type u_1} [Field F] (f : Polynomial F) (z : F) : Polynomial F
```

:::
::::

## Remark 1 (coefficient split and degree bounds)

:::claimMeta
Coverage status is `checked`.

The paper location is Protocol 2, lines 363–366.

For k minus one at most twice the trace size, both pieces have degree below the trace size. Their weighted sum recovers the batch at every position. Above this limit the monomial at the trace size supplies a counterexample.

:::

::::claimComparison
:::paperColumn
Paper statement

The coefficient split takes $`h_0(X)=h(X)\bmod X^{|H|}` and $`h_1(X)=(h(X)-h_0(X))/X^{h-1}`. Writing $`t=h-1`, the masked batch has degree less than $`|H|+t`. If $`t\le |H|`, the terms of degree at least $`|H|` are divisible by $`X^t`, and after division their degrees are less than $`|H|`. If $`t\gt |H|`, neither summand in (2) can supply the coefficient of $`X^{|H|}`. Thus the split represents every batch polynomial exactly when $`t\le |H|`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_7_1)
#check ZkStarks.BatchSplit.split
```

```leanOutput lean_output_7_1
ZkStarks.BatchSplit.split.{u_1} {F : Type u_1} [Field F] {N k : ℕ} (fit : k - 1 ≤ 2 * N) (B : Polynomial F)
  (hb : B.degree < ↑(k - 1)) :
  ZkStarks.BatchSplit.low N B + Polynomial.X ^ (k - 1 - N) * ZkStarks.BatchSplit.high N k B = B ∧
    (ZkStarks.BatchSplit.low N B).degree < ↑N ∧ (ZkStarks.BatchSplit.high N k B).degree < ↑N
```

```lean -show (name := lean_output_7_2)
#check ZkStarks.BatchSplit.masked
```

```leanOutput lean_output_7_2
ZkStarks.BatchSplit.masked.{u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H T : Finset (ZMod p)} {h m : ℕ}
  {I : Type u_2} [Fintype I] (fit : H.card + h - 1 ≤ 2 * H.card) (beta : GaloisField p e) (family : I → Fin m)
  (points : I → GaloisField p e) (polys : Fin m → Polynomial (GaloisField p e))
  (hp : ∀ (i : Fin m), (polys i).degree < ↑H.card + ↑h)
  (R : ZkStarks.ExtensionMaskPolynomialSource p e (H.card + h - 1)) :
  have B :=
    (ZkStarks.paperMaskBatchTranscriptMap T (ZkStarks.protocol2ClaimBatch beta family points polys) R).batch_poly;
  ZkStarks.BatchSplit.low H.card B +
        Polynomial.X ^ (H.card + h - 1 - H.card) * ZkStarks.BatchSplit.high H.card (H.card + h) B =
      B ∧
    (ZkStarks.BatchSplit.low H.card B).degree < ↑H.card ∧
      (ZkStarks.BatchSplit.high H.card (H.card + h) B).degree < ↑H.card
```

```lean -show (name := lean_output_7_3)
#check ZkStarks.BatchSplit.reads_eq
```

```leanOutput lean_output_7_3
ZkStarks.BatchSplit.reads_eq.{u_1, u_2} {F : Type u_1} [Field F] {N k : ℕ} {J : Type u_2} (fit : k - 1 ≤ 2 * N)
  (positions : J → F) (B : Polynomial F) (hb : B.degree < ↑(k - 1)) (j : J) :
  (ZkStarks.BatchSplit.reads N k positions B j).1 +
      positions j ^ (k - 1 - N) * (ZkStarks.BatchSplit.reads N k positions B j).2 =
    Polynomial.eval (positions j) B
```

```lean -show (name := lean_output_7_4)
#check ZkStarks.BatchSplit.obstruction
```

```leanOutput lean_output_7_4
ZkStarks.BatchSplit.obstruction.{u_1} {F : Type u_1} [Field F] {N k : ℕ} (large : 2 * N < k - 1) :
  (Polynomial.X ^ N).degree < ↑(k - 1) ∧
    ∀ (L U : Polynomial F), L.degree < ↑N → L + Polynomial.X ^ (k - 1 - N) * U ≠ Polynomial.X ^ N
```

Lean context

```lean -show (name := lean_context_7_1)
#print ZkStarks.ExtensionMaskPolynomialSource
```

```leanOutput lean_context_7_1
@[reducible, expose] def ZkStarks.ExtensionMaskPolynomialSource : (p : ℕ) →
  [Fact (Nat.Prime p)] → (e : ℕ) → [Fact (e > 0)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] e [Fact (e > 0)] N => ↥(Polynomial.degreeLT (GaloisField p e) N)
```

```lean -show (name := lean_context_7_2)
#check ZkStarks.BatchSplit.low
```

```leanOutput lean_context_7_2
ZkStarks.BatchSplit.low.{u_1} {F : Type u_1} [Field F] (N : ℕ) (B : Polynomial F) : Polynomial F
```

```lean -show (name := lean_context_7_3)
#check ZkStarks.BatchSplit.high
```

```leanOutput lean_context_7_3
ZkStarks.BatchSplit.high.{u_1} {F : Type u_1} [Field F] (N k : ℕ) (B : Polynomial F) : Polynomial F
```

```lean -show (name := lean_context_7_4)
#check ZkStarks.BatchSplit.reads
```

```leanOutput lean_context_7_4
ZkStarks.BatchSplit.reads.{u_1, u_2} {F : Type u_1} [Field F] {J : Type u_2} (N k : ℕ) (positions : J → F)
  (B : Polynomial F) (j : J) : F × F
```

:::
::::

## Lemma 1 (Extension field evaluation)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:evaluation`.

The Lean path proves range-valued uniformity and witness independence for the paper-shaped mixed extension/base query budget.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix the query sets $`Q_F\subset F\setminus H` and $`Q_D\subseteq D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D`. Then the joint distribution of $`\vec v_i =\hat w_i(z)|_{z\in Q_F\cup Q_D}`, where $`i=1,\ldots, M`, is independent from the (non-randomized) witness polynomials $`w_1(X),\ldots, w_M(X)`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_8_1)
#check ZkStarks.lemma1_extension_field_evaluation
```

```leanOutput lean_output_8_1
ZkStarks.lemma1_extension_field_evaluation {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {h M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H h n_F n_D) (hbudget : e * n_F + n_D ≤ h)
  (w w' : Fin M → Polynomial (ZMod p)) :
  (∀ (i : Fin M),
      ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure H (w i) (ZkStarks.toyWitnessQuerySet qs) h =
        MeasureTheory.Measure.map (ZkStarks.Prob.EvaluationRange.inclusion (ZkStarks.toyWitnessQuerySet qs) h)
          (ZkStarks.Prob.uniformEvaluationRangeProbabilityMeasure (ZkStarks.toyWitnessQuerySet qs) h)) ∧
    ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure H w (ZkStarks.toyWitnessQuerySet qs) h =
      ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure H w' (ZkStarks.toyWitnessQuerySet qs) h
```

```lean -show (name := lean_output_8_2)
#check ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
```

```leanOutput lean_output_8_2
ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le {M p : ℕ}
  [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p)) (w w' : Fin M → Polynomial (ZMod p))
  (Q : Finset (GaloisField p e)) (h : ℕ) [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] [MeasurableSpace (ZkStarks.Prob.EvaluationRange Q h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange Q h)] (h_card : e * Q.card ≤ h)
  (h_disjoint : ∀ q ∈ Q, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H) :
  ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure H w Q h =
    ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure H w' Q h
```

Lean context

```lean -show (name := lean_context_8_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_8_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_8_2)
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_8_2
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_8_3)
#print ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_8_3
@[expose] def ZkStarks.Prob.EvaluationSpace : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] → {e : ℕ} → [Fact (e > 0)] → Finset (GaloisField p e) → Type :=
fun {p} [Fact (Nat.Prime p)] {e} [Fact (e > 0)] Q => ↥(ZkStarks.Prob.galoisClosure Q) → GaloisField p e
```

```lean -show (name := lean_context_8_4)
#print ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_8_4
@[expose] def ZkStarks.Prob.EvaluationRange : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] → {e : ℕ} → [Fact (e > 0)] → Finset (GaloisField p e) → ℕ → Type :=
fun {p} [Fact (Nat.Prime p)] {e} [Fact (e > 0)] Q h => ↑(Set.range (ZkStarks.Prob.restrictedEvaluationMap Q h))
```

:::
::::

## Lemma 1 Galois closure

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:galois-closure`.

Defines the Galois closure of queried points and bounds its cardinality by extension degree times query count. Mixed base-field queries use their sharper fixed-point bound in the headline lemma.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\bar Q = \bigcup_{\phi\in\mathsf{Gal}(F/\mathbb F_p)} \phi(Q_F) \cup Q_D.`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_9_1)
#check ZkStarks.galoisClosure
```

```leanOutput lean_output_9_1
ZkStarks.galoisClosure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} (Q : Finset (GaloisField p e)) : Finset (GaloisField p e)
```

```lean -show (name := lean_output_9_2)
#check ZkStarks.galoisClosure_card_bound
```

```leanOutput lean_output_9_2
ZkStarks.galoisClosure_card_bound {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} (Q : Finset (GaloisField p e)) :
  (ZkStarks.galoisClosure Q).card ≤ e * Q.card
```

:::
::::

## Lemma 1 degree bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:degree-bound`.

The Galois-closure cardinality bound and the query-set assumptions imply the degree budget used for polynomial reduction and witness independence.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\deg v(X) = |\bar Q| \leq e\cdot n_F + n_D.`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_10_1)
#check ZkStarks.galoisClosure_card_bound
```

```leanOutput lean_output_10_1
ZkStarks.galoisClosure_card_bound {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} (Q : Finset (GaloisField p e)) :
  (ZkStarks.galoisClosure Q).card ≤ e * Q.card
```

```lean -show (name := lean_output_10_2)
#check ZkStarks.galoisClosure_card_le_h
```

```leanOutput lean_output_10_2
ZkStarks.galoisClosure_card_le_h {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H h n_F n_D) (h_bound : e * n_F + n_D ≤ h) :
  (ZkStarks.galoisClosure qs.Q_F).card ≤ h
```

```lean -show (name := lean_output_10_3)
#check ZkStarks.qF_card_mul_le_h
```

```leanOutput lean_output_10_3
ZkStarks.qF_card_mul_le_h {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
  (qs : ZkStarks.QuerySet' p e H h n_F n_D) (h_bound : e * n_F + n_D ≤ h) : e * qs.Q_F.card ≤ h
```

Lean context

```lean -show (name := lean_context_10_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_10_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

:::
::::

## Lemma 1 randomizer kernel

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:randomizer-kernel`.

The evaluation kernel is the vanishing-polynomial ideal. This is the algebraic divisibility statement; bounded mask translations and degree reduction supply the finite-law argument.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\ker(E) \cap v_H(X) \cdot \mathbb F_p[X]^{\lt  h} = v_H(X) \cdot v(X)\cdot \mathbb F_p[X]^{\lt  h -|\bar Q|}.`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_11_1)
#check ZkStarks.randomizerSpace
```

```leanOutput lean_output_11_1
ZkStarks.randomizerSpace.{u_1} {F : Type u_1} [Field F] (H : Finset F) (h : ℕ) : Submodule F (Polynomial F)
```

```lean -show (name := lean_output_11_2)
#check ZkStarks.evalMap.kernel_eq_ideal_vanishing
```

```leanOutput lean_output_11_2
ZkStarks.evalMap.kernel_eq_ideal_vanishing.{u_1} {F : Type u_1} [Field F] {Q : Finset F} [DecidableEq F] :
  (ZkStarks.evalMap Q).ker = Submodule.restrictScalars F (Ideal.span {ZkStarks.vanishingPoly Q})
```

Lean context

```lean -show (name := lean_context_11_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_11_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_11_2)
#check ZkStarks.evalMap
```

```leanOutput lean_context_11_2
ZkStarks.evalMap.{u_1} {F : Type u_1} [Field F] (Q : Finset F) : Polynomial F →ₗ[F] ↥Q → F
```

:::
::::

## Lemma 1 evaluation image

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:evaluation-image`.

This support row captures the range-valued image statement used to compare the paper proof with the Lean range codomain.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`E(v_H(X)\cdot \mathbb F_p[X]^{\lt h}) = E(\mathbb F_p[X]^{\lt |H| + h}) = E(\mathbb F_p[X]).`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_12_1)
#print ZkStarks.Prob.EvaluationRangeDegreeReduction
```

```leanOutput lean_output_12_1
@[expose] def ZkStarks.Prob.EvaluationRangeDegreeReduction : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] → {e : ℕ} → [Fact (e > 0)] → Finset (GaloisField p e) → ℕ → Prop :=
fun {p} [Fact (Nat.Prime p)] {e} [Fact (e > 0)] Q h =>
  ∀ (f : Polynomial (ZMod p)), ∃ r, ZkStarks.Prob.restrictedEvaluationMap Q h r = ZkStarks.Prob.evaluationFun Q f
```

```lean -show (name := lean_output_12_2)
#check ZkStarks.Prob.evaluationsUniform_of_card_mul_le
```

```leanOutput lean_output_12_2
ZkStarks.Prob.evaluationsUniform_of_card_mul_le {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  (H : Finset (ZMod p)) (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] (h_card : e * Q.card ≤ h)
  (h_disjoint : ∀ q ∈ Q, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H) :
  ZkStarks.Prob.EvaluationsUniform H w Q h
```

Lean context

```lean -show (name := lean_context_12_1)
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_12_1
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_12_2)
#print ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_12_2
@[expose] def ZkStarks.Prob.EvaluationSpace : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] → {e : ℕ} → [Fact (e > 0)] → Finset (GaloisField p e) → Type :=
fun {p} [Fact (Nat.Prime p)] {e} [Fact (e > 0)] Q => ↥(ZkStarks.Prob.galoisClosure Q) → GaloisField p e
```

```lean -show (name := lean_context_12_3)
#print ZkStarks.Prob.EvaluationsUniform
```

```leanOutput lean_context_12_3
structure ZkStarks.Prob.EvaluationsUniform {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] : Prop
number of parameters: 12
fields:
  ZkStarks.Prob.EvaluationsUniform.h_degree_budget : e * Q.card ≤ h
  ZkStarks.Prob.EvaluationsUniform.h_uniform : ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure H w Q h =
      MeasureTheory.Measure.map (ZkStarks.Prob.EvaluationRange.inclusion Q h)
        (ZkStarks.Prob.uniformEvaluationRangeProbabilityMeasure Q h)
constructor:
  ZkStarks.Prob.EvaluationsUniform.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)}
    {w : Polynomial (ZMod p)} {Q : Finset (GaloisField p e)} {h : ℕ}
    [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
    [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
    [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
    (h_degree_budget : e * Q.card ≤ h)
    (h_uniform :
      ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure H w Q h =
        MeasureTheory.Measure.map (ZkStarks.Prob.EvaluationRange.inclusion Q h)
          (ZkStarks.Prob.uniformEvaluationRangeProbabilityMeasure Q h)) :
    ZkStarks.Prob.EvaluationsUniform H w Q h
```

:::
::::

## Remark after Lemma 1 (range-valued simulator)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `rem:evaluation`.

The range-valued probability law and its ambient pushforward state the simulator distribution described in the remark.

:::

::::claimComparison
:::paperColumn
Paper statement

The proof of the lemma shows that the distribution of the queried values is uniform over the range of the evaluation map $`E: \mathbb F_p[X] \longrightarrow F^{Q}` over the set $`Q= Q_F \cup Q_D`, and it can be efficiently simulated for example by sampling uniformly from $`\mathbb F_p[X]^{\lt |H| + h}` and applying $`E`. In the terminology of \[Aurora: Transparent Succinct Arguments for R1CS.\] the lemma states that the main protocol (steps 1 and 2 of Protocol 1) is perfect honest-verifier zero-knowledge against query bound $`n_D`, meaning that it is zero-knowledge even under further (at most) $`n_D` queries to the randomized witness polynomials within FRI.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_13_1)
#check ZkStarks.Prob.evaluationRangeProbabilityMeasure_eq_uniform
```

```leanOutput lean_output_13_1
ZkStarks.Prob.evaluationRangeProbabilityMeasure_eq_uniform {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  (Q : Finset (GaloisField p e)) (h : ℕ) [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange Q h)] [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange Q h)] :
  ZkStarks.Prob.evaluationRangeProbabilityMeasure Q h = ZkStarks.Prob.uniformEvaluationRangeProbabilityMeasure Q h
```

```lean -show (name := lean_output_13_2)
#check ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient
```

```leanOutput lean_output_13_2
ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ}
  [Fact (e > 0)] (H : Finset (ZMod p)) (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] [MeasurableSpace (ZkStarks.Prob.EvaluationRange Q h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange Q h)]
  (h_reduce : ZkStarks.Prob.EvaluationRangeDegreeReduction Q h)
  (h_nonzero :
    ∀ (q : ↥(ZkStarks.Prob.galoisClosure Q)),
      Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) (↑q) (ZkStarks.vanishingPoly H) ≠ 0) :
  ZkStarks.Prob.randomizedWitnessEvaluationProbabilityMeasure H w Q h =
    MeasureTheory.Measure.map (ZkStarks.Prob.EvaluationRange.inclusion Q h)
      (ZkStarks.Prob.uniformEvaluationRangeProbabilityMeasure Q h)
```

Lean context

```lean -show (name := lean_context_13_1)
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_13_1
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_13_2)
#print ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_13_2
@[expose] def ZkStarks.Prob.EvaluationSpace : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] → {e : ℕ} → [Fact (e > 0)] → Finset (GaloisField p e) → Type :=
fun {p} [Fact (Nat.Prime p)] {e} [Fact (e > 0)] Q => ↥(ZkStarks.Prob.galoisClosure Q) → GaloisField p e
```

```lean -show (name := lean_context_13_3)
#print ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_13_3
@[expose] def ZkStarks.Prob.EvaluationRange : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] → {e : ℕ} → [Fact (e > 0)] → Finset (GaloisField p e) → ℕ → Type :=
fun {p} [Fact (Nat.Prime p)] {e} [Fact (e > 0)] Q h => ↑(Set.range (ZkStarks.Prob.restrictedEvaluationMap Q h))
```

```lean -show (name := lean_context_13_4)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_13_4
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

:::
::::

## Lemma 2 (Decoupling Lemma)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:decoupling`.

The algebraic theorem compares the joint mask-opening and full-batch laws. The PMF framework preserves normalized simulation under deterministic observations.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`Q_F` and $`Q_D` as in Lemma 1 with $`Q_F\cap Q_D=\varnothing`, and fix $`\lambda\in F` in Protocol 2. Given the values $`\hat w_i(z)|_{z\in Q_F\cup Q_D}`, $`i=1,\ldots, M`, the joint distribution of $`R(z)|_{z\in Q_D}` and the batch polynomial $`h(X)` is independent of $`\hat w_1(X)`, \ldots, $`\hat w_M(X)`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_14_1)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement
```

```leanOutput lean_output_14_1
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement {p : ℕ} [Fact (Nat.Prime p)]
  {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)} {hdeg : ℕ} {Q_D : Finset (ZMod p)} {m M : ℕ}
  {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat')
  (cert : ZkStarks.Protocol2BatchDifferenceCertificate lambda data data')
  (h_qd_disjoint : ∀ (x : ↥Q_D) (j : Fin m), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (h_qd_witness_eval :
    ∀ (i : Fin M) (x : ↥Q_D),
      Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (w_hat i) =
        Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x)
          (w_hat' i)) :
  ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data) =
    ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data')
```

```lean -show (name := lean_output_14_2)
#check ZkStarks.PerfectHVZKAt.map
```

```leanOutput lean_output_14_2
ZkStarks.PerfectHVZKAt.map.{u_1, u_2, u_3} {Witness : Type u_1} {View : Type u_2} {NextView : Type u_3}
  {honest : Witness → PMF View} {simulator : PMF View} (h : ZkStarks.PerfectHVZKAt honest simulator)
  (observe : View → NextView) :
  ZkStarks.PerfectHVZKAt (fun witness => PMF.map observe (honest witness)) (PMF.map observe simulator)
```

Lean context

```lean -show (name := lean_context_14_1)
#print ZkStarks.Protocol2BatchDifferenceCertificate
```

```leanOutput lean_context_14_1
structure ZkStarks.Protocol2BatchDifferenceCertificate {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat') : Type
number of parameters: 15
fields:
  ZkStarks.Protocol2BatchDifferenceCertificate.delta : ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1)
  ZkStarks.Protocol2BatchDifferenceCertificate.h_delta_poly : ↑self.delta =
      ZkStarks.protocol2DeepQuotientBatchPart lambda data - ZkStarks.protocol2DeepQuotientBatchPart lambda data'
constructor:
  ZkStarks.Protocol2BatchDifferenceCertificate.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)} {lambda : GaloisField p e}
    {data : ZkStarks.Protocol2DeepQuotientData points values w_hat}
    {data' : ZkStarks.Protocol2DeepQuotientData points values w_hat'}
    (delta : ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1))
    (h_delta_poly :
      ↑delta =
        ZkStarks.protocol2DeepQuotientBatchPart lambda data - ZkStarks.protocol2DeepQuotientBatchPart lambda data') :
    ZkStarks.Protocol2BatchDifferenceCertificate lambda data data'
```

```lean -show (name := lean_context_14_2)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure
```

```leanOutput lean_context_14_2
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  MeasureTheory.Measure (ZkStarks.MaskBatchTranscript p e Q_D)
```

```lean -show (name := lean_context_14_3)
#print ZkStarks.Protocol2DeepQuotientData
```

```leanOutput lean_context_14_3
structure ZkStarks.Protocol2DeepQuotientData {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} (points : Fin m → GaloisField p e)
  (values : Fin M → Fin m → GaloisField p e) (w_hat : Fin M → Polynomial (ZMod p)) : Type
number of parameters: 8
fields:
  ZkStarks.Protocol2DeepQuotientData.quotients : Fin M → Fin m → Polynomial (GaloisField p e)
  ZkStarks.Protocol2DeepQuotientData.h_quotient : ∀ (i : Fin M) (j : Fin m),
      (Polynomial.X - Polynomial.C (points j)) * self.quotients i j =
        Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w_hat i) - Polynomial.C (values i j)
constructor:
  ZkStarks.Protocol2DeepQuotientData.mk {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e} {w_hat : Fin M → Polynomial (ZMod p)}
    (quotients : Fin M → Fin m → Polynomial (GaloisField p e))
    (h_quotient :
      ∀ (i : Fin M) (j : Fin m),
        (Polynomial.X - Polynomial.C (points j)) * quotients i j =
          Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w_hat i) - Polynomial.C (values i j)) :
    ZkStarks.Protocol2DeepQuotientData points values w_hat
```

```lean -show (name := lean_context_14_4)
#check ZkStarks.protocol2DeepQuotientBatchPart
```

```leanOutput lean_context_14_4
ZkStarks.protocol2DeepQuotientBatchPart {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} {points : Fin m → GaloisField p e}
  {values : Fin M → Fin m → GaloisField p e} {w_hat : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat) : Polynomial (GaloisField p e)
```

:::
::::

## Remark after Lemma 2 (FRI transcript independence)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `rem:decoupling`.

Lemma 2 preserves the joint law of mask openings and both polynomials at any first-fold positions. Subsequent randomized observations use the same continuation on each side.

:::

::::claimComparison
:::paperColumn
Paper statement

The coefficient split is a function of $`h(X)` alone. The conditional independence in Lemma 2 therefore extends to $`(h_0,h_1)` and to the subsequent FRI transcript. The term $`n_D` in (1) counts one position per query round, since at positions outside $`Q_D` in the first folding step the verifier reads only $`h_0` and $`h_1`, which the simulator evaluates from the same sampled $`h(X)`. The same simulation applies if the prover omits the split and runs FRI on $`h(X)` itself, since for fixed verifier challenges this polynomial determines the further FRI transcript.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_15_1)
#check ZkStarks.BatchSplit.law
```

```leanOutput lean_output_15_1
ZkStarks.BatchSplit.law.{u_2, u_3} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H T : Finset (ZMod p)} {h m : ℕ}
  {I : Type u_2} [Fintype I] {J : Type u_3} (positions : J → GaloisField p e) (Q : Fin m → Finset (GaloisField p e))
  (hQ : ∀ (i : Fin m), (Q i).card ≤ H.card + h) (beta : GaloisField p e) (family : I → Fin m)
  (points : I → GaloisField p e) (hpoints : ∀ (j : I), points j ∈ Q (family j))
  (hT : ∀ (i : Fin m), ∀ x ∈ T, (algebraMap (ZMod p) (GaloisField p e)) x ∈ Q i)
  (safe : ∀ (x : ↥T) (j : I), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (polys : Fin m → Polynomial (GaloisField p e)) (values : (i : Fin m) → ↥(Q i) → GaloisField p e)
  (hp : ∀ (i : Fin m), (polys i).degree < ↑H.card + ↑h)
  (hv : ∀ (i : Fin m) (z : ↥(Q i)), Polynomial.eval (↑z) (polys i) = values i z) :
  have view := fun b => (b.mask_evals, ZkStarks.BatchSplit.reads H.card (H.card + h) positions b.batch_poly);
  PMF.map view (ZkStarks.IdealOraclePMF.batchLaw T (ZkStarks.protocol2ClaimBatch beta family points polys)) =
    PMF.map view
      (ZkStarks.IdealOraclePMF.batchLaw T
        (ZkStarks.protocol2ClaimBatch beta family points (ZkStarks.protocol2ClaimSurrogates Q values)))
```

```lean -show (name := lean_output_15_2)
#check ZkStarks.IdealOraclePMF.batchLaw_eq_surrogates
```

```leanOutput lean_output_15_2
ZkStarks.IdealOraclePMF.batchLaw_eq_surrogates.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg m : ℕ} {I : Type u_1} [Fintype I] (Q : Fin m → Finset (GaloisField p e))
  (hQ : ∀ (i : Fin m), (Q i).card ≤ H.card + hdeg) (QD : Finset (ZMod p)) (lambda : GaloisField p e)
  (family : I → Fin m) (points : I → GaloisField p e) (hpoints : ∀ (j : I), points j ∈ Q (family j))
  (hQD : ∀ (i : Fin m), ∀ x ∈ QD, (algebraMap (ZMod p) (GaloisField p e)) x ∈ Q i)
  (hsafe : ∀ (x : ↥QD) (j : I), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (polynomials : Fin m → Polynomial (GaloisField p e)) (values : (i : Fin m) → ↥(Q i) → GaloisField p e)
  (hdegree : ∀ (i : Fin m), (polynomials i).degree < ↑H.card + ↑hdeg)
  (hvalues : ∀ (i : Fin m) (z : ↥(Q i)), Polynomial.eval (↑z) (polynomials i) = values i z) :
  ZkStarks.IdealOraclePMF.batchLaw QD (ZkStarks.protocol2ClaimBatch lambda family points polynomials) =
    ZkStarks.IdealOraclePMF.batchLaw QD
      (ZkStarks.protocol2ClaimBatch lambda family points (ZkStarks.protocol2ClaimSurrogates Q values))
```

Lean context

```lean -show (name := lean_context_15_1)
#check ZkStarks.BatchSplit.reads
```

```leanOutput lean_context_15_1
ZkStarks.BatchSplit.reads.{u_1, u_2} {F : Type u_1} [Field F] {J : Type u_2} (N k : ℕ) (positions : J → F)
  (B : Polynomial F) (j : J) : F × F
```

```lean -show (name := lean_context_15_2)
#check ZkStarks.IdealOraclePMF.batchLaw
```

```leanOutput lean_context_15_2
ZkStarks.IdealOraclePMF.batchLaw {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg : ℕ}
  (QD : Finset (ZMod p)) (batch : Polynomial (GaloisField p e)) : PMF (ZkStarks.MaskBatchTranscript p e QD)
```

:::
::::

## Lemma 2 affine batch space

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:decoupling:affine-batch-space`.

A bounded vanishing difference translates the uniform mask source bijectively, preserving mask openings while equating the full batch polynomial laws.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`L_{\vec v_1,\ldots, \vec v_M, \vec r} =\left\{ h(X) \in F[X]^{\lt |H|+ h - 1} \: : \: h(X) \text{ satisfies \text{(2)} at all } z\in Q_D \right\}.`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_16_1)
#print ZkStarks.MaskBatchTranscript
```

```leanOutput lean_output_16_1
structure ZkStarks.MaskBatchTranscript (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (Q_D : Finset (ZMod p)) :
  Type
number of parameters: 5
fields:
  ZkStarks.MaskBatchTranscript.mask_evals : ↥Q_D → GaloisField p e
  ZkStarks.MaskBatchTranscript.batch_poly : Polynomial (GaloisField p e)
constructor:
  ZkStarks.MaskBatchTranscript.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {Q_D : Finset (ZMod p)}
    (mask_evals : ↥Q_D → GaloisField p e) (batch_poly : Polynomial (GaloisField p e)) :
    ZkStarks.MaskBatchTranscript p e Q_D
```

```lean -show (name := lean_output_16_2)
#check ZkStarks.paperMaskBatchTranscriptMap
```

```leanOutput lean_output_16_2
ZkStarks.paperMaskBatchTranscriptMap {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) → ZkStarks.MaskBatchTranscript p e Q_D
```

```lean -show (name := lean_output_16_3)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement
```

```leanOutput lean_output_16_3
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement {p : ℕ} [Fact (Nat.Prime p)]
  {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)} {hdeg : ℕ} {Q_D : Finset (ZMod p)} {m M : ℕ}
  {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat')
  (cert : ZkStarks.Protocol2BatchDifferenceCertificate lambda data data')
  (h_qd_disjoint : ∀ (x : ↥Q_D) (j : Fin m), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (h_qd_witness_eval :
    ∀ (i : Fin M) (x : ↥Q_D),
      Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (w_hat i) =
        Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x)
          (w_hat' i)) :
  ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data) =
    ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data')
```

Lean context

```lean -show (name := lean_context_16_1)
#print ZkStarks.ExtensionMaskPolynomialSource
```

```leanOutput lean_context_16_1
@[reducible, expose] def ZkStarks.ExtensionMaskPolynomialSource : (p : ℕ) →
  [Fact (Nat.Prime p)] → (e : ℕ) → [Fact (e > 0)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] e [Fact (e > 0)] N => ↥(Polynomial.degreeLT (GaloisField p e) N)
```

```lean -show (name := lean_context_16_2)
#print ZkStarks.Protocol2BatchDifferenceCertificate
```

```leanOutput lean_context_16_2
structure ZkStarks.Protocol2BatchDifferenceCertificate {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat') : Type
number of parameters: 15
fields:
  ZkStarks.Protocol2BatchDifferenceCertificate.delta : ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1)
  ZkStarks.Protocol2BatchDifferenceCertificate.h_delta_poly : ↑self.delta =
      ZkStarks.protocol2DeepQuotientBatchPart lambda data - ZkStarks.protocol2DeepQuotientBatchPart lambda data'
constructor:
  ZkStarks.Protocol2BatchDifferenceCertificate.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
    {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
    {w_hat w_hat' : Fin M → Polynomial (ZMod p)} {lambda : GaloisField p e}
    {data : ZkStarks.Protocol2DeepQuotientData points values w_hat}
    {data' : ZkStarks.Protocol2DeepQuotientData points values w_hat'}
    (delta : ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1))
    (h_delta_poly :
      ↑delta =
        ZkStarks.protocol2DeepQuotientBatchPart lambda data - ZkStarks.protocol2DeepQuotientBatchPart lambda data') :
    ZkStarks.Protocol2BatchDifferenceCertificate lambda data data'
```

```lean -show (name := lean_context_16_3)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure
```

```leanOutput lean_context_16_3
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  MeasureTheory.Measure (ZkStarks.MaskBatchTranscript p e Q_D)
```

```lean -show (name := lean_context_16_4)
#print ZkStarks.Protocol2DeepQuotientData
```

```leanOutput lean_context_16_4
structure ZkStarks.Protocol2DeepQuotientData {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} (points : Fin m → GaloisField p e)
  (values : Fin M → Fin m → GaloisField p e) (w_hat : Fin M → Polynomial (ZMod p)) : Type
number of parameters: 8
fields:
  ZkStarks.Protocol2DeepQuotientData.quotients : Fin M → Fin m → Polynomial (GaloisField p e)
  ZkStarks.Protocol2DeepQuotientData.h_quotient : ∀ (i : Fin M) (j : Fin m),
      (Polynomial.X - Polynomial.C (points j)) * self.quotients i j =
        Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w_hat i) - Polynomial.C (values i j)
constructor:
  ZkStarks.Protocol2DeepQuotientData.mk {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} {points : Fin m → GaloisField p e}
    {values : Fin M → Fin m → GaloisField p e} {w_hat : Fin M → Polynomial (ZMod p)}
    (quotients : Fin M → Fin m → Polynomial (GaloisField p e))
    (h_quotient :
      ∀ (i : Fin M) (j : Fin m),
        (Polynomial.X - Polynomial.C (points j)) * quotients i j =
          Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w_hat i) - Polynomial.C (values i j)) :
    ZkStarks.Protocol2DeepQuotientData points values w_hat
```

:::
::::

## Theorem 4 (Toy IOP HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk`.

The honest experiment fixes witness and mask polynomials before independent verifier choices. Lemma 1 simulates the permitted openings. Lemma 2 proves equality of the coupled full-batch law with interpolating surrogates constructed by the simulator. Any probability-valued FRI continuation of that full batch has the same law. Concrete hash and FRI security are outside this model.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol 1 is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_17_1)
#check ZkStarks.theorem4_protocol1_toy_iop_hvzk
```

```leanOutput lean_output_17_1
ZkStarks.theorem4_protocol1_toy_iop_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} {Next : Type u_2} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin (queries c).Q_F.card ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e)
  (coins : PMF Coins) (hbudget : e * n_F + n_D ≤ h)
  (hsafe :
    ∀ (c : Coins) (x : ↥(queries c).Q_D) (j : Fin (queries c).Q_F.card),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ↑((points c) j))
  (w : Fin M → Polynomial (ZMod p)) (hw : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.Protocol1Ideal.QueryView queries → PMF Next) :
  ((ZkStarks.Protocol1Ideal.honestLaw queries points lambda coins w).bind fun v =>
      continuation (ZkStarks.Protocol1Ideal.project queries v)) =
    (ZkStarks.Protocol1Ideal.simulatorLaw queries points lambda coins).bind fun v =>
      continuation (ZkStarks.Protocol1Ideal.project queries v)
```

Lean context

```lean -show (name := lean_context_17_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_17_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_17_2)
#print ZkStarks.Protocol1Ideal.QueryView
```

```leanOutput lean_context_17_2
@[reducible, expose] def ZkStarks.Protocol1Ideal.QueryView.{u_1} : {p e : ℕ} →
  [inst : Fact (Nat.Prime p)] →
    [inst_1 : Fact (e > 0)] →
      {H : Finset (ZMod p)} →
        {h n_F n_D : ℕ} →
          {M : ℕ} → {Coins : Type u_1} → (Coins → ZkStarks.QuerySet' p e H h n_F n_D) → Type (max u_1 0) :=
fun {p e} [Fact (Nat.Prime p)] [Fact (e > 0)] {H} {h n_F n_D M} {Coins} queries =>
  (c : Coins) ×
    (Fin M → ↥(ZkStarks.toyWitnessQuerySet (queries c)) → GaloisField p e) ×
      ZkStarks.MaskBatchTranscript p e (queries c).Q_D
```

```lean -show (name := lean_context_17_3)
#check ZkStarks.Protocol1Ideal.project
```

```leanOutput lean_context_17_3
ZkStarks.Protocol1Ideal.project.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (v : ZkStarks.Protocol1Ideal.View queries) : ZkStarks.Protocol1Ideal.QueryView queries
```

:::
::::

# Zero-knowledge for a simple AIR

## Zero-knowledge for a simple AIR

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:FFT:decomposition`.

This is a section container. Protocol 3 and each formal equation or result have separate ledger entries.

:::

::::claimComparison
:::paperColumn
Paper statement

Zero-knowledge for a simple AIR

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## AIR masking budget

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:air:randomness:degree`, PDF Equation (3).

The lower bound pays for both residue rows and the direct trace openings. The full-batch theorem uses that bound. The paper also bounds h above and imposes a separate split condition on k.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`2\cdot d\cdot\left(e \cdot n_F + n_D\right) + n_D \leq h \leq |H|,`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_19_1)
#check ZkStarks.baseFieldEnvelopePolynomial_natDegree_le
```

```leanOutput lean_output_19_1
ZkStarks.baseFieldEnvelopePolynomial_natDegree_le {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p)
  {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) {n_F n_D : ℕ}
  (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D) :
  (ZkStarks.baseFieldEnvelopePolynomial g d_air h_d_pos Q_F Q_D).natDegree ≤ 2 * d_air * (e * n_F + n_D) + n_D
```

```lean -show (name := lean_output_19_2)
#check ZkStarks.FFTIdeal.batchFreedom
```

```leanOutput lean_output_19_2
ZkStarks.FFTIdeal.batchFreedom (d h : ℕ) : ℕ
```

```lean -show (name := lean_output_19_3)
#check ZkStarks.theorem6_protocol3_hvzk
```

```leanOutput lean_output_19_3
ZkStarks.theorem6_protocol3_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)}
  {h M C n_F n_D : ℕ} {Coins : Type u_1} {Next : Type u_2} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (g : ZMod p) (QF : GaloisField p e → Coins → Finset (GaloisField p e))
  (QD : GaloisField p e → Coins → Finset (ZMod p)) (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (hrules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (hsel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (qs : ∀ (a : GaloisField p e) (c : Coins), ZkStarks.Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)
  (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(QF a c))
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) (continuation : ZkStarks.FFTIdeal.View air QF QD → PMF Next) :
  (ZkStarks.FFTIdeal.honestLaw air g QF QD P dom htied points lambda early coins w hw).bind continuation =
    (ZkStarks.FFTIdeal.simulatorLaw air g QF QD P dom qs points lambda early coins).bind continuation
```

Lean context

```lean -show (name := lean_context_19_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_19_1
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_19_2)
#print ZkStarks.AIRProtocolField
```

```leanOutput lean_context_19_2
@[reducible, expose] def ZkStarks.AIRProtocolField : (p : ℕ) → [Fact (Nat.Prime p)] → (e : ℕ) → [Fact (e > 0)] → Type :=
fun p [Fact (Nat.Prime p)] e [Fact (e > 0)] => GaloisField p e
```

```lean -show (name := lean_context_19_3)
#check ZkStarks.baseFieldEnvelopePolynomial
```

```leanOutput lean_context_19_3
ZkStarks.baseFieldEnvelopePolynomial {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p) (d_air : ℕ)
  (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Polynomial (ZMod p)
```

```lean -show (name := lean_context_19_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_19_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Protocol 3 (IOP for AIR using DEEP-ALI)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `prot:deep_ali`.

The domain records closure under shifts, trace powers and disjointness. The DEEP conditions exclude domain points and powered arguments in the domain or powered trace. The degree proof uses the tied constraints and selector bounds.

:::

::::claimComparison
:::paperColumn
Paper statement

Let $`\mathbb F_p`, $`H`, $`D`, and $`F` as above and let $`\hat w_1(X), \cdots \hat w_M(X) \in \mathbb F_p[X]^{\lt |H| + h}` be the randomized witness polynomials, satisfying the AIR constraints specified by $`s_i` and $`P_i`, $`i=1,\ldots, C` over $`H`. The verifier is given oracle access to $`[\hat w_i]`, i.e. the values $`\hat w_i(X)` over $`D`, for each $`i=1, \ldots, M`.

* The verifier challenges the prover with a random value $`\lambda\leftarrow F`, for which the prover computes $`q(X)\in F[X]^{\lt  d\cdot |H| + (d+1)\cdot h}` such that

$$`\begin{aligned} \sum_{i=1}^{C} \lambda^{i-1}\cdot P_i\left({s_i}(X), {\hat w_1}(X), \cdots , {\hat w_M}(X) , {\hat w_1}(g \cdot X), \cdots , {\hat w_M}(g \cdot X)\right) \\ = Z_H(X)\cdot q(X). \end{aligned}`

It splits it into the unique polynomials $`q_j(X)\in F[X]^{\lt \hat k}`, $`j=1,\ldots,d`, subject to

$$`q(X) = \sum_{j=1}^{d} X^{(j-1)} \cdot q_{j}(X^d),`

and provides the verifier oracle access to their values over $`D`.

* The verifier samples $`z_1,\ldots,z_{n_F}` independently and uniformly from

$$`\mathcal Z_d=\{z\in F : z\notin D,\ z^d\notin D\cup H^d\}, \qquad H^d=\{a^d:a\in H\}.`

The prover responds with evaluation claims

$$`(v_{i,j,1}, v_{i,j,2}) = \left(\hat w_i(z_j), \hat w_i(g \cdot z_j) \right),`

$`i=1,\ldots, M`, and $`v'_{k,j} = q_k(z_j^d)`, $`k=1,\ldots, d`, for each $`j`. The parties apply the batching step of Protocol 2 to the listed polynomial--point pairs. In (2) they sum the corresponding divided differences in a fixed public order, using successive powers of the batching challenge and a mask $`R\leftarrow F[X]^{\lt \hat k-1}`. Since $`z_j,z_j^d\notin D` and $`gD=D`, the verifier can evaluate every divided difference at each FRI query $`x\in D`. The parties run $`n_D` FRI query rounds on the coefficient split with shift $`\hat k-1-|H|`. The verifier accepts if the batch evaluation proof passes and if the evaluation claims satisfy the overall identity (4) at each $`X= z_j`, $`j=1,\ldots, n_F`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_20_1)
#print ZkStarks.Residue.Domain
```

```leanOutput lean_output_20_1
structure ZkStarks.Residue.Domain {p : ℕ} [Fact (Nat.Prime p)] (H D : Finset (ZMod p)) (g : ZMod p) (d : ℕ) : Prop
number of parameters: 6
fields:
  ZkStarks.Residue.Domain.positive : 0 < d
  ZkStarks.Residue.Domain.nonzero : g ≠ 0
  ZkStarks.Residue.Domain.trace : Finset.image (fun x => g * x) H = H
  ZkStarks.Residue.Domain.domain : Finset.image (fun x => g * x) D = D
  ZkStarks.Residue.Domain.powers : ∀ a ∈ H, a ^ d ∈ H
  ZkStarks.Residue.Domain.disjoint : Disjoint H D
constructor:
  ZkStarks.Residue.Domain.mk {p : ℕ} [Fact (Nat.Prime p)] {H D : Finset (ZMod p)} {g : ZMod p} {d : ℕ}
    (positive : 0 < d) (nonzero : g ≠ 0) (trace : Finset.image (fun x => g * x) H = H)
    (domain : Finset.image (fun x => g * x) D = D) (powers : ∀ a ∈ H, a ^ d ∈ H) (disjoint : Disjoint H D) :
    ZkStarks.Residue.Domain H D g d
```

```lean -show (name := lean_output_20_2)
#print ZkStarks.Residue.Queries
```

```leanOutput lean_output_20_2
structure ZkStarks.Residue.Queries {p e : ℕ} [Fact (Nat.Prime p)] (H D : Finset (ZMod p)) (d : ℕ)
  (Q : Finset (GaloisField p e)) (T : Finset (ZMod p)) (nF nD : ℕ) : Prop
number of parameters: 10
fields:
  ZkStarks.Residue.Queries.deep : ∀ z ∈ Q,
      z ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D ∧
        z ^ d ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D ∧
          ∀ a ∈ H, z ^ d ≠ (algebraMap (ZMod p) (GaloisField p e)) (a ^ d)
  ZkStarks.Residue.Queries.fri : T ⊆ D
  ZkStarks.Residue.Queries.h_nF : Q.card ≤ nF
  ZkStarks.Residue.Queries.h_nD : T.card ≤ nD
constructor:
  ZkStarks.Residue.Queries.mk {p e : ℕ} [Fact (Nat.Prime p)] {H D : Finset (ZMod p)} {d : ℕ}
    {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)} {nF nD : ℕ}
    (deep :
      ∀ z ∈ Q,
        z ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D ∧
          z ^ d ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D ∧
            ∀ a ∈ H, z ^ d ≠ (algebraMap (ZMod p) (GaloisField p e)) (a ^ d))
    (fri : T ⊆ D) (h_nF : Q.card ≤ nF) (h_nD : T.card ≤ nD) : ZkStarks.Residue.Queries H D d Q T nF nD
```

```lean -show (name := lean_output_20_3)
#print ZkStarks.AIRConstraintPoly
```

```leanOutput lean_output_20_3
@[reducible, expose] def ZkStarks.AIRConstraintPoly.{u_2} : (K : Type u_2) → [Field K] → ℕ → Type u_2 :=
fun K [Field K] M => MvPolynomial (ZkStarks.AIRConstraintVar M) K
```

```lean -show (name := lean_output_20_4)
#print ZkStarks.AIRDerivedQuotient
```

```leanOutput lean_output_20_4
structure ZkStarks.AIRDerivedQuotient.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (w : Fin M → Polynomial (ZMod p)) : Type u_1
number of parameters: 14
fields:
  ZkStarks.AIRDerivedQuotient.quotient : Polynomial K
  ZkStarks.AIRDerivedQuotient.h_quotient_identity : ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H) *
        self.quotient =
      ZkStarks.airOverallConstraintPoly air g challenges constraintPoly w
constructor:
  ZkStarks.AIRDerivedQuotient.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
    [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)} {g : ZMod p}
    {challenges : ZkStarks.AIRChallenges K} {constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M}
    {w : Fin M → Polynomial (ZMod p)} (quotient : Polynomial K)
    (h_quotient_identity :
      ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H) * quotient =
        ZkStarks.airOverallConstraintPoly air g challenges constraintPoly w) :
    ZkStarks.AIRDerivedQuotient air H g challenges constraintPoly w
```

```lean -show (name := lean_output_20_5)
#check ZkStarks.AIRDerivedQuotient.quotient_degree_lt_paper_budget
```

```leanOutput lean_output_20_5
ZkStarks.AIRDerivedQuotient.quotient_degree_lt_paper_budget.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (w : Fin M → Polynomial (ZMod p)) (hdeg : ℕ) {d : ℕ}
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ d + 1)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1)
  (h_w : ∀ (j : Fin M), (w j).natDegree < H.card + hdeg) (h_hdeg : 1 ≤ hdeg)
  (dq : ZkStarks.AIRDerivedQuotient air H g challenges constraintPoly w) :
  dq.quotient.natDegree < d * H.card + (d + 1) * hdeg
```

```lean -show (name := lean_output_20_6)
#check ZkStarks.FFTIdeal.polynomials
```

```leanOutput lean_output_20_6
ZkStarks.FFTIdeal.polynomials {p e : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {h M C : ℕ}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : Finset.image (fun x => g * x) H = H)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e)) (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (hd : 0 < air.reducedDegree)
  (s : ZkStarks.FFTIdeal.Source p h M) : Fin (M + air.reducedDegree) → Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_20_7)
#check ZkStarks.Residue.queries_of_draws
```

```leanOutput lean_output_20_7
ZkStarks.Residue.queries_of_draws {p e d nF nD : ℕ} [Fact (Nat.Prime p)] {H D : Finset (ZMod p)}
  (z : Fin nF → ↥(ZkStarks.Residue.admissible H D d)) (x : Fin nD → ↥D) :
  ZkStarks.Residue.Queries H D d (ZkStarks.IdealOraclePMF.support fun j => ↑(z j))
    (ZkStarks.IdealOraclePMF.support fun j => ↑(x j)) nF nD
```

Lean context

```lean -show (name := lean_context_20_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_20_1
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_20_2)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_20_2
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_20_3)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_20_3
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

```lean -show (name := lean_context_20_4)
#print ZkStarks.airTraceSatisfiesOnH
```

```leanOutput lean_context_20_4
@[expose] def ZkStarks.airTraceSatisfiesOnH.{u_1} : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] →
    {K : Type u_1} →
      [inst_1 : Field K] →
        [DecidableEq K] →
          [inst_3 : Algebra (ZMod p) K] →
            {M C : ℕ} →
              ZkStarks.AIRConstraintSystem p K M C → ZMod p → (Fin M → Polynomial (ZMod p)) → Finset (ZMod p) → Prop :=
fun {p} [Fact (Nat.Prime p)] {K} [Field K] [DecidableEq K] [Algebra (ZMod p) K] {M C} air g w H =>
  ∀ (i : Fin C) (x : ↥(ZkStarks.embeddedTraceDomain H)),
    (air.constraint i).eval (↑x) (ZkStarks.selectorEval air i ↑x) (ZkStarks.witnessEvalAt w ↑x)
        (ZkStarks.shiftedWitnessEvalAt g w ↑x) =
      0
```

:::
::::

## AIR overall constraint identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:air:overall:constraint`, PDF Equation (4).

AIR satisfaction implies divisibility by the trace vanishing polynomial. The computed quotient then satisfies the global batched constraint identity.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} \sum_{i=1}^{C} \lambda^{i-1}\cdot P_i\left({s_i}(X), {\hat w_1}(X), \cdots , {\hat w_M}(X) , {\hat w_1}(g \cdot X), \cdots , {\hat w_M}(g \cdot X)\right) \\ = Z_H(X)\cdot q(X). \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_21_1)
#check ZkStarks.overallConstraintAt
```

```leanOutput lean_output_21_1
ZkStarks.overallConstraintAt.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K] {M C : ℕ}
  (air : ZkStarks.AIRConstraintSystem p K M C) (g : ZMod p) (challenges : ZkStarks.AIRChallenges K)
  (w : Fin M → Polynomial (ZMod p)) (x : K) : K
```

```lean -show (name := lean_output_21_2)
#print ZkStarks.AIRDerivedQuotient
```

```leanOutput lean_output_21_2
structure ZkStarks.AIRDerivedQuotient.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (w : Fin M → Polynomial (ZMod p)) : Type u_1
number of parameters: 14
fields:
  ZkStarks.AIRDerivedQuotient.quotient : Polynomial K
  ZkStarks.AIRDerivedQuotient.h_quotient_identity : ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H) *
        self.quotient =
      ZkStarks.airOverallConstraintPoly air g challenges constraintPoly w
constructor:
  ZkStarks.AIRDerivedQuotient.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
    [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)} {g : ZMod p}
    {challenges : ZkStarks.AIRChallenges K} {constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M}
    {w : Fin M → Polynomial (ZMod p)} (quotient : Polynomial K)
    (h_quotient_identity :
      ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H) * quotient =
        ZkStarks.airOverallConstraintPoly air g challenges constraintPoly w) :
    ZkStarks.AIRDerivedQuotient air H g challenges constraintPoly w
```

```lean -show (name := lean_output_21_3)
#check ZkStarks.AIRDerivedQuotient.overall_constraint_eq
```

```leanOutput lean_output_21_3
ZkStarks.AIRDerivedQuotient.overall_constraint_eq.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (dq : ZkStarks.AIRDerivedQuotient air H g challenges constraintPoly w) (x : K) :
  ZkStarks.overallConstraintAt air g challenges w x =
    Polynomial.eval x (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) * Polynomial.eval x dq.quotient
```

Lean context

```lean -show (name := lean_context_21_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_21_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_21_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_21_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_21_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_21_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_21_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_21_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## AIR quotient decomposition

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:quotient:decomposition`, PDF Equation (5).

The residue-class coefficient split constructs components of the computed quotient and proves their global polynomial identity and its evaluation form.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`q(X) = \sum_{j=1}^{d} X^{(j-1)} \cdot q_{j}(X^d),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_22_1)
#print ZkStarks.AIRQuotientWitness
```

```leanOutput lean_output_22_1
structure ZkStarks.AIRQuotientWitness.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (w : Fin M → Polynomial (ZMod p)) (challenges : ZkStarks.AIRChallenges K) : Type u_1
number of parameters: 13
fields:
  ZkStarks.AIRQuotientWitness.quotient : Polynomial K
  ZkStarks.AIRQuotientWitness.components : Fin air.reducedDegree → Polynomial K
  ZkStarks.AIRQuotientWitness.h_overall_constraint : ∀ (x : K),
      ZkStarks.overallConstraintAt air g challenges w x =
        Polynomial.eval x (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) * Polynomial.eval x self.quotient
  ZkStarks.AIRQuotientWitness.h_decomposition : self.quotient =
      ∑ j, Polynomial.X ^ ↑j * (self.components j).comp (Polynomial.X ^ air.reducedDegree)
constructor:
  ZkStarks.AIRQuotientWitness.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
    [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)} {g : ZMod p}
    {w : Fin M → Polynomial (ZMod p)} {challenges : ZkStarks.AIRChallenges K} (quotient : Polynomial K)
    (components : Fin air.reducedDegree → Polynomial K)
    (h_overall_constraint :
      ∀ (x : K),
        ZkStarks.overallConstraintAt air g challenges w x =
          Polynomial.eval x (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) * Polynomial.eval x quotient)
    (h_decomposition : quotient = ∑ j, Polynomial.X ^ ↑j * (components j).comp (Polynomial.X ^ air.reducedDegree)) :
    ZkStarks.AIRQuotientWitness air H g w challenges
```

```lean -show (name := lean_output_22_2)
#check ZkStarks.AIRQuotientWitness.quotient_eval_eq_sum_components
```

```leanOutput lean_output_22_2
ZkStarks.AIRQuotientWitness.quotient_eval_eq_sum_components.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (w : Fin M → Polynomial (ZMod p)) (challenges : ZkStarks.AIRChallenges K)
  (qw : ZkStarks.AIRQuotientWitness air H g w challenges) (z : K) :
  Polynomial.eval z qw.quotient = ∑ j, z ^ ↑j * Polynomial.eval (z ^ air.reducedDegree) (qw.components j)
```

Lean context

```lean -show (name := lean_context_22_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_22_1
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_22_2)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_22_2
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

:::
::::

## Equation (6) (recovery from a remainder)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:air:quotientfftdecomposition`, PDF Equation (6).

For positive d the coefficient of degree j in the remainder is the value of component j in Lean's zero-based indexing. This identity holds over any field, including at zero.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`q(X)\bmod (X^d-y)=\sum_{j=1}^d X^{j-1}q_j(y).`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_23_1)
#check ZkStarks.residueComponents_remainder
```

```leanOutput lean_output_23_1
ZkStarks.residueComponents_remainder.{u_1} {F : Type u_1} [Field F] {d : ℕ} (hd : 0 < d) (q : Polynomial F) (y : F) :
  q %ₘ (Polynomial.X ^ d - Polynomial.C y) =
    ∑ i, (Polynomial.monomial ↑i) (Polynomial.eval y (ZkStarks.residueComponents d q i))
```

```lean -show (name := lean_output_23_2)
#check ZkStarks.residueComponents_eval
```

```leanOutput lean_output_23_2
ZkStarks.residueComponents_eval.{u_1} {F : Type u_1} [Field F] {d : ℕ} (hd : 0 < d) (q : Polynomial F) (y : F)
  (i : Fin d) :
  (q %ₘ (Polynomial.X ^ d - Polynomial.C y)).coeff ↑i = Polynomial.eval y (ZkStarks.residueComponents d q i)
```

Lean context

```lean -show (name := lean_context_23_1)
#check ZkStarks.residueComponents
```

```leanOutput lean_context_23_1
ZkStarks.residueComponents.{u_1} {F : Type u_1} [Field F] (d : ℕ) (q : Polynomial F) (i : Fin d) : Polynomial F
```

:::
::::

## Lemma 3 (Quotient components)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:air:evaluation`.

For a satisfying trace and fixed challenge, the actual direct, shifted and quotient component readings have the law of a single map of uniform residues. Coincident powers, zero and inseparable factors require no distinct roots.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F\subseteq \mathcal Z_d` and $`Q_D\subseteq D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that inequality (3) holds. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), q_1(z^d), \ldots, q_d(z^d))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), q_1(z), \ldots, q_d(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the witness polynomials $`(w_1(X), \ldots, w_M(X))`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_24_1)
#check ZkStarks.Residue.openings
```

```leanOutput lean_output_24_1
ZkStarks.Residue.openings {p e M c h nF nD : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)}
  {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M c)
  (g : ZMod p) (a : ZkStarks.AIRChallenges (GaloisField p e))
  (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) M) (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (qs : ZkStarks.Residue.Queries H D air.reducedDegree Q T nF nD)
  (htied : ∀ (i : Fin c), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
  have m := ⋯;
  PMF.map (ZkStarks.FFTIdeal.observe air g ⋯ a P htied w hw ⋯ Q T) (ZkStarks.witnessMaskPMF p h M) =
    PMF.map (ZkStarks.Residue.decode air g a P m ⋯) ZkStarks.FiniteLaw.uniform
```

```lean -show (name := lean_output_24_2)
#check ZkStarks.Residue.decode
```

```leanOutput lean_output_24_2
ZkStarks.Residue.decode {p e M c : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {Q : Finset (GaloisField p e)}
  {T : Finset (ZMod p)} {A : Polynomial (ZMod p)} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M c)
  (g : ZMod p) (a : ZkStarks.AIRChallenges (GaloisField p e))
  (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) M) (hm : A.Monic)
  (hv : IsCoprime (ZkStarks.vanishingPoly H) A) (r : Fin M → AdjoinRoot A) :
  ZkStarks.AIRLayerTwoQueryTranscript (GaloisField p e) M air.reducedDegree Q T
```

```lean -show (name := lean_output_24_3)
#check ZkStarks.Residue.recover_eq
```

```leanOutput lean_output_24_3
ZkStarks.Residue.recover_eq {p e M c : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {A : Polynomial (ZMod p)}
  (hm : A.Monic) (hv : IsCoprime (ZkStarks.vanishingPoly H) A)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M c) (g : ZMod p)
  (a : ZkStarks.AIRChallenges (GaloisField p e)) (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (hd : 0 < air.reducedDegree) (w : Fin M → Polynomial (ZMod p)) (dq : ZkStarks.AIRDerivedQuotient air H g a P w)
  (y : GaloisField p e)
  (h₁ : Polynomial.X ^ air.reducedDegree - Polynomial.C y ∣ Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A)
  (h₂ :
    Polynomial.X ^ air.reducedDegree -
        Polynomial.C ((algebraMap (ZMod p) (GaloisField p e)) g ^ air.reducedDegree * y) ∣
      Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A)
  (i : Fin air.reducedDegree) :
  ZkStarks.Residue.recover air g a P hm hv (fun j => (AdjoinRoot.mk A) (w j)) y i =
    Polynomial.eval y (ZkStarks.residueComponents air.reducedDegree dq.quotient i)
```

Lean context

```lean -show (name := lean_context_24_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_24_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_24_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_24_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_24_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_24_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_24_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_24_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Lemma 3 (uniform trace residues)

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 690 to 707.

The descended monic envelope includes direct trace factors. It may repeat factors where the paper takes a union. Its degree still fits the budget. Coprimality and bounded translations give joint uniformity in the quotient ring.

:::

::::claimComparison
:::paperColumn
Paper statement

Put $`Y=Q_F^d\cup Q_D`, where $`Q_F^d=\{z^d:z\in Q_F\}`, and write $`\overline Y` for its Frobenius closure over $`\mathbb F_p`. As $`Q_D` lies in the base field, $`|\overline Y|\le e n_F+n_D`. To cover both rows of each constraint as well as the FRI trace queries, take the monic polynomial

$$`A(X)=\prod_{y\in\overline Y\cup g^d\overline Y}(X^d-y) \prod_{x\in Q_D}(X-x).`

Its factors are permuted by Frobenius, so $`A\in\mathbb F_p[X]`, and $`\deg A\le 2d(e n_F+n_D)+n_D\le h`. By the definition of $`\mathcal Z_d`, $`Q_F^d` is disjoint from $`H^d`. The same holds for $`Q_D`, since $`Q_D\subseteq D` and $`H^d\subseteq H`. Both Frobenius and multiplication by $`g^d` preserve $`H^d`. Thus no factor vanishes on $`H`, and the trace vanishing polynomial $`v_H=Z_H` is a unit modulo $`A`.

Reduction of a uniform $`r_i\in\mathbb F_p[X]^{\lt h}` modulo $`A` is uniform on $`\mathbb F_p[X]/(A)`, since polynomial division gives equal-size fibers. Multiplication by the unit $`v_H` and translation by $`w_i` preserve that law. As the $`r_i` are independent, the masked trace residues are jointly uniform on $`(\mathbb F_p[X]/(A))^M`. This includes $`y=0`, for which the factor $`X^d` retains the first $`d` coefficients of each column.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_25_1)
#check ZkStarks.baseFieldEnvelopePolynomial_map
```

```leanOutput lean_output_25_1
ZkStarks.baseFieldEnvelopePolynomial_map {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p)
  (d_air : ℕ) (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) :
  Polynomial.map (algebraMap (ZMod p) (GaloisField p e))
      (ZkStarks.baseFieldEnvelopePolynomial g d_air h_d_pos Q_F Q_D) =
    ZkStarks.protocolEnvelopePolynomial g d_air Q_F Q_D
```

```lean -show (name := lean_output_25_2)
#check ZkStarks.baseFieldEnvelopePolynomial_monic
```

```leanOutput lean_output_25_2
ZkStarks.baseFieldEnvelopePolynomial_monic {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p)
  (d_air : ℕ) (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) :
  (ZkStarks.baseFieldEnvelopePolynomial g d_air h_d_pos Q_F Q_D).Monic
```

```lean -show (name := lean_output_25_3)
#check ZkStarks.baseFieldEnvelopePolynomial_natDegree_le
```

```leanOutput lean_output_25_3
ZkStarks.baseFieldEnvelopePolynomial_natDegree_le {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p)
  {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) {n_F n_D : ℕ}
  (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D) :
  (ZkStarks.baseFieldEnvelopePolynomial g d_air h_d_pos Q_F Q_D).natDegree ≤ 2 * d_air * (e * n_F + n_D) + n_D
```

```lean -show (name := lean_output_25_4)
#check ZkStarks.Residue.coprime
```

```leanOutput lean_output_25_4
ZkStarks.Residue.coprime {p e d nF nD : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)} {g : ZMod p}
  {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)} (dom : ZkStarks.Residue.Domain H D g d)
  (qs : ZkStarks.Residue.Queries H D d Q T nF nD) :
  IsCoprime (ZkStarks.vanishingPoly H) (ZkStarks.baseFieldEnvelopePolynomial g d ⋯ Q T)
```

```lean -show (name := lean_output_25_5)
#check ZkStarks.Residue.uniform
```

```leanOutput lean_output_25_5
ZkStarks.Residue.uniform {p h M : ℕ} [Fact (Nat.Prime p)] {A : Polynomial (ZMod p)} (hm : A.Monic)
  (hsize : A.natDegree ≤ h) (v : Polynomial (ZMod p)) (hv : IsCoprime v A) (w : Fin M → Polynomial (ZMod p)) :
  PMF.map (fun r i => (AdjoinRoot.mk A) (w i + v * ↑(r i))) ZkStarks.FiniteLaw.uniform = ZkStarks.FiniteLaw.uniform
```

Lean context

```lean -show (name := lean_context_25_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_25_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_25_2)
#print ZkStarks.AIRProtocolField
```

```leanOutput lean_context_25_2
@[reducible, expose] def ZkStarks.AIRProtocolField : (p : ℕ) → [Fact (Nat.Prime p)] → (e : ℕ) → [Fact (e > 0)] → Type :=
fun p [Fact (Nat.Prime p)] e [Fact (e > 0)] => GaloisField p e
```

```lean -show (name := lean_context_25_3)
#check ZkStarks.baseFieldEnvelopePolynomial
```

```leanOutput lean_context_25_3
ZkStarks.baseFieldEnvelopePolynomial {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p) (d_air : ℕ)
  (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Polynomial (ZMod p)
```

```lean -show (name := lean_context_25_4)
#check ZkStarks.protocolEnvelopePolynomial
```

```leanOutput lean_context_25_4
ZkStarks.protocolEnvelopePolynomial {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p) (d_air : ℕ)
  (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Polynomial (ZkStarks.AIRProtocolField p e)
```

:::
::::

## Lemma 3 (translated rows and division)

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 709 to 728.

Congruence transports the second row through substitution by gX. A single inverse certificate for the trace vanishing polynomial works for each component modulus. The recovered coefficients equal honest quotient openings.

:::

::::claimComparison
:::paperColumn
Paper statement

The residues determine the direct trace openings because $`X-z` divides $`X^d-z^d`, $`X-gz` divides $`X^d-(gz)^d`, and $`X-x` is included for $`x\in Q_D`.

For $`y\in Y`, both $`X^d-y` and $`X^d-g^dy` divide $`A`. The trace residues modulo $`A` therefore determine both remainders

$$`u_i(X)=\hat w_i(X)\bmod(X^d-y),\qquad t_i(X)=\hat w_i(X)\bmod(X^d-g^dy).`

Since $`(gX)^d-g^dy=g^d(X^d-y)`, the two masked witness inputs to the AIR constraint satisfy

$$`\bigl(\hat w_i(X),\hat w_i(gX)\bigr) \equiv \bigl(u_i(X),t_i(gX)\bigr)\pmod{X^d-y}.`

These residues and the public selectors determine the numerator $`C_\lambda` in (4) modulo $`X^d-y`. Since $`y\notin H^d`, we can invert $`Z_H` modulo $`X^d-y` by the extended Euclidean algorithm. By (4) and (6),

$$`\sum_{j=1}^d X^{j-1}q_j(y) \equiv Z_H^{-1}C_\lambda \pmod{X^d-y}.`

Since the left-hand side has degree less than $`d`, the coefficient of $`X^{j-1}` in the remainder on the right gives $`q_j(y)`. Thus the direct and component openings are functions of the same uniform trace residues.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_26_1)
#check ZkStarks.Residue.shift
```

```leanOutput lean_output_26_1
ZkStarks.Residue.shift.{u_1} {d : ℕ} {K : Type u_1} [Field K] {f f' : Polynomial K} {y b : K}
  (ht : Polynomial.X ^ d - Polynomial.C (b ^ d * y) ∣ f - f') :
  Polynomial.X ^ d - Polynomial.C y ∣ f.comp (Polynomial.C b * Polynomial.X) - f'.comp (Polynomial.C b * Polynomial.X)
```

```lean -show (name := lean_output_26_2)
#check ZkStarks.Residue.numerator
```

```leanOutput lean_output_26_2
ZkStarks.Residue.numerator {p e M c d : ℕ} [Fact (Nat.Prime p)] {g : ZMod p}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M c) (a : ZkStarks.AIRChallenges (GaloisField p e))
  (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) M) (w w' : Fin M → Polynomial (ZMod p))
  (y : GaloisField p e)
  (hu :
    ∀ (i : Fin M),
      Polynomial.X ^ d - Polynomial.C y ∣
        Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w i) -
          Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w' i))
  (ht :
    ∀ (i : Fin M),
      Polynomial.X ^ d - Polynomial.C ((algebraMap (ZMod p) (GaloisField p e)) g ^ d * y) ∣
        Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w i) -
          Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) (w' i)) :
  Polynomial.X ^ d - Polynomial.C y ∣
    ZkStarks.airOverallConstraintPoly air g a P w - ZkStarks.airOverallConstraintPoly air g a P w'
```

```lean -show (name := lean_output_26_3)
#check ZkStarks.Residue.recover
```

```leanOutput lean_output_26_3
ZkStarks.Residue.recover {p e M c : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {A : Polynomial (ZMod p)}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M c) (g : ZMod p)
  (a : ZkStarks.AIRChallenges (GaloisField p e)) (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (hm : A.Monic) (hv : IsCoprime (ZkStarks.vanishingPoly H) A) (r : Fin M → AdjoinRoot A) (y : GaloisField p e)
  (i : Fin air.reducedDegree) : GaloisField p e
```

```lean -show (name := lean_output_26_4)
#check ZkStarks.Residue.recover_eq
```

```leanOutput lean_output_26_4
ZkStarks.Residue.recover_eq {p e M c : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {A : Polynomial (ZMod p)}
  (hm : A.Monic) (hv : IsCoprime (ZkStarks.vanishingPoly H) A)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M c) (g : ZMod p)
  (a : ZkStarks.AIRChallenges (GaloisField p e)) (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (hd : 0 < air.reducedDegree) (w : Fin M → Polynomial (ZMod p)) (dq : ZkStarks.AIRDerivedQuotient air H g a P w)
  (y : GaloisField p e)
  (h₁ : Polynomial.X ^ air.reducedDegree - Polynomial.C y ∣ Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A)
  (h₂ :
    Polynomial.X ^ air.reducedDegree -
        Polynomial.C ((algebraMap (ZMod p) (GaloisField p e)) g ^ air.reducedDegree * y) ∣
      Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A)
  (i : Fin air.reducedDegree) :
  ZkStarks.Residue.recover air g a P hm hv (fun j => (AdjoinRoot.mk A) (w j)) y i =
    Polynomial.eval y (ZkStarks.residueComponents air.reducedDegree dq.quotient i)
```

Lean context

```lean -show (name := lean_context_26_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_26_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_26_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_26_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_26_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_26_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_26_4)
#check ZkStarks.airOverallConstraintPoly
```

```leanOutput lean_context_26_4
ZkStarks.airOverallConstraintPoly.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (g : ZMod p) (challenges : ZkStarks.AIRChallenges K)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M) (w : Fin M → Polynomial (ZMod p)) : Polynomial K
```

:::
::::

## Remark 5 (query exclusions and sampling)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `rem:air:zk`.

Zero belongs to the sampling domain when the trace and code domains omit zero and d is positive. Shift closure gives batch separation and powered trace exclusion gives coprimality. The rejection cost remains unanalyzed.

:::

::::claimComparison
:::paperColumn
Paper statement

The exclusions $`z,z^d\notin D` suffice for the batch denominators, since $`gD=D`. A component argument $`y=z^d` may belong to $`H\setminus H^d`. Division by $`v_H` modulo $`X^d-y` requires only that no element of $`H` have $`d`-th power $`y`. If $`\zeta\in F\setminus H` satisfies $`\zeta^d=1`, then for any $`a\in H` the point $`z=\zeta a` lies outside $`H`, yet $`z^d=a^d\in H^d`. The subgroup $`H^d` has order $`|H|/\gcd(|H|,d)`, so its membership test is a single exponentiation. Since $`D,H\subseteq\mathbb F_p^\times`, zero belongs to $`\mathcal Z_d`. Uniform rejection sampling takes expected polynomial time. Indeed, at most $`J=|D|+d(|D|+|H^d|)` points are excluded, so the expected number of draws is below two when $`|F|\gt 2J` and at most $`|F|\le 2J` otherwise.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_27_1)
#check ZkStarks.Residue.admissible
```

```leanOutput lean_output_27_1
ZkStarks.Residue.admissible {p e : ℕ} [Fact (Nat.Prime p)] (H D : Finset (ZMod p)) (d : ℕ) : Finset (GaloisField p e)
```

```lean -show (name := lean_output_27_2)
#check ZkStarks.Residue.zero_admissible
```

```leanOutput lean_output_27_2
ZkStarks.Residue.zero_admissible {p e d : ℕ} [Fact (Nat.Prime p)] {H D : Finset (ZMod p)} (hd : 0 < d) (hH : 0 ∉ H)
  (hD : 0 ∉ D) : 0 ∈ ZkStarks.Residue.admissible H D d
```

```lean -show (name := lean_output_27_3)
#check ZkStarks.Residue.separation
```

```leanOutput lean_output_27_3
ZkStarks.Residue.separation {p e d nF nD : ℕ} [Fact (Nat.Prime p)] {H D : Finset (ZMod p)} {g : ZMod p}
  {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)} (dom : ZkStarks.Residue.Domain H D g d)
  (qs : ZkStarks.Residue.Queries H D d Q T nF nD) {M : ℕ} (points : Fin nF → ↥Q) (x : ↥T)
  (j : ZkStarks.AIRBatch.Claim M d nF) :
  (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
    ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) d (fun i => ↑(points i)) j
```

```lean -show (name := lean_output_27_4)
#check ZkStarks.Residue.coprime
```

```leanOutput lean_output_27_4
ZkStarks.Residue.coprime {p e d nF nD : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)} {g : ZMod p}
  {Q : Finset (GaloisField p e)} {T : Finset (ZMod p)} (dom : ZkStarks.Residue.Domain H D g d)
  (qs : ZkStarks.Residue.Queries H D d Q T nF nD) :
  IsCoprime (ZkStarks.vanishingPoly H) (ZkStarks.baseFieldEnvelopePolynomial g d ⋯ Q T)
```

Lean context

```lean -show (name := lean_context_27_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_27_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_27_2)
#print ZkStarks.AIRBatch.Claim
```

```leanOutput lean_context_27_2
@[reducible, expose] def ZkStarks.AIRBatch.Claim : ℕ → ℕ → ℕ → Type :=
fun M d nF => Fin M × Fin nF × Bool ⊕ Fin d × Fin nF
```

```lean -show (name := lean_context_27_3)
#check ZkStarks.AIRBatch.point
```

```leanOutput lean_context_27_3
ZkStarks.AIRBatch.point.{u_1} {F : Type u_1} [Field F] {M d nF : ℕ} (g : F) (quotientPower : ℕ) (points : Fin nF → F) :
  ZkStarks.AIRBatch.Claim M d nF → F
```

```lean -show (name := lean_context_27_4)
#check ZkStarks.baseFieldEnvelopePolynomial
```

```leanOutput lean_context_27_4
ZkStarks.baseFieldEnvelopePolynomial {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p) (d_air : ℕ)
  (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Polynomial (ZMod p)
```

:::
::::

## Theorem 6 (AIR DEEP-ALI HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:air`.

The honest law derives the quotient from the sampled witness before the later coins. Lemma 3 and the full batch equality yield equal normalized laws for any common continuation. The ordered claim map may repeat points. Fit of the two degree-bounded polynomials is a separate condition in Remark 1.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol 3 is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_28_1)
#check ZkStarks.theorem6_protocol3_hvzk
```

```leanOutput lean_output_28_1
ZkStarks.theorem6_protocol3_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)}
  {h M C n_F n_D : ℕ} {Coins : Type u_1} {Next : Type u_2} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (g : ZMod p) (QF : GaloisField p e → Coins → Finset (GaloisField p e))
  (QD : GaloisField p e → Coins → Finset (ZMod p)) (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (hrules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (hsel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (qs : ∀ (a : GaloisField p e) (c : Coins), ZkStarks.Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)
  (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(QF a c))
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) (continuation : ZkStarks.FFTIdeal.View air QF QD → PMF Next) :
  (ZkStarks.FFTIdeal.honestLaw air g QF QD P dom htied points lambda early coins w hw).bind continuation =
    (ZkStarks.FFTIdeal.simulatorLaw air g QF QD P dom qs points lambda early coins).bind continuation
```

```lean -show (name := lean_output_28_2)
#check ZkStarks.FFTIdeal.honestLaw
```

```leanOutput lean_output_28_2
ZkStarks.FFTIdeal.honestLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {h M C : ℕ}
  {Coins : Type u_1} {D : Finset (ZMod p)} {n_F : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (g : ZMod p) (QF : GaloisField p e → Coins → Finset (GaloisField p e))
  (QD : GaloisField p e → Coins → Finset (ZMod p)) (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(QF a c))
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) : PMF (ZkStarks.FFTIdeal.View air QF QD)
```

```lean -show (name := lean_output_28_3)
#check ZkStarks.FFTIdeal.simulatorLaw
```

```leanOutput lean_output_28_3
ZkStarks.FFTIdeal.simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {h M C : ℕ}
  {Coins : Type u_1} {D : Finset (ZMod p)} {n_F n_D : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (g : ZMod p) (QF : GaloisField p e → Coins → Finset (GaloisField p e))
  (QD : GaloisField p e → Coins → Finset (ZMod p)) (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (qs : ∀ (a : GaloisField p e) (c : Coins), ZkStarks.Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(QF a c))
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) : PMF (ZkStarks.FFTIdeal.View air QF QD)
```

```lean -show (name := lean_output_28_4)
#check ZkStarks.FFTIdeal.polynomials_degree
```

```leanOutput lean_output_28_4
ZkStarks.FFTIdeal.polynomials_degree {p e : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {h M C : ℕ}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : Finset.image (fun x => g * x) H = H)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e)) (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (hrules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (hsel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (hd : 0 < air.reducedDegree) (s : ZkStarks.FFTIdeal.Source p h M) (i : Fin (M + air.reducedDegree)) :
  (ZkStarks.FFTIdeal.polynomials air g hH challenges P htied w hw hd s i).degree <
    ↑(H.card + ZkStarks.FFTIdeal.batchFreedom air.reducedDegree h)
```

Lean context

```lean -show (name := lean_context_28_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_28_1
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_28_2)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_28_2
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_28_3)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_28_3
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

```lean -show (name := lean_context_28_4)
#print ZkStarks.airTraceSatisfiesOnH
```

```leanOutput lean_context_28_4
@[expose] def ZkStarks.airTraceSatisfiesOnH.{u_1} : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] →
    {K : Type u_1} →
      [inst_1 : Field K] →
        [DecidableEq K] →
          [inst_3 : Algebra (ZMod p) K] →
            {M C : ℕ} →
              ZkStarks.AIRConstraintSystem p K M C → ZMod p → (Fin M → Polynomial (ZMod p)) → Finset (ZMod p) → Prop :=
fun {p} [Fact (Nat.Prime p)] {K} [Field K] [DecidableEq K] [Algebra (ZMod p) K] {M C} air g w H =>
  ∀ (i : Fin C) (x : ↥(ZkStarks.embeddedTraceDomain H)),
    (air.constraint i).eval (↑x) (ZkStarks.selectorEval air i ↑x) (ZkStarks.witnessEvalAt w ↑x)
        (ZkStarks.shiftedWitnessEvalAt g w ↑x) =
      0
```

:::
::::

## Independent masks in the auxiliary round

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 758 to 765.

Concatenating independent mask families gives the uniform joint source. A challenge between these draws may select the auxiliary trace before the AIR challenge.

:::

::::claimComparison
:::paperColumn
Paper statement

After receiving oracle access to the randomized witness polynomials $`\hat w_1(X),\ldots,\hat w_M(X)` and before making any query, the verifier samples $`\alpha` from a fixed public distribution independently of the witness and its randomizers. The prover computes the auxiliary columns over $`H` from $`\alpha` and the witness columns $`w_1,\ldots,w_M`. Each $`F`-valued column gives $`e` coordinate columns in a fixed basis $`b_1,\ldots,b_e` of $`F` over $`\mathbb F_p`. As before, the prover randomizes the low-degree extension $`a(X)` of each resulting base-field column outside the trace domain $`H`,

$$`\hat a(X)=a(X)+v_H(X)\cdot r(X),\qquad r(X)\leftarrow\mathbb F_p[X]^{\lt h},`

where the randomizers of the auxiliary columns are drawn independently of one another and of the randomizers of the witness columns. After receiving oracle access to these polynomials $`\hat a(X)`, the verifier samples $`\lambda` and the prover and verifier continue Protocol 3 with both sets of columns.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_29_1)
#check ZkStarks.Auxiliary.append_masks
```

```leanOutput lean_output_29_1
ZkStarks.Auxiliary.append_masks {p h M N : ℕ} [Fact (Nat.Prime p)] :
  ((ZkStarks.witnessMaskPMF p h M).bind fun r => PMF.map (Fin.append r) (ZkStarks.witnessMaskPMF p h N)) =
    ZkStarks.witnessMaskPMF p h (M + N)
```

```lean -show (name := lean_output_29_2)
#check ZkStarks.Auxiliary.twoRounds
```

```leanOutput lean_output_29_2
ZkStarks.Auxiliary.twoRounds.{u_1, u_2} {p h M N : ℕ} [Fact (Nat.Prime p)] {A : Type u_1} {V : Type u_2} (coins : PMF A)
  (run : A → (Fin (M + N) → ZkStarks.Prob.PolynomialsDegreeLt p h) → PMF V) : PMF (A × V)
```

Lean context

```lean -show (name := lean_context_29_1)
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_29_1
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_29_2)
#check ZkStarks.witnessMaskPMF
```

```leanOutput lean_context_29_2
ZkStarks.witnessMaskPMF (p h M : ℕ) [Fact (Nat.Prime p)] : PMF (Fin M → ZkStarks.Prob.PolynomialsDegreeLt p h)
```

:::
::::

## Expansion of extension constraints

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 767 to 769.

For a fixed challenge, linear substitution expands the auxiliary variables in both rows. Projecting the coefficients onto the same basis gives base-field constraints without increasing total degree. The expanded trace satisfies the resulting AIR exactly when the original constraints vanish on H.

:::

::::claimComparison
:::paperColumn
Paper statement

For fixed $`\alpha`, writing each $`F`-valued variable $`V` in an AIR constraint as $`V=\sum_{j=1}^e b_jV_j` and expanding the coefficients in the same basis gives coordinate constraints over $`\mathbb F_p`. The substitution is linear, so each coordinate constraint has at most the original total degree. On $`H` the coordinates take values in $`\mathbb F_p`, and hence the original constraint holds exactly when all its coordinate constraints hold. The number of columns and the parameters are fixed before the first round. In particular, $`d\ge1` is chosen so that $`d+1` bounds the total degree of every coordinate constraint for every $`\alpha`, and the degree of freedom $`h` satisfies (3) and $`\hat k-1\le 2|H|` with this $`d`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_30_1)
#check ZkStarks.Auxiliary.expand
```

```leanOutput lean_output_30_1
ZkStarks.Auxiliary.expand {p e M N : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  (P : ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N)) (k : Fin e) :
  ZkStarks.AIRConstraintPoly (ZMod p) (M + e * N)
```

```lean -show (name := lean_output_30_2)
#check ZkStarks.Auxiliary.expand_degree
```

```leanOutput lean_output_30_2
ZkStarks.Auxiliary.expand_degree {p e M N : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  (P : ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N)) (k : Fin e) :
  MvPolynomial.totalDegree (ZkStarks.Auxiliary.expand P k) ≤ MvPolynomial.totalDegree P
```

```lean -show (name := lean_output_30_3)
#check ZkStarks.Auxiliary.columns_degree
```

```leanOutput lean_output_30_3
ZkStarks.Auxiliary.columns_degree {p e M N : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (w : Fin M → Polynomial (ZMod p))
  (u : Fin N → Polynomial (GaloisField p e)) {n : ℕ} (hw : ∀ (i : Fin M), (w i).degree < ↑n)
  (hu : ∀ (j : Fin N), (u j).degree < ↑n) (i : Fin (M + e * N)) :
  (Fin.append w (ZkStarks.Auxiliary.columns u) i).degree < ↑n
```

```lean -show (name := lean_output_30_4)
#check ZkStarks.Auxiliary.rules
```

```leanOutput lean_output_30_4
ZkStarks.Auxiliary.rules {p e M N c : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N)) (s : Fin c → Polynomial (ZMod p)) (d : ℕ)
  (hP : ∀ (j : Fin c), MvPolynomial.totalDegree (P j) ≤ d + 1) (i : Fin (e * c)) :
  MvPolynomial.totalDegree (ZkStarks.Auxiliary.poly P i) ≤ (ZkStarks.Auxiliary.system P s d).reducedDegree + 1
```

```lean -show (name := lean_output_30_5)
#check ZkStarks.Auxiliary.tied
```

```leanOutput lean_output_30_5
ZkStarks.Auxiliary.tied {p e M N c : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N)) (s : Fin c → Polynomial (ZMod p)) (d : ℕ)
  (i : Fin (e * c)) :
  ZkStarks.AIRConstraintEvaluatorTied ((ZkStarks.Auxiliary.system P s d).constraint i) (ZkStarks.Auxiliary.poly P i)
```

```lean -show (name := lean_output_30_6)
#check ZkStarks.Auxiliary.satisfies_iff
```

```leanOutput lean_output_30_6
ZkStarks.Auxiliary.satisfies_iff {p e M N c : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (w : Fin M → Polynomial (ZMod p))
  (u : Fin N → Polynomial (GaloisField p e)) (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N))
  (s : Fin c → Polynomial (ZMod p)) (d : ℕ) (g : ZMod p) (H : Finset (ZMod p)) :
  ZkStarks.airTraceSatisfiesOnH (ZkStarks.Auxiliary.system P s d) g (Fin.append w (ZkStarks.Auxiliary.columns u)) H ↔
    ∀ (j : Fin c),
      ∀ x ∈ H,
        ZkStarks.airConstraintPolyEval (P j) ((algebraMap (ZMod p) (GaloisField p e)) x)
            ((algebraMap (ZMod p) (GaloisField p e)) (Polynomial.eval x (s j))) (ZkStarks.Auxiliary.mixed w u x)
            (ZkStarks.Auxiliary.mixed w u (g * x)) =
          0
```

Lean context

```lean -show (name := lean_context_30_1)
#check ZkStarks.Auxiliary.columns
```

```leanOutput lean_context_30_1
ZkStarks.Auxiliary.columns {p e N : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (u : Fin N → Polynomial (GaloisField p e))
  (i : Fin (e * N)) : Polynomial (ZMod p)
```

```lean -show (name := lean_context_30_2)
#check ZkStarks.Auxiliary.poly
```

```leanOutput lean_context_30_2
ZkStarks.Auxiliary.poly {p e M N c : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N)) (i : Fin (e * c)) :
  ZkStarks.AIRConstraintPoly (GaloisField p e) (M + e * N)
```

```lean -show (name := lean_context_30_3)
#check ZkStarks.Auxiliary.system
```

```leanOutput lean_context_30_3
ZkStarks.Auxiliary.system {p e M N c : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N)) (s : Fin c → Polynomial (ZMod p)) (d : ℕ) :
  ZkStarks.AIRConstraintSystem p (GaloisField p e) (M + e * N) (e * c)
```

```lean -show (name := lean_context_30_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_30_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Corollary 1 (challenge-dependent columns)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `cor:auxiliary-columns`.

Theorem 6 gives exact simulation for a fixed challenge with a satisfying augmented trace. The general composition lemma requires equality on the support of the challenge distribution. The two-round Protocol 3 theorem assumes a satisfying trace and the degree bounds for every value of the challenge type.

:::

::::claimComparison
:::paperColumn
Paper statement

Given only the public input and $`\alpha`, a simulator samples a view distributed exactly as in an honest execution with challenge $`\alpha`, for every valid witness for which the prover computes satisfying auxiliary columns at that challenge. In particular, if the prover obtains satisfying columns for every valid witness and every challenge $`\alpha` the verifier may sample, the modified protocol is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_31_1)
#check ZkStarks.Auxiliary.fixed_challenge
```

```leanOutput lean_output_31_1
ZkStarks.Auxiliary.fixed_challenge.{u_1, u_2, u_3} {p h M N : ℕ} [Fact (Nat.Prime p)] {e C n_F n_D : ℕ} [Fact (e > 0)]
  {H D : Finset (ZMod p)} {A : Type u_1} {Coins : Type u_2} {V : Type u_3} (alpha : A) (w : Fin M → Polynomial (ZMod p))
  (aux : A → (Fin M → Polynomial (ZMod p)) → Fin N → Polynomial (ZMod p))
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) (M + N) C) (g : ZMod p)
  (QF : GaloisField p e → Coins → Finset (GaloisField p e)) (QD : GaloisField p e → Coins → Finset (ZMod p))
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N))
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (rules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (qs : ∀ (a : GaloisField p e) (c : Coins), ZkStarks.Residue.Queries H D air.reducedDegree (QF a c) (QD a c) n_F n_D)
  (budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(QF a c))
  (beta : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hw : ZkStarks.airTraceSatisfiesOnH air g (Fin.append w (aux alpha w)) H)
  (degree : ∀ (i : Fin (M + N)), (Fin.append w (aux alpha w) i).degree < ↑H.card)
  (run : ZkStarks.FFTIdeal.View air QF QD → PMF V) :
  (ZkStarks.FFTIdeal.honestLaw air g QF QD P dom tied points beta early coins (Fin.append w (aux alpha w)) hw).bind
      run =
    (ZkStarks.FFTIdeal.simulatorLaw air g QF QD P dom qs points beta early coins).bind run
```

```lean -show (name := lean_output_31_2)
#check ZkStarks.Auxiliary.twoRounds_eq
```

```leanOutput lean_output_31_2
ZkStarks.Auxiliary.twoRounds_eq.{u_1, u_2} {p h M N : ℕ} [Fact (Nat.Prime p)] {A : Type u_1} {V : Type u_2}
  (coins : PMF A) (run : A → (Fin (M + N) → ZkStarks.Prob.PolynomialsDegreeLt p h) → PMF V) (sim : A → PMF V)
  (fixed : ∀ a ∈ coins.support, (ZkStarks.witnessMaskPMF p h (M + N)).bind (run a) = sim a) :
  ZkStarks.Auxiliary.twoRounds coins run = coins.bind fun a => PMF.map (fun x => (a, x)) (sim a)
```

```lean -show (name := lean_output_31_3)
#check ZkStarks.Auxiliary.twoRounds_protocol3_hvzk
```

```leanOutput lean_output_31_3
ZkStarks.Auxiliary.twoRounds_protocol3_hvzk.{u_1, u_2, u_3} {p h M N : ℕ} [Fact (Nat.Prime p)] {e C n_F n_D : ℕ}
  [Fact (e > 0)] {H D : Finset (ZMod p)} {A : Type u_1} {Coins : Type u_2} {V : Type u_3} (chal : PMF A)
  (w : Fin M → Polynomial (ZMod p)) (aux : A → (Fin M → Polynomial (ZMod p)) → Fin N → Polynomial (ZMod p))
  (air : A → ZkStarks.AIRConstraintSystem p (GaloisField p e) (M + N) C) (g : ZMod p)
  (QF : A → GaloisField p e → Coins → Finset (GaloisField p e)) (QD : A → GaloisField p e → Coins → Finset (ZMod p))
  (P : A → Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) (M + N))
  (tied : ∀ (alpha : A) (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied ((air alpha).constraint i) (P alpha i))
  (rules : ∀ (alpha : A) (i : Fin C), MvPolynomial.totalDegree (P alpha i) ≤ (air alpha).reducedDegree + 1)
  (sel : ∀ (alpha : A) (i : Fin C), ((air alpha).selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
  (dom : ∀ (alpha : A), ZkStarks.Residue.Domain H D g (air alpha).reducedDegree)
  (qs :
    ∀ (alpha : A) (a : GaloisField p e) (c : Coins),
      ZkStarks.Residue.Queries H D (air alpha).reducedDegree (QF alpha a c) (QD alpha a c) n_F n_D)
  (budget : ∀ (alpha : A), 2 * (air alpha).reducedDegree * (e * n_F + n_D) + n_D ≤ h)
  (points : (alpha : A) → (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(QF alpha a c))
  (beta : A → GaloisField p e → Coins → GaloisField p e) (early : A → PMF (GaloisField p e))
  (coins : A → GaloisField p e → PMF Coins)
  (hw : ∀ (alpha : A), ZkStarks.airTraceSatisfiesOnH (air alpha) g (Fin.append w (aux alpha w)) H)
  (degree : ∀ (alpha : A) (i : Fin (M + N)), (Fin.append w (aux alpha w) i).degree < ↑H.card)
  (run : (alpha : A) → ZkStarks.FFTIdeal.View (air alpha) (QF alpha) (QD alpha) → PMF V) :
  (ZkStarks.Auxiliary.twoRounds chal fun alpha s =>
      (ZkStarks.FFTIdeal.honestFromMasks (air alpha) g (QF alpha) (QD alpha) (P alpha) ⋯ ⋯ (points alpha) (beta alpha)
            (early alpha) (coins alpha) (Fin.append w (aux alpha w)) ⋯ s).bind
        (run alpha)) =
    chal.bind fun alpha =>
      PMF.map (fun x => (alpha, x))
        ((ZkStarks.FFTIdeal.simulatorLaw (air alpha) g (QF alpha) (QD alpha) (P alpha) ⋯ ⋯ (points alpha) (beta alpha)
              (early alpha) (coins alpha)).bind
          (run alpha))
```

Lean context

```lean -show (name := lean_context_31_1)
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_31_1
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_31_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_31_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_31_3)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_31_3
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

```lean -show (name := lean_context_31_4)
#print ZkStarks.airTraceSatisfiesOnH
```

```leanOutput lean_context_31_4
@[expose] def ZkStarks.airTraceSatisfiesOnH.{u_1} : {p : ℕ} →
  [inst : Fact (Nat.Prime p)] →
    {K : Type u_1} →
      [inst_1 : Field K] →
        [DecidableEq K] →
          [inst_3 : Algebra (ZMod p) K] →
            {M C : ℕ} →
              ZkStarks.AIRConstraintSystem p K M C → ZMod p → (Fin M → Polynomial (ZMod p)) → Finset (ZMod p) → Prop :=
fun {p} [Fact (Nat.Prime p)] {K} [Field K] [DecidableEq K] [Algebra (ZMod p) K] {M C} air g w H =>
  ∀ (i : Fin C) (x : ↥(ZkStarks.embeddedTraceDomain H)),
    (air.constraint i).eval (↑x) (ZkStarks.selectorEval air i ↑x) (ZkStarks.witnessEvalAt w ↑x)
        (ZkStarks.shiftedWitnessEvalAt g w ↑x) =
      0
```

:::
::::

# Other types of quotient decompositions

## Other types of quotient decompositions

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:other:decompositions`.

This is a section container. The canonical and Lagrange formulas and theorems have separate ledger entries.

:::

::::claimComparison
:::paperColumn
Paper statement

Other types of quotient decompositions

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Canonical quotient decomposition

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:quotient:canonical`, PDF Equation (7).

Ceiling-sized consecutive coefficient blocks reconstruct the actual AIR quotient. Each block satisfies the derived component degree bound.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`q(X) = \sum_{i=1}^{d} X^{\hat k\cdot (i-1)} \cdot q_i(X),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_33_1)
#check ZkStarks.canonicalDecompositionPolynomial
```

```leanOutput lean_output_33_1
ZkStarks.canonicalDecompositionPolynomial {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (components : Fin d → Polynomial (GaloisField p e)) : Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_33_2)
#check ZkStarks.canonicalAIRBlocks_decomposition
```

```leanOutput lean_output_33_2
ZkStarks.canonicalAIRBlocks_decomposition {p e : ℕ} [Fact (Nat.Prime p)] (k n : ℕ) (q : Polynomial (GaloisField p e)) :
  ZkStarks.canonicalDecompositionPolynomial k (ZkStarks.canonicalAIRBlocks k n q) = q
```

```lean -show (name := lean_output_33_3)
#check ZkStarks.canonicalAIRBlocks_degree_lt
```

```leanOutput lean_output_33_3
ZkStarks.canonicalAIRBlocks_degree_lt {p e : ℕ} [Fact (Nat.Prime p)] (k n : ℕ) (q : Polynomial (GaloisField p e))
  (hq : q.degree < ↑(k * (n + 1))) (i : Fin (n + 1)) : (ZkStarks.canonicalAIRBlocks k n q i).degree < ↑k
```

```lean -show (name := lean_output_33_4)
#check ZkStarks.canonicalBlockSize
```

```leanOutput lean_output_33_4
ZkStarks.canonicalBlockSize (N h n : ℕ) : ℕ
```

Lean context

```lean -show (name := lean_context_33_1)
#check ZkStarks.canonicalAIRBlocks
```

```leanOutput lean_context_33_1
ZkStarks.canonicalAIRBlocks {p e : ℕ} [Fact (Nat.Prime p)] (k n : ℕ) :
  Polynomial (GaloisField p e) → Fin (n + 1) → Polynomial (GaloisField p e)
```

:::
::::

## Canonical randomized decomposition identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:zk:quotient:canonical`, PDF Equation (8) after randomization.

The adjacent-mask construction preserves the canonical weighted decomposition as a polynomial identity, including its final component.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`q(X) = \sum_{i=1}^{d} X^{\hat k \cdot (i-1)} \cdot \hat q_i(X),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_34_1)
#check ZkStarks.canonicalRandomizedComponents
```

```leanOutput lean_output_34_1
ZkStarks.canonicalRandomizedComponents {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (randomizers : Fin (d - 1) → Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  Fin d → Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_34_2)
#check ZkStarks.canonicalDecompositionPolynomial_randomizedComponents
```

```leanOutput lean_output_34_2
ZkStarks.canonicalDecompositionPolynomial_randomizedComponents {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (randomizers : Fin (d - 1) → Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  ZkStarks.canonicalDecompositionPolynomial blockSize
      (ZkStarks.canonicalRandomizedComponents blockSize randomizers components) =
    ZkStarks.canonicalDecompositionPolynomial blockSize components
```

:::
::::

## Canonical randomized quotient components

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:canonical:randomized-quotients`.

Adjacent component masks add and subtract matching weighted terms. Their contributions cancel in the canonical weighted sum.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} \hat q_1(X) & = q_1(X) + X^{\hat k} \cdot t_1(X), \\ \hat q_2(X) & = q_2(X) + X^{\hat k} \cdot t_2(X) - t_1(X), \\\vdots&\\ \hat q_{d-1}(X) & = q_{d-1}(X) + X^{\hat k} \cdot t_{d-1}(X) - t_{d - 2}(X), \end{aligned}`

and eventually

$$`\begin{aligned} \hat q_{d}(X) & = q_{d}(X) - t_{d - 1}(X). \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_35_1)
#check ZkStarks.canonicalRandomizationStep
```

```leanOutput lean_output_35_1
ZkStarks.canonicalRandomizationStep {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ) (i : Fin (d - 1))
  (randomizer : Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  Fin d → Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_35_2)
#check ZkStarks.canonicalRandomizedComponents
```

```leanOutput lean_output_35_2
ZkStarks.canonicalRandomizedComponents {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (randomizers : Fin (d - 1) → Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  Fin d → Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_35_3)
#check ZkStarks.canonicalDecompositionPolynomial_randomizedComponents
```

```leanOutput lean_output_35_3
ZkStarks.canonicalDecompositionPolynomial_randomizedComponents {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (randomizers : Fin (d - 1) → Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  ZkStarks.canonicalDecompositionPolynomial blockSize
      (ZkStarks.canonicalRandomizedComponents blockSize randomizers components) =
    ZkStarks.canonicalDecompositionPolynomial blockSize components
```

:::
::::

## Canonical quotient-randomizer bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:canonical:degfreedom:quotient`, PDF Equation (9).

The quotient-mask query budget is used to interpolate cross-family changes in the proved opening law.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`n_F + n_D \leq h_p.`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_36_1)
#check ZkStarks.canonicalAIR_openings_simulator_correct
```

```leanOutput lean_output_36_1
ZkStarks.canonicalAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (k : ℕ)
  (data : ZkStarks.CanonicalAIRDecomposition air g challenges constraintPoly w H h k n) :
  ZkStarks.canonicalAIRHonestOpenings g qs w k n hp data.components =
    ZkStarks.canonicalAIRSimulatorOpenings air g qs challenges k n hp
```

Lean context

```lean -show (name := lean_context_36_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_36_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_36_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_36_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_36_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_36_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_36_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_36_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Canonical witness-randomizer bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:canonical:degfreedom:witness`, PDF Equation (10).

The lower witness-mask query budget is used in the opening theorem. The trace-size upper bound is not part of that theorem's assumptions.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`2 \cdot\left(e \cdot n_F + n_D\right) \leq h \leq |H|.`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_37_1)
#check ZkStarks.canonicalAIR_openings_simulator_correct
```

```leanOutput lean_output_37_1
ZkStarks.canonicalAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (k : ℕ)
  (data : ZkStarks.CanonicalAIRDecomposition air g challenges constraintPoly w H h k n) :
  ZkStarks.canonicalAIRHonestOpenings g qs w k n hp data.components =
    ZkStarks.canonicalAIRSimulatorOpenings air g qs challenges k n hp
```

Lean context

```lean -show (name := lean_context_37_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_37_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_37_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_37_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_37_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_37_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_37_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_37_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Lemma 4 (Canonical decomposition evaluation)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:canonicaldecomposition:evaluation`.

The joint opening measure follows from AIR satisfaction and the two masking budgets. `theorem7_canonical_opening_hvzk` states that it equals one simulator measure for every valid witness.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F\subseteq F\setminus(D\cup H)` and $`Q_D\subseteq D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations (9) and (10) hold. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the witness polynomials $`(w_1(X), \ldots, w_M(X))`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_38_1)
#check ZkStarks.theorem7_canonical_opening_hvzk
```

```leanOutput lean_output_38_1
ZkStarks.theorem7_canonical_opening_hvzk {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C hp : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i)) (k n : ℕ) :
  ZkStarks.PerfectHVZKAt (ZkStarks.canonicalAIRHonestOpeningPMF air g hH qs challenges constraintPoly h_tied k n hp)
    (ZkStarks.canonicalAIRSimulatorOpeningPMF air g qs challenges k n hp)
```

```lean -show (name := lean_output_38_2)
#check ZkStarks.canonicalAIR_transcript_simulator_correct
```

```leanOutput lean_output_38_2
ZkStarks.canonicalAIR_transcript_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C hp : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (k n : ℕ) :
  ZkStarks.canonicalAIRHonestTranscript g qs w k n hp
      (ZkStarks.CanonicalAIRDecomposition.ofSatisfaction air g hH challenges constraintPoly h_tied w hw h k
          n).components =
    ZkStarks.canonicalAIRSimulatorTranscript air g qs challenges k n hp
```

```lean -show (name := lean_output_38_3)
#check ZkStarks.canonicalPolynomialMaskLaw_eq_of_sum_eq
```

```leanOutput lean_output_38_3
ZkStarks.canonicalPolynomialMaskLaw_eq_of_sum_eq.{u_2} {n : ℕ} {F : Type u_2} [Field F] {hp : ℕ} [Fintype F]
  [MeasurableSpace F] [MeasurableSpace ↥(Polynomial.degreeLT F hp)]
  [DiscreteMeasurableSpace ↥(Polynomial.degreeLT F hp)] (Q : Finset F) (hQ : Q.card ≤ hp) (a : ↥Q → F)
  (q q' : Fin (n + 1) → ↥Q → F) (h : ZkStarks.canonicalValueSum a q' = ZkStarks.canonicalValueSum a q) :
  MeasureTheory.Measure.map (fun t => ZkStarks.canonicalMaskValues a q (ZkStarks.canonicalPolynomialMaskValues Q t))
      (ZkStarks.canonicalUniformMasks (↥(Polynomial.degreeLT F hp)) n) =
    MeasureTheory.Measure.map (fun t => ZkStarks.canonicalMaskValues a q' (ZkStarks.canonicalPolynomialMaskValues Q t))
      (ZkStarks.canonicalUniformMasks (↥(Polynomial.degreeLT F hp)) n)
```

```lean -show (name := lean_output_38_4)
#check ZkStarks.canonicalAIRHonestTranscript_eq_map
```

```leanOutput lean_output_38_4
ZkStarks.canonicalAIRHonestTranscript_eq_map {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} (g : ZMod p) (qs : ZkStarks.QuerySet' p e H h n_F n_D) (w : Fin M → Polynomial (ZMod p))
  (k n hp : ℕ)
  (components : (Fin M → ZkStarks.Prob.PolynomialsDegreeLt p h) → Fin (n + 1) → Polynomial (GaloisField p e)) :
  ZkStarks.canonicalAIRHonestTranscript g qs w k n hp components =
    MeasureTheory.Measure.map (ZkStarks.canonicalAIRProjectOpenings g qs)
      (ZkStarks.canonicalAIRHonestOpenings g qs w k n hp components)
```

Lean context

```lean -show (name := lean_context_38_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_38_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_38_2)
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_38_2
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_38_3)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_38_3
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_38_4)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_38_4
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

:::
::::

## Theorem 7 (Canonical decomposition HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:canonical`.

The honest source fixes witness oracles before the AIR challenge and computes its quotient blocks before later queries. A shared full polynomial family supplies openings and batching. Ceiling division gives the actual degree budget. The simulator constructs surrogates, and Lemma 2 equates the entire masked batch law before an abstract FRI continuation. Both source laws are normalized. Concrete hash and FRI security are outside this model.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol 3, with quotient decomposition (8) instead of (5), is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_39_1)
#check ZkStarks.theorem7_canonical_hvzk
```

```leanOutput lean_output_39_1
ZkStarks.theorem7_canonical_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} {Next : Type u_2}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_reduced : air.reducedDegree = n + 1)
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ air.reducedDegree + 1)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑(points a c j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.CanonicalIdeal.QueryView queries → PMF Next) :
  ((ZkStarks.CanonicalIdeal.honestLaw g queries air hH constraintPoly h_tied points lambda early coins w hw hp).bind
      fun v => continuation (ZkStarks.CanonicalIdeal.project g queries v)) =
    (ZkStarks.CanonicalIdeal.simulatorLaw g queries air points lambda early coins hp).bind fun v =>
      continuation (ZkStarks.CanonicalIdeal.project g queries v)
```

```lean -show (name := lean_output_39_2)
#check ZkStarks.CanonicalIdeal.honestLaw_eq_simulatorLaw
```

```leanOutput lean_output_39_2
ZkStarks.CanonicalIdeal.honestLaw_eq_simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (hg : g ≠ 0) (hH : Finset.image (fun x => g * x) H = H)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ n + 2)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑(points a c j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) :
  ZkStarks.CanonicalIdeal.honestLaw g queries air hH constraintPoly h_tied points lambda early coins w hw hp =
    ZkStarks.CanonicalIdeal.simulatorLaw g queries air points lambda early coins hp
```

```lean -show (name := lean_output_39_3)
#check ZkStarks.CanonicalIdeal.polynomials_degree
```

```leanOutput lean_output_39_3
ZkStarks.CanonicalIdeal.polynomials_degree {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M C n : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (hH : Finset.image (fun x => g * x) H = H) (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ n + 2)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (s : ZkStarks.CanonicalIdeal.Source p e h hp M n) (i : Fin (M + (n + 1))) :
  (ZkStarks.CanonicalIdeal.polynomials air g hH challenges constraintPoly h_tied w hw s i).degree <
    ↑(H.card + ZkStarks.CanonicalIdeal.batchFreedom h hp n)
```

Lean context

```lean -show (name := lean_context_39_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_39_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_39_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_39_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_39_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_39_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_39_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_39_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Lagrange quotient decomposition

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:Lagrange:decomposition`, PDF Equation (11).

Interpolation on the first n disjoint cosets and polynomial division for the final component construct a decomposition for every quotient polynomial, allowing an enlarged final degree.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} q(X) &= \sum_{i=1}^{d} L_{H_i}(X) \cdot q_i(X), \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_40_1)
#check ZkStarks.LagrangeCosetGeometry.components
```

```leanOutput lean_output_40_1
ZkStarks.LagrangeCosetGeometry.components.{u_1} {F : Type u_1} [Field F] {n : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F n) (q : Polynomial F) : Fin (n + 1) → Polynomial F
```

```lean -show (name := lean_output_40_2)
#check ZkStarks.LagrangeCosetGeometry.decomposition
```

```leanOutput lean_output_40_2
ZkStarks.LagrangeCosetGeometry.decomposition.{u_1} {F : Type u_1} [Field F] {n : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F n) (q : Polynomial F) : ∑ i, G.selector i * G.components q i = q
```

:::
::::

## Lagrange selector formula

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:Lagrange:selector`, PDF Equation (12).

Selectors are normalized products of the other coset vanishing polynomials. Their normalization and disjointness are public geometry hypotheses.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`L_{H_i}(X) = c_i \cdot \prod_{j\neq i} v_{H_j}(X)`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_41_1)
#check ZkStarks.lagrangeSelectorPolynomial
```

```leanOutput lean_output_41_1
ZkStarks.lagrangeSelectorPolynomial.{u_1} {F : Type u_1} [Field F] {n : ℕ} (vanishing : Fin (n + 1) → Polynomial F)
  (c : Fin (n + 1) → F) (i : Fin (n + 1)) : Polynomial F
```

```lean -show (name := lean_output_41_2)
#print ZkStarks.LagrangeCosetGeometry
```

```leanOutput lean_output_41_2
structure ZkStarks.LagrangeCosetGeometry.{u_1} (F : Type u_1) [Field F] (n : ℕ) : Type u_1
number of parameters: 3
fields:
  ZkStarks.LagrangeCosetGeometry.cosets : Fin (n + 1) → Finset F
  ZkStarks.LagrangeCosetGeometry.constants : Fin (n + 1) → F
  ZkStarks.LagrangeCosetGeometry.constants_ne_zero : ∀ (i : Fin (n + 1)), self.constants i ≠ 0
  ZkStarks.LagrangeCosetGeometry.disjoint : ∀ (i j : Fin (n + 1)), i ≠ j → Disjoint (self.cosets i) (self.cosets j)
  ZkStarks.LagrangeCosetGeometry.normalized : ∀ (i : Fin (n + 1)),
      ∀ x ∈ self.cosets i,
        Polynomial.eval x
            (ZkStarks.lagrangeSelectorPolynomial (fun j => Lagrange.nodal (self.cosets j) id) self.constants i) =
          1
constructor:
  ZkStarks.LagrangeCosetGeometry.mk.{u_1} {F : Type u_1} [Field F] {n : ℕ} (cosets : Fin (n + 1) → Finset F)
    (constants : Fin (n + 1) → F) (constants_ne_zero : ∀ (i : Fin (n + 1)), constants i ≠ 0)
    (disjoint : ∀ (i j : Fin (n + 1)), i ≠ j → Disjoint (cosets i) (cosets j))
    (normalized :
      ∀ (i : Fin (n + 1)),
        ∀ x ∈ cosets i,
          Polynomial.eval x (ZkStarks.lagrangeSelectorPolynomial (fun j => Lagrange.nodal (cosets j) id) constants i) =
            1) :
    ZkStarks.LagrangeCosetGeometry F n
```

:::
::::

## Lagrange randomized quotient components

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:zk:quotients:lagrange`, PDF Equations (13) and (14).

Defines the masked component polynomials and proves their evaluation formula, including the compensating final component.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} \hat q_i(X) &= q_i(X) + v_{H_i}(X) \cdot t_i(X) \in F[X]^{\lt  |H| + h_p}, \end{aligned}`

with $`t_i(X)\leftarrow F[X]^{\lt  h_p}` and $`h_p` as specified below, and

$$`\begin{aligned} \hat q_d(X) &= q_d(X) - v_{H_d}(X) \cdot \sum_{i=1}^{d-1} c_d^{-1}\cdot c_i\cdot t_i(X), \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_42_1)
#check ZkStarks.lagrangeMaskPolynomials
```

```leanOutput lean_output_42_1
ZkStarks.lagrangeMaskPolynomials.{u_1} {F : Type u_1} [Field F] {n : ℕ} (vanishing : Fin (n + 1) → Polynomial F)
  (c : Fin (n + 1) → F) (q : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial F) : Fin (n + 1) → Polynomial F
```

```lean -show (name := lean_output_42_2)
#check ZkStarks.eval_lagrangeMaskPolynomials
```

```leanOutput lean_output_42_2
ZkStarks.eval_lagrangeMaskPolynomials.{u_1} {F : Type u_1} [Field F] {n : ℕ} (vanishing : Fin (n + 1) → Polynomial F)
  (c : Fin (n + 1) → F) (q : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial F) (z : F) :
  (fun i => Polynomial.eval z (ZkStarks.lagrangeMaskPolynomials vanishing c q t i)) =
    ZkStarks.lagrangeMaskValues (fun i => Polynomial.eval z (vanishing i)) c (fun i => Polynomial.eval z (q i)) fun i =>
      Polynomial.eval z (t i)
```

Lean context

```lean -show (name := lean_context_42_1)
#check ZkStarks.lagrangeMaskValues
```

```leanOutput lean_context_42_1
ZkStarks.lagrangeMaskValues.{u_1} {F : Type u_1} [Field F] {n : ℕ} (v c q : Fin (n + 1) → F) (t : Fin n → F) :
  Fin (n + 1) → F
```

:::
::::

## Lagrange randomized decomposition identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:zk:quotient:lagrange`, PDF Equation (15).

The normalized selector products cancel every added mask, preserving the entire Lagrange quotient decomposition.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`q(X) = \sum_{i=1}^{d} L_{H_i}(X) \cdot \hat q_i(X).`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_43_1)
#check ZkStarks.LagrangeCosetGeometry.masked_decomposition
```

```leanOutput lean_output_43_1
ZkStarks.LagrangeCosetGeometry.masked_decomposition.{u_1} {F : Type u_1} [Field F] {n : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F n) (q : Polynomial F) (t : Fin n → Polynomial F) :
  ∑ i, G.selector i * ZkStarks.lagrangeMaskPolynomials G.vanishing G.constants (G.components q) t i = q
```

:::
::::

## Lagrange quotient-randomizer bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:lagrange:degfreedom:quotient`, PDF Equation (16).

The quotient-mask query budget is used to interpolate cross-family changes in the proved opening law.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`n_F + n_D \leq h_p,`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_44_1)
#check ZkStarks.lagrangeAIR_openings_simulator_correct
```

```leanOutput lean_output_44_1
ZkStarks.lagrangeAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) :
  ZkStarks.lagrangeAIRHonestOpenings G g qs w hp
      (ZkStarks.lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw) =
    ZkStarks.lagrangeAIRSimulatorOpenings G air g qs challenges hp
```

Lean context

```lean -show (name := lean_context_44_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_44_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_44_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_44_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_44_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_44_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_44_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_44_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Lagrange witness-randomizer bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:lagrange:degfreedom:witness`, PDF Equation (17).

The lower witness-mask query budget is used in the opening theorem. The trace-size upper bound is not part of that theorem's assumptions.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`2 \cdot\left(e \cdot n_F + n_D\right) \leq h \leq |H|.`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_45_1)
#check ZkStarks.lagrangeAIR_openings_simulator_correct
```

```leanOutput lean_output_45_1
ZkStarks.lagrangeAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) :
  ZkStarks.lagrangeAIRHonestOpenings G g qs w hp
      (ZkStarks.lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw) =
    ZkStarks.lagrangeAIRSimulatorOpenings G air g qs challenges hp
```

Lean context

```lean -show (name := lean_context_45_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_45_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_45_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_45_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_45_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_45_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_45_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_45_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Lemma 5 (Lagrange decomposition evaluation)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:lagrange:decomposition:evaluation`.

Disjoint cosets allow at most one vanishing factor at a query. The corresponding component then fixes the weighted total and the remaining masks act transitively. Interpolation over the query set gives the joint distribution.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F\subseteq F\setminus(D\cup H)` and $`Q_D\subseteq D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations (16) and (17) hold. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the witness polynomials $`(w_1(X), \ldots, w_M(X))`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_46_1)
#check ZkStarks.LagrangeCosetGeometry.only_zero
```

```leanOutput lean_output_46_1
ZkStarks.LagrangeCosetGeometry.only_zero.{u_1} {n : ℕ} {F : Type u_1} [Field F] (G : ZkStarks.LagrangeCosetGeometry F n)
  (z : F) (i j : Fin (n + 1)) (hi : Polynomial.eval z (G.vanishing i) = 0)
  (hj : Polynomial.eval z (G.vanishing j) = 0) : i = j
```

```lean -show (name := lean_output_46_2)
#check ZkStarks.lagrangeMaskValues_transitive
```

```leanOutput lean_output_46_2
ZkStarks.lagrangeMaskValues_transitive.{u_1} {F : Type u_1} [Field F] {n : ℕ} (v c q q' : Fin (n + 1) → F)
  (hv : ∀ (i j : Fin (n + 1)), v i = 0 → v j = 0 → i = j) (hc : ∀ (i : Fin (n + 1)), c i ≠ 0)
  (h : ZkStarks.lagrangeObservation v c q' = ZkStarks.lagrangeObservation v c q) :
  ∃ t, ZkStarks.lagrangeMaskValues v c q' t = q
```

```lean -show (name := lean_output_46_3)
#check ZkStarks.lagrangePolynomialMaskLaw_eq_of_sum_eq
```

```leanOutput lean_output_46_3
ZkStarks.lagrangePolynomialMaskLaw_eq_of_sum_eq.{u_1} {F : Type u_1} [Field F] {n hp : ℕ} [Fintype F]
  [MeasurableSpace F] [MeasurableSpace ↥(Polynomial.degreeLT F hp)]
  [DiscreteMeasurableSpace ↥(Polynomial.degreeLT F hp)] (Q : Finset F) (hQ : Q.card ≤ hp) (v : Fin (n + 1) → ↥Q → F)
  (c : Fin (n + 1) → F) (q q' : Fin (n + 1) → ↥Q → F)
  (hv : ∀ (z : ↥Q) (i j : Fin (n + 1)), v i z = 0 → v j z = 0 → i = j) (hc : ∀ (i : Fin (n + 1)), c i ≠ 0)
  (h :
    ∀ (z : ↥Q),
      (ZkStarks.lagrangeObservation (fun i => v i z) c fun i => q' i z) =
        ZkStarks.lagrangeObservation (fun i => v i z) c fun i => q i z) :
  ZkStarks.lagrangePolynomialMaskMeasure Q v c q = ZkStarks.lagrangePolynomialMaskMeasure Q v c q'
```

```lean -show (name := lean_output_46_4)
#check ZkStarks.lagrangeAIR_openings_simulator_correct
```

```leanOutput lean_output_46_4
ZkStarks.lagrangeAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) :
  ZkStarks.lagrangeAIRHonestOpenings G g qs w hp
      (ZkStarks.lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw) =
    ZkStarks.lagrangeAIRSimulatorOpenings G air g qs challenges hp
```

Lean context

```lean -show (name := lean_context_46_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_46_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_46_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_46_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_46_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_46_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_46_4)
#check ZkStarks.lagrangeObservation
```

```leanOutput lean_context_46_4
ZkStarks.lagrangeObservation.{u_1} {F : Type u_1} [Field F] {n : ℕ} (v c q : Fin (n + 1) → F) : F
```

:::
::::

## Theorem 8 (Lagrange decomposition HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:lagrange`.

Lemma 5 applies even on a decomposition coset. The full law retains trace disjointness and batch denominator separation. It uses the same sampled polynomials for both observations and the ordered batch, before any common randomized continuation.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol 3, with quotient decomposition (15) instead of (5), is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_47_1)
#check ZkStarks.theorem8_lagrange_hvzk
```

```leanOutput lean_output_47_1
ZkStarks.theorem8_lagrange_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} {Next : Type u_2} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (hcard : ∀ (i : Fin (n + 1)), (G.cosets i).card = H.card) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (g : ZMod p) (hg : g ≠ 0) (hH : Finset.image (fun x => g * x) H = H)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_reduced : air.reducedDegree = n + 1)
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ air.reducedDegree + 1)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑(points a c j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.LagrangeIdeal.FullQueryView queries → PMF Next) :
  ((ZkStarks.LagrangeIdeal.fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw
          hp).bind
      fun v => continuation (ZkStarks.LagrangeIdeal.fullProject g queries v)) =
    (ZkStarks.LagrangeIdeal.fullSimulatorLaw g queries G air points lambda early coins hp).bind fun v =>
      continuation (ZkStarks.LagrangeIdeal.fullProject g queries v)
```

```lean -show (name := lean_output_47_2)
#check ZkStarks.LagrangeIdeal.fullHonestLaw_eq_simulatorLaw
```

```leanOutput lean_output_47_2
ZkStarks.LagrangeIdeal.fullHonestLaw_eq_simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (hcard : ∀ (i : Fin (n + 1)), (G.cosets i).card = H.card)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (hg : g ≠ 0) (hH : Finset.image (fun x => g * x) H = H)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ n + 2)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑(points a c j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) :
  ZkStarks.LagrangeIdeal.fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw hp =
    ZkStarks.LagrangeIdeal.fullSimulatorLaw g queries G air points lambda early coins hp
```

```lean -show (name := lean_output_47_3)
#check ZkStarks.LagrangeIdeal.polynomials_degree
```

```leanOutput lean_output_47_3
ZkStarks.LagrangeIdeal.polynomials_degree {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M C n : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (hcard : ∀ (i : Fin (n + 1)), (G.cosets i).card = H.card) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (g : ZMod p) (hH : Finset.image (fun x => g * x) H = H) (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ n + 2)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (s : ZkStarks.LagrangeIdeal.Source p e h hp M n) (i : Fin (M + (n + 1))) :
  (ZkStarks.LagrangeIdeal.polynomials G air g hH challenges constraintPoly h_tied w hw s i).degree <
    ↑(H.card + max ((n + 2) * h) hp)
```

Lean context

```lean -show (name := lean_context_47_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_47_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_47_2)
#print ZkStarks.LagrangeCosetGeometry
```

```leanOutput lean_context_47_2
structure ZkStarks.LagrangeCosetGeometry.{u_1} (F : Type u_1) [Field F] (n : ℕ) : Type u_1
number of parameters: 3
fields:
  ZkStarks.LagrangeCosetGeometry.cosets : Fin (n + 1) → Finset F
  ZkStarks.LagrangeCosetGeometry.constants : Fin (n + 1) → F
  ZkStarks.LagrangeCosetGeometry.constants_ne_zero : ∀ (i : Fin (n + 1)), self.constants i ≠ 0
  ZkStarks.LagrangeCosetGeometry.disjoint : ∀ (i j : Fin (n + 1)), i ≠ j → Disjoint (self.cosets i) (self.cosets j)
  ZkStarks.LagrangeCosetGeometry.normalized : ∀ (i : Fin (n + 1)),
      ∀ x ∈ self.cosets i,
        Polynomial.eval x
            (ZkStarks.lagrangeSelectorPolynomial (fun j => Lagrange.nodal (self.cosets j) id) self.constants i) =
          1
constructor:
  ZkStarks.LagrangeCosetGeometry.mk.{u_1} {F : Type u_1} [Field F] {n : ℕ} (cosets : Fin (n + 1) → Finset F)
    (constants : Fin (n + 1) → F) (constants_ne_zero : ∀ (i : Fin (n + 1)), constants i ≠ 0)
    (disjoint : ∀ (i j : Fin (n + 1)), i ≠ j → Disjoint (cosets i) (cosets j))
    (normalized :
      ∀ (i : Fin (n + 1)),
        ∀ x ∈ cosets i,
          Polynomial.eval x (ZkStarks.lagrangeSelectorPolynomial (fun j => Lagrange.nodal (cosets j) id) constants i) =
            1) :
    ZkStarks.LagrangeCosetGeometry F n
```

```lean -show (name := lean_context_47_3)
#check ZkStarks.LagrangeIdeal.FullQueryView
```

```leanOutput lean_context_47_3
ZkStarks.LagrangeIdeal.FullQueryView.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h M n n_F n_D : ℕ} {Coins : Type u_1} (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D) :
  Type u_1
```

```lean -show (name := lean_context_47_4)
#check ZkStarks.LagrangeIdeal.fullHonestLaw
```

```leanOutput lean_context_47_4
ZkStarks.LagrangeIdeal.fullHonestLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (hH : Finset.image (fun x => g * x) H = H) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hp : ℕ) : PMF (ZkStarks.LagrangeIdeal.FullView g queries)
```

```lean -show (name := lean_context_47_5)
#check ZkStarks.LagrangeIdeal.fullSimulatorLaw
```

```leanOutput lean_context_47_5
ZkStarks.LagrangeIdeal.fullSimulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F → ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hp : ℕ) : PMF (ZkStarks.LagrangeIdeal.FullView g queries)
```

:::
::::

## Equation (18) (extra Lagrange quotient)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:zk:quotient:lagrange:coordinates`.

An empty final interpolation set gives the product selector and the extra quotient. The identity includes all compensating masks. The degree proof uses the smaller bound for the final polynomial.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`q(X)=\sum_{i=1}^d L_{H_i}(X)\cdot q_i(X)+v_{\bar H}(X)\cdot q_\ast(X),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_48_1)
#print ZkStarks.LagrangeCosetGeometry.Extra
```

```leanOutput lean_output_48_1
structure ZkStarks.LagrangeCosetGeometry.Extra.{u_1} {F : Type u_1} [Field F] {d : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F d) (N : ℕ) : Prop
number of parameters: 5
fields:
  ZkStarks.LagrangeCosetGeometry.Extra.first : ∀ (i : Fin d), (G.cosets i.castSucc).card = N
  ZkStarks.LagrangeCosetGeometry.Extra.last : G.cosets (Fin.last d) = ∅
  ZkStarks.LagrangeCosetGeometry.Extra.unit : G.constants (Fin.last d) = 1
constructor:
  ZkStarks.LagrangeCosetGeometry.Extra.mk.{u_1} {F : Type u_1} [Field F] {d : ℕ}
    {G : ZkStarks.LagrangeCosetGeometry F d} {N : ℕ} (first : ∀ (i : Fin d), (G.cosets i.castSucc).card = N)
    (last : G.cosets (Fin.last d) = ∅) (unit : G.constants (Fin.last d) = 1) : G.Extra N
```

```lean -show (name := lean_output_48_2)
#check ZkStarks.LagrangeCosetGeometry.extra_identity
```

```leanOutput lean_output_48_2
ZkStarks.LagrangeCosetGeometry.extra_identity.{u_1} {F : Type u_1} [Field F] {d N : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F d) (hG : G.Extra N) (q : Polynomial F) (t : Fin d → Polynomial F) :
  have u := ZkStarks.lagrangeMaskPolynomials G.vanishing G.constants (G.components q) t;
  ∑ i, G.selector i.castSucc * u i.castSucc +
      G.firstProduct * (G.components q (Fin.last d) - ∑ i, Polynomial.C (G.constants i.castSucc) * t i) =
    q
```

```lean -show (name := lean_output_48_3)
#check ZkStarks.LagrangeCosetGeometry.extra_last_degree
```

```leanOutput lean_output_48_3
ZkStarks.LagrangeCosetGeometry.extra_last_degree.{u_1} {F : Type u_1} [Field F] {d N extra : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F d) (hG : G.Extra N) (q : Polynomial F) (hq : q.degree < ↑(d * N + extra)) :
  (G.components q (Fin.last d)).degree < ↑extra
```

```lean -show (name := lean_output_48_4)
#check ZkStarks.LagrangeCosetGeometry.extra_masked_degree
```

```leanOutput lean_output_48_4
ZkStarks.LagrangeCosetGeometry.extra_masked_degree.{u_1} {F : Type u_1} [Field F] {d N extra hp : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F d) (hG : G.Extra N) (q : Polynomial F) (hq : q.degree < ↑(d * N + extra))
  (t : Fin d → ↥(Polynomial.degreeLT F hp)) (i : Fin (d + 1)) :
  (ZkStarks.lagrangeMaskPolynomials G.vanishing G.constants (G.components q) (fun j => ↑(t j)) i).degree <
    ↑(max (N + hp) extra)
```

:::
::::

## Corollary 2 (coordinate openings and batching)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `cor:lagrange:coordinates`.

The simulator interpolates on the conjugate closure. Reduction by a base polynomial commutes with coordinate projection. The protocol instances below supply the read maps and prove the opening laws, degree bounds and separation required by the batch theorem.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol 3, with quotient decomposition (8), (15) or (18) and the randomized components given in base-field coordinates, is perfect honest-verifier zero-knowledge if $`k-1\leq 2|H|` for the degree bound $`k` of the chosen decomposition and

$$`|\bar Q|\leq h_p,\qquad |\bar Q\cup g\bar Q|\leq h\leq |H|`

for all query sets $`Q_F\subseteq F\setminus(D\cup H)` and $`Q_D\subseteq D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_49_1)
#check ZkStarks.Coordinates.canonical
```

```leanOutput lean_output_49_1
ZkStarks.Coordinates.canonical {p e M n C h hp nF nD : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h nF nD)
  (witness : (ZkStarks.Prob.galoisClosure (ZkStarks.canonicalAIRWitnessQueries g qs)).card ≤ h)
  (masks : (ZkStarks.toyWitnessQuerySet qs).card ≤ hp) (a : ZkStarks.AIRChallenges (GaloisField p e))
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i)) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) :
  PMF.map (ZkStarks.CanonicalIdeal.observe g qs w (ZkStarks.CanonicalIdeal.maskedComponents air g hH a P tied w hw))
      (ZkStarks.CanonicalIdeal.sourcePMF p e h hp M n) =
    ZkStarks.CanonicalIdeal.openingPMF air g qs a (ZkStarks.canonicalBlockSize H.card h n) n hp
```

```lean -show (name := lean_output_49_2)
#check ZkStarks.Coordinates.lagrange
```

```leanOutput lean_output_49_2
ZkStarks.Coordinates.lagrange {p e M n C h hp nF nD : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h nF nD)
  (witness : (ZkStarks.Prob.galoisClosure (ZkStarks.canonicalAIRWitnessQueries g qs)).card ≤ h)
  (masks : (ZkStarks.toyWitnessQuerySet qs).card ≤ hp) (a : ZkStarks.AIRChallenges (GaloisField p e))
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i)) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) :
  PMF.map (ZkStarks.LagrangeIdeal.observe g qs w (ZkStarks.LagrangeIdeal.maskedComponents G air g hH a P tied w hw))
      (ZkStarks.LagrangeIdeal.sourcePMF p e h hp M n) =
    ZkStarks.LagrangeIdeal.openingPMF G air g qs a hp
```

```lean -show (name := lean_output_49_3)
#check ZkStarks.Coordinates.from_closure
```

```leanOutput lean_output_49_3
ZkStarks.Coordinates.from_closure {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (l : GaloisField p e →ₗ[ZMod p] ZMod p) (f r : Polynomial (GaloisField p e))
  (agree : ∀ z ∈ ZkStarks.galoisClosure Q, Polynomial.eval z f = Polynomial.eval z r) (z : ↥Q) :
  Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) (↑z) (ZkStarks.Coordinates.project l f) =
    Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) (↑z) (ZkStarks.Coordinates.project l r)
```

```lean -show (name := lean_output_49_4)
#check ZkStarks.Coordinates.oracle_values
```

```leanOutput lean_output_49_4
ZkStarks.Coordinates.oracle_values {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (l : Option (GaloisField p e →ₗ[ZMod p] ZMod p)) (f : Polynomial (GaloisField p e))
  (v : ↥(ZkStarks.Prob.galoisClosure Q) → GaloisField p e)
  (hv : ∀ (z : ↥(ZkStarks.Prob.galoisClosure Q)), Polynomial.eval (↑z) f = v z) (z : ↥Q) :
  Polynomial.eval (↑z) (ZkStarks.Coordinates.oracle l f) = ZkStarks.Coordinates.values Q l v z
```

```lean -show (name := lean_output_49_5)
#check ZkStarks.Coordinates.fullLaw
```

```leanOutput lean_output_49_5
ZkStarks.Coordinates.fullLaw.{u_1, u_2, u_3, u_4, u_5} {p e h m : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {Early : Type u_1} {Coins : Type u_2} {S : Type u_3} {I : Type u_4} [Fintype I]
  {V : Early → Coins → Type u_5} (Q : Early → Coins → Fin m → Finset (GaloisField p e))
  (T : Early → Coins → Finset (ZMod p)) (beta : Early → Coins → GaloisField p e) (family : Early → Coins → I → Fin m)
  (points : Early → Coins → I → GaloisField p e) (l : Fin m → Option (GaloisField p e →ₗ[ZMod p] ZMod p))
  (size : ∀ (a : Early) (c : Coins) (i : Fin m), (Q a c i).card ≤ H.card + h)
  (claims : ∀ (a : Early) (c : Coins) (j : I), points a c j ∈ Q a c (family a c j))
  (fri : ∀ (a : Early) (c : Coins) (i : Fin m), ∀ x ∈ T a c, (algebraMap (ZMod p) (GaloisField p e)) x ∈ Q a c i)
  (safe : ∀ (a : Early) (c : Coins) (x : ↥(T a c)) (j : I), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points a c j)
  (source : PMF S) (early : PMF Early) (coins : Early → PMF Coins) (observe : (a : Early) → (c : Coins) → S → V a c)
  (polys : Early → S → Fin m → Polynomial (GaloisField p e)) (sim : (a : Early) → (c : Coins) → PMF (V a c))
  (read : (a : Early) → (c : Coins) → V a c → (i : Fin m) → ↥(ZkStarks.Prob.galoisClosure (Q a c i)) → GaloisField p e)
  (degree : ∀ (a : Early) (s : S) (i : Fin m), (polys a s i).degree < ↑H.card + ↑h)
  (agree :
    ∀ (a : Early) (c : Coins) (s : S) (i : Fin m) (z : ↥(ZkStarks.Prob.galoisClosure (Q a c i))),
      Polynomial.eval (↑z) (polys a s i) = read a c (observe a c s) i z)
  (openings : ∀ (a : Early) (c : Coins), PMF.map (observe a c) source = sim a c) :
  (ZkStarks.IdealOraclePMF.honestLaw T beta family points source early coins observe fun a s i =>
      ZkStarks.Coordinates.oracle (l i) (polys a s i)) =
    ZkStarks.IdealOraclePMF.simulatorLaw Q T beta family points early coins sim fun a c v i =>
      ZkStarks.Coordinates.values (Q a c i) (l i) (read a c v i)
```

Lean context

```lean -show (name := lean_context_49_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_49_1
structure ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) :
  Type
number of parameters: 8
fields:
  ZkStarks.QuerySet'.Q_F : Finset (GaloisField p e)
  ZkStarks.QuerySet'.Q_D : Finset (ZMod p)
  ZkStarks.QuerySet'.h_Q_F_card : self.Q_F.card ≤ n_F
  ZkStarks.QuerySet'.h_Q_D_card : self.Q_D.card ≤ n_D
  ZkStarks.QuerySet'.h_Q_F_disjoint : ∀ q ∈ self.Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.QuerySet'.h_Q_D_disjoint : ∀ q ∈ self.Q_D, q ∉ H
constructor:
  ZkStarks.QuerySet'.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
    (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) (h_Q_F_card : Q_F.card ≤ n_F) (h_Q_D_card : Q_D.card ≤ n_D)
    (h_Q_F_disjoint : ∀ q ∈ Q_F, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_Q_D_disjoint : ∀ q ∈ Q_D, q ∉ H) : ZkStarks.QuerySet' p e H h n_F n_D
```

```lean -show (name := lean_context_49_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_49_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_49_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_49_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_49_4)
#check ZkStarks.Prob.galoisClosure
```

```leanOutput lean_context_49_4
ZkStarks.Prob.galoisClosure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) :
  Finset (GaloisField p e)
```

:::
::::

## Coordinate protocols for canonical and Lagrange components

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 1064 to 1065.

Each masked component supplies one oracle per basis coordinate. Both query patterns allow repeated draws. The verifier sees only the requested values and the masked batch. The three theorems prove equality after any common randomized continuation. Equation (18) uses the smaller bound for the extra quotient.

:::

::::claimComparison
:::paperColumn
Paper statement

At each $`z\in\bar Q` the simulator chooses a component with nonzero coefficient in the identity for the given decomposition. It samples the other component values independently and uniformly in $`F` over all points and determines the remaining value from this identity and $`q(z)`. It then interpolates the components over $`\bar Q` and evaluates their coordinate polynomials over $`Q`. This gives the required joint distribution of the evaluation claims. Since every DEEP quotient has degree less than $`k-1`, the remaining transcript is simulated as in the proof of Theorem 8, using Lemma 2.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_50_1)
#check ZkStarks.Coordinates.canonical_hvzk
```

```leanOutput lean_output_50_1
ZkStarks.Coordinates.canonical_hvzk.{u_1, u_2} {p e M n nF C h hp : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H D : Finset (ZMod p)} {Coins : Type u_1} {Next : Type u_2} (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (disj : Disjoint H D) (domain : Finset.image (fun x => g * x) D = D)
  (both : Bool) (q : GaloisField p e → Coins → ZkStarks.Coordinates.Draw p e nF)
  (bounds : ∀ (a : GaloisField p e) (c : Coins), (q a c).Bounds H D g both h hp)
  (beta : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p))
  (run : ZkStarks.Coordinates.View g 1 both q M (n + 1) → PMF Next)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (rules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (deg : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (reduced : air.reducedDegree = n + 1) :
  (ZkStarks.Coordinates.honest g 1 both q beta early coins H (ZkStarks.CanonicalIdeal.batchFreedom h hp n)
          (ZkStarks.CanonicalIdeal.sourcePMF p e h hp M n) fun a =>
          ZkStarks.CanonicalIdeal.polynomials air g hH { lambda := a } P tied w hw).bind
      run =
    (ZkStarks.Coordinates.simulator g 1 both q beta early coins H (ZkStarks.CanonicalIdeal.batchFreedom h hp n)
          fun a c =>
          PMF.map (⋯.narrow hg hH disj)
            (ZkStarks.CanonicalIdeal.openingPMF air g (⋯.enlarged hg hH disj) { lambda := a }
              (ZkStarks.canonicalBlockSize H.card h n) n hp)).bind
      run
```

```lean -show (name := lean_output_50_2)
#check ZkStarks.Coordinates.lagrange_hvzk
```

```leanOutput lean_output_50_2
ZkStarks.Coordinates.lagrange_hvzk.{u_1, u_2} {p e M n nF C h hp : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H D : Finset (ZMod p)} {Coins : Type u_1} {Next : Type u_2} (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (disj : Disjoint H D) (domain : Finset.image (fun x => g * x) D = D)
  (both : Bool) (q : GaloisField p e → Coins → ZkStarks.Coordinates.Draw p e nF)
  (bounds : ∀ (a : GaloisField p e) (c : Coins), (q a c).Bounds H D g both h hp)
  (beta : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p))
  (run : ZkStarks.Coordinates.View g 1 both q M (n + 1) → PMF Next)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (rules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (deg : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (card : ∀ (i : Fin (n + 1)), (G.cosets i).card = H.card)
  (reduced : air.reducedDegree = n + 1) :
  (ZkStarks.Coordinates.honest g 1 both q beta early coins H (max ((n + 2) * h) hp)
          (ZkStarks.LagrangeIdeal.sourcePMF p e h hp M n) fun a =>
          ZkStarks.LagrangeIdeal.polynomials G air g hH { lambda := a } P tied w hw).bind
      run =
    (ZkStarks.Coordinates.simulator g 1 both q beta early coins H (max ((n + 2) * h) hp) fun a c =>
          PMF.map (⋯.narrow hg hH disj)
            (ZkStarks.LagrangeIdeal.openingPMF G air g (⋯.enlarged hg hH disj) { lambda := a } hp)).bind
      run
```

```lean -show (name := lean_output_50_3)
#check ZkStarks.Coordinates.extra_hvzk
```

```leanOutput lean_output_50_3
ZkStarks.Coordinates.extra_hvzk.{u_1, u_2} {p e M n nF C h hp : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H D : Finset (ZMod p)} {Coins : Type u_1} {Next : Type u_2} (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (disj : Disjoint H D) (domain : Finset.image (fun x => g * x) D = D)
  (both : Bool) (q : GaloisField p e → Coins → ZkStarks.Coordinates.Draw p e nF)
  (bounds : ∀ (a : GaloisField p e) (c : Coins), (q a c).Bounds H D g both h hp)
  (beta : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p))
  (run : ZkStarks.Coordinates.View g 1 both q M (n + 1) → PMF Next)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (rules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (deg : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (extra : G.Extra H.card) (reduced : air.reducedDegree = n) :
  (ZkStarks.Coordinates.honest g 1 both q beta early coins H (ZkStarks.Coordinates.extraFreedom H.card h hp n)
          (ZkStarks.LagrangeIdeal.sourcePMF p e h hp M n) fun a =>
          ZkStarks.LagrangeIdeal.polynomials G air g hH { lambda := a } P tied w hw).bind
      run =
    (ZkStarks.Coordinates.simulator g 1 both q beta early coins H (ZkStarks.Coordinates.extraFreedom H.card h hp n)
          fun a c =>
          PMF.map (⋯.narrow hg hH disj)
            (ZkStarks.LagrangeIdeal.openingPMF G air g (⋯.enlarged hg hH disj) { lambda := a } hp)).bind
      run
```

```lean -show (name := lean_output_50_4)
#check ZkStarks.Coordinates.extraFreedom_eq
```

```leanOutput lean_output_50_4
ZkStarks.Coordinates.extraFreedom_eq (N h hp d : ℕ) :
  N + ZkStarks.Coordinates.extraFreedom N h hp d = max (max (N + h) (N + hp)) ((d + 1) * h)
```

```lean -show (name := lean_output_50_5)
#print ZkStarks.Coordinates.Draw.Bounds
```

```leanOutput lean_output_50_5
structure ZkStarks.Coordinates.Draw.Bounds {p e nF : ℕ} [Fact (Nat.Prime p)] (q : ZkStarks.Coordinates.Draw p e nF)
  (H D : Finset (ZMod p)) (g : ZMod p) (both : Bool) (h hp : ℕ) : Prop
number of parameters: 11
fields:
  ZkStarks.Coordinates.Draw.Bounds.deep : ∀ z ∈ ZkStarks.IdealOraclePMF.support q.z,
      z ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H ∧
        z ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D
  ZkStarks.Coordinates.Draw.Bounds.fri : q.T ⊆ D
  ZkStarks.Coordinates.Draw.Bounds.masks : (ZkStarks.galoisClosure (q.nodes g 1 both)).card ≤ hp
  ZkStarks.Coordinates.Draw.Bounds.witness : (q.rows g both).card ≤ h
constructor:
  ZkStarks.Coordinates.Draw.Bounds.mk {p e nF : ℕ} [Fact (Nat.Prime p)] {q : ZkStarks.Coordinates.Draw p e nF}
    {H D : Finset (ZMod p)} {g : ZMod p} {both : Bool} {h hp : ℕ}
    (deep :
      ∀ z ∈ ZkStarks.IdealOraclePMF.support q.z,
        z ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H ∧
          z ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D)
    (fri : q.T ⊆ D) (masks : (ZkStarks.galoisClosure (q.nodes g 1 both)).card ≤ hp)
    (witness : (q.rows g both).card ≤ h) : q.Bounds H D g both h hp
```

```lean -show (name := lean_output_50_6)
#check ZkStarks.Coordinates.basis
```

```leanOutput lean_output_50_6
ZkStarks.Coordinates.basis (p e : ℕ) [Fact (Nat.Prime p)] [Fact (e > 0)] :
  Module.Basis (Fin e) (ZMod p) (GaloisField p e)
```

```lean -show (name := lean_output_50_7)
#check ZkStarks.Coordinates.slot
```

```leanOutput lean_output_50_7
ZkStarks.Coordinates.slot {e M d : ℕ} : Fin (M + e * d) → Fin (M + d)
```

```lean -show (name := lean_output_50_8)
#check ZkStarks.Coordinates.coordinate
```

```leanOutput lean_output_50_8
ZkStarks.Coordinates.coordinate {p e M d : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] :
  Fin (M + e * d) → Option (GaloisField p e →ₗ[ZMod p] ZMod p)
```

```lean -show (name := lean_output_50_9)
#check ZkStarks.Coordinates.Draw.restrict_observe
```

```leanOutput lean_output_50_9
ZkStarks.Coordinates.Draw.restrict_observe {p e M d nF : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  (q : ZkStarks.Coordinates.Draw p e nF) (g : ZMod p) (power : ℕ) (both : Bool)
  (f : Fin (M + d) → Polynomial (GaloisField p e)) (i : Fin (M + e * d)) (z : ↥(q.sets g power both i)) :
  q.restrict g power both (q.observe g power both f) i z =
    Polynomial.eval (↑z)
      (ZkStarks.Coordinates.oracle (ZkStarks.Coordinates.coordinate i) (f (ZkStarks.Coordinates.slot i)))
```

```lean -show (name := lean_output_50_10)
#check ZkStarks.Coordinates.protocol
```

```leanOutput lean_output_50_10
ZkStarks.Coordinates.protocol.{u_1, u_2} {p e M d nF k : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)}
  {Coins : Type u_1} {S : Type u_2} (g : ZMod p) (power : ℕ) (both : Bool)
  (q : GaloisField p e → Coins → ZkStarks.Coordinates.Draw p e nF) (beta : GaloisField p e → Coins → GaloisField p e)
  (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins) (hg : g ≠ 0)
  (domain : Finset.image (fun x => g * x) D = D)
  (deep :
    ∀ (a : GaloisField p e) (c : Coins),
      ∀ z ∈ ZkStarks.IdealOraclePMF.support (q a c).z,
        z ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D ∧
          z ^ power ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) D)
  (fri : ∀ (a : GaloisField p e) (c : Coins), (q a c).T ⊆ D)
  (size :
    ∀ (a : GaloisField p e) (c : Coins),
      ((q a c).traceNodes g).card ≤ H.card + k ∧ ((q a c).nodes g power both).card ≤ H.card + k)
  (source : PMF S) (f : GaloisField p e → S → Fin (M + d) → Polynomial (GaloisField p e))
  (sim : (a : GaloisField p e) → (c : Coins) → PMF ((q a c).Raw g power both M d))
  (degree : ∀ (a : GaloisField p e) (s : S) (i : Fin (M + d)), (f a s i).degree < ↑H.card + ↑k)
  (openings :
    ∀ (a : GaloisField p e) (c : Coins), PMF.map (fun s => (q a c).observe g power both (f a s)) source = sim a c) :
  ZkStarks.Coordinates.honest g power both q beta early coins H k source f =
    ZkStarks.Coordinates.simulator g power both q beta early coins H k sim
```

Lean context

```lean -show (name := lean_context_50_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_50_1
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_50_2)
#print ZkStarks.Coordinates.Draw
```

```leanOutput lean_context_50_2
structure ZkStarks.Coordinates.Draw (p e nF : ℕ) [Fact (Nat.Prime p)] : Type
number of parameters: 4
fields:
  ZkStarks.Coordinates.Draw.z : Fin nF → GaloisField p e
  ZkStarks.Coordinates.Draw.T : Finset (ZMod p)
constructor:
  ZkStarks.Coordinates.Draw.mk {p e nF : ℕ} [Fact (Nat.Prime p)] (z : Fin nF → GaloisField p e) (T : Finset (ZMod p)) :
    ZkStarks.Coordinates.Draw p e nF
```

```lean -show (name := lean_context_50_3)
#print ZkStarks.Coordinates.View
```

```leanOutput lean_context_50_3
@[reducible, expose] def ZkStarks.Coordinates.View.{u_1} : {p e nF : ℕ} →
  [inst : Fact (Nat.Prime p)] →
    [Fact (e > 0)] →
      {Coins : Type u_1} →
        ZMod p → ℕ → Bool → (GaloisField p e → Coins → ZkStarks.Coordinates.Draw p e nF) → ℕ → ℕ → Type (max 0 u_1) :=
fun {p e nF} [Fact (Nat.Prime p)] [Fact (e > 0)] {Coins} g power both q M d =>
  ZkStarks.IdealOraclePMF.View (fun a c => (q a c).T) fun a c =>
    (i : Fin (M + e * d)) → ↥((q a c).sets g power both i) → GaloisField p e
```

```lean -show (name := lean_context_50_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_50_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

## Coordinate mask budgets

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 1067 to 1068.

Interpolation uses the closure of component queries. Witness reduction uses its union with the shifted closure. The cardinality lemma counts both ordinary rows and the extra twice-shifted row for shifted claims.

:::

::::claimComparison
:::paperColumn
Paper statement

For $`Q=Q_F\cup Q_D`, we have $`|\bar Q|\leq e\cdot n_F+n_D` and $`|\bar Q\cup g\bar Q|\leq 2\cdot(e\cdot n_F+n_D)`, since $`|\overline{Q_F}|\leq e\cdot n_F` and $`Q_D\subseteq\mathbb F_p`. When the coordinate polynomials are also opened at $`g\cdot z`, the simulator needs the witness values at $`g^2\cdot z` to compute $`q(g\cdot z)` by (4). Counting the conjugates of these points gives the sufficient bounds $`2\cdot e\cdot n_F+n_D\leq h_p` and $`3\cdot e\cdot n_F+2\cdot n_D\leq h\leq |H|`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_51_1)
#check ZkStarks.Coordinates.witness_budget
```

```leanOutput lean_output_51_1
ZkStarks.Coordinates.witness_budget {p e h : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (S : Finset (GaloisField p e))
  (hs : (ZkStarks.galoisClosure S).card ≤ h) : ZkStarks.Prob.EvaluationRangeDegreeReduction S h
```

```lean -show (name := lean_output_51_2)
#check ZkStarks.Coordinates.mask_budget
```

```leanOutput lean_output_51_2
ZkStarks.Coordinates.mask_budget {p e hp : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (hs : (ZkStarks.Prob.galoisClosure Q).card ≤ hp) (values : ↥(ZkStarks.galoisClosure Q) → GaloisField p e) :
  ∃ t, ∀ (z : ↥(ZkStarks.galoisClosure Q)), Polynomial.eval ↑z ↑t = values z
```

```lean -show (name := lean_output_51_3)
#check ZkStarks.Coordinates.row_counts
```

```leanOutput lean_output_51_3
ZkStarks.Coordinates.row_counts {p e nF nD : ℕ} [Fact (Nat.Prime p)] (Z T : Finset (GaloisField p e))
  (b : GaloisField p e) (hz : Z.card ≤ e * nF) (ht : T.card ≤ nD) :
  have shift := fun S => Finset.image (fun x => b * x) S;
  have plain := Z ∪ T;
  have both := plain ∪ shift Z;
  plain.card ≤ e * nF + nD ∧
    (plain ∪ shift plain).card ≤ 2 * (e * nF + nD) ∧
      both.card ≤ 2 * e * nF + nD ∧ (both ∪ shift both).card ≤ 3 * e * nF + 2 * nD
```

Lean context

```lean -show (name := lean_context_51_1)
#check ZkStarks.Prob.galoisClosure
```

```leanOutput lean_context_51_1
ZkStarks.Prob.galoisClosure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) :
  Finset (GaloisField p e)
```

:::
::::

## FFT coordinates on conjugate arguments

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 1070 to 1071.

A single uniform residue source supplies the trace and component values on conjugate points. The batch uses the powered DEEP points and the original FRI positions. The full protocol keeps the original FFT witness budget.

:::

::::claimComparison
:::paperColumn
Paper statement

For the FFT decomposition of Protocol 3, the witness bound (3) suffices for opening the coordinate polynomials at $`z^d` for $`z\in Q_F` and at $`x\in Q_D`. For every conjugate $`y` of these arguments, both $`X^d-y` and $`X^d-g^dy` divide the polynomial $`A(X)` in the proof of Lemma 3. Hence the same witness residues determine all $`q_j(y)` for fixed $`\lambda`, and interpolation over these points gives the evaluations of the coordinate polynomials as above.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_52_1)
#check ZkStarks.Coordinates.fft_hvzk
```

```leanOutput lean_output_52_1
ZkStarks.Coordinates.fft_hvzk.{u_1, u_2} {p e M nF nD C h : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H D : Finset (ZMod p)} {Coins : Type u_1} {Next : Type u_2}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (rules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (pos : 1 ≤ h)
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (q : GaloisField p e → Coins → ZkStarks.Coordinates.Draw p e nF)
  (qs :
    ∀ (a : GaloisField p e) (c : Coins),
      ZkStarks.Residue.Queries H D air.reducedDegree (ZkStarks.IdealOraclePMF.support (q a c).z) (q a c).T nF nD)
  (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) (beta : GaloisField p e → Coins → GaloisField p e)
  (early : PMF (GaloisField p e)) (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (degree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (run : ZkStarks.Coordinates.View g air.reducedDegree false q M air.reducedDegree → PMF Next) :
  (ZkStarks.Coordinates.honest g air.reducedDegree false q beta early coins H
          (ZkStarks.FFTIdeal.batchFreedom air.reducedDegree h) (ZkStarks.witnessMaskPMF p h M) fun a =>
          ZkStarks.FFTIdeal.polynomials air g ⋯ { lambda := a } P tied w hw ⋯).bind
      run =
    (ZkStarks.Coordinates.simulator g air.reducedDegree false q beta early coins H
          (ZkStarks.FFTIdeal.batchFreedom air.reducedDegree h) fun a c => (q a c).fftSimulator g air a P dom ⋯).bind
      run
```

```lean -show (name := lean_output_52_2)
#check ZkStarks.Coordinates.fft_closure
```

```leanOutput lean_output_52_2
ZkStarks.Coordinates.fft_closure {p e M C h nF nD : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {Q : Finset (GaloisField p e)} {T D : Finset (ZMod p)} {g : ZMod p}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (a : ZkStarks.AIRChallenges (GaloisField p e))
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (qs : ZkStarks.Residue.Queries H D air.reducedDegree Q T nF nD) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
  have Y := Finset.image (fun x => x ^ air.reducedDegree) Q ∪ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) T;
  have R := ZkStarks.airQ1 g Q ∪ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) T;
  have m := ⋯;
  PMF.map
      (fun s =>
        (fun x => ZkStarks.witnessEvalAt (ZkStarks.canonicalAIRRandomizedWitness H w s) ↑x, fun i z =>
          Polynomial.eval (↑z) ((ZkStarks.FFTIdeal.quotientWitness air g ⋯ a P tied w hw ⋯ s).components i)))
      (ZkStarks.witnessMaskPMF p h M) =
    PMF.map
      (fun r =>
        (fun x => ZkStarks.witnessEvalAt (ZkStarks.Residue.representative m r) ↑x, fun i y =>
          ZkStarks.Residue.recover air g a P m ⋯ r (↑y) i))
      ZkStarks.FiniteLaw.uniform
```

```lean -show (name := lean_output_52_3)
#check ZkStarks.Coordinates.fft
```

```leanOutput lean_output_52_3
ZkStarks.Coordinates.fft {p e M C h nF nD : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {Q : Finset (GaloisField p e)} {T D : Finset (ZMod p)} {g : ZMod p}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (a : ZkStarks.AIRChallenges (GaloisField p e))
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (dom : ZkStarks.Residue.Domain H D g air.reducedDegree)
  (qs : ZkStarks.Residue.Queries H D air.reducedDegree Q T nF nD) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (budget : 2 * air.reducedDegree * (e * nF + nD) + nD ≤ h) :
  have Y := Finset.image (fun x => x ^ air.reducedDegree) Q ∪ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) T;
  have R := ZkStarks.airQ1 g Q ∪ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) T;
  have m := ⋯;
  PMF.map
      (fun s =>
        (fun x => ZkStarks.witnessEvalAt (ZkStarks.canonicalAIRRandomizedWitness H w s) ↑x, fun i l z =>
          Polynomial.eval (↑z)
            (ZkStarks.Coordinates.oracle (some l)
              ((ZkStarks.FFTIdeal.quotientWitness air g ⋯ a P tied w hw ⋯ s).components i))))
      (ZkStarks.witnessMaskPMF p h M) =
    PMF.map
      (fun r =>
        (fun x => ZkStarks.witnessEvalAt (ZkStarks.Residue.representative m r) ↑x, fun i l =>
          ZkStarks.Coordinates.values Y (some l) fun y => ZkStarks.Residue.recover air g a P m ⋯ r (↑y) i))
      ZkStarks.FiniteLaw.uniform
```

```lean -show (name := lean_output_52_4)
#check ZkStarks.Coordinates.conjugate_factor
```

```leanOutput lean_output_52_4
ZkStarks.Coordinates.conjugate_factor {p e : ℕ} [Fact (Nat.Prime p)] {A : Polynomial (ZMod p)} {d : ℕ}
  {y : GaloisField p e}
  (hy : Polynomial.X ^ d - Polynomial.C y ∣ Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A) (i : ℕ) :
  Polynomial.X ^ d - Polynomial.C (y ^ p ^ i) ∣ Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A
```

```lean -show (name := lean_output_52_5)
#check ZkStarks.Residue.recover_eq
```

```leanOutput lean_output_52_5
ZkStarks.Residue.recover_eq {p e M c : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {A : Polynomial (ZMod p)}
  (hm : A.Monic) (hv : IsCoprime (ZkStarks.vanishingPoly H) A)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M c) (g : ZMod p)
  (a : ZkStarks.AIRChallenges (GaloisField p e)) (P : Fin c → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (hd : 0 < air.reducedDegree) (w : Fin M → Polynomial (ZMod p)) (dq : ZkStarks.AIRDerivedQuotient air H g a P w)
  (y : GaloisField p e)
  (h₁ : Polynomial.X ^ air.reducedDegree - Polynomial.C y ∣ Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A)
  (h₂ :
    Polynomial.X ^ air.reducedDegree -
        Polynomial.C ((algebraMap (ZMod p) (GaloisField p e)) g ^ air.reducedDegree * y) ∣
      Polynomial.map (algebraMap (ZMod p) (GaloisField p e)) A)
  (i : Fin air.reducedDegree) :
  ZkStarks.Residue.recover air g a P hm hv (fun j => (AdjoinRoot.mk A) (w j)) y i =
    Polynomial.eval y (ZkStarks.residueComponents air.reducedDegree dq.quotient i)
```

```lean -show (name := lean_output_52_6)
#check ZkStarks.Coordinates.from_closure
```

```leanOutput lean_output_52_6
ZkStarks.Coordinates.from_closure {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (l : GaloisField p e →ₗ[ZMod p] ZMod p) (f r : Polynomial (GaloisField p e))
  (agree : ∀ z ∈ ZkStarks.galoisClosure Q, Polynomial.eval z f = Polynomial.eval z r) (z : ↥Q) :
  Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) (↑z) (ZkStarks.Coordinates.project l f) =
    Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) (↑z) (ZkStarks.Coordinates.project l r)
```

Lean context

```lean -show (name := lean_context_52_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_52_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_52_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_52_2
structure ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
number of parameters: 7
fields:
  ZkStarks.AIRConstraintSystem.selector : Fin C → Polynomial (ZMod p)
  ZkStarks.AIRConstraintSystem.constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M
  ZkStarks.AIRConstraintSystem.reducedDegree : ℕ
constructor:
  ZkStarks.AIRConstraintSystem.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} (selector : Fin C → Polynomial (ZMod p)) (constraint : Fin C → ZkStarks.AIRConstraintEvaluator K M)
    (reducedDegree : ℕ) : ZkStarks.AIRConstraintSystem p K M C
```

```lean -show (name := lean_context_52_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_52_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_52_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_52_4
structure ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ}
  (e : ZkStarks.AIRConstraintEvaluator K M) (P : ZkStarks.AIRConstraintPoly K M) : Prop
number of parameters: 5
fields:
  ZkStarks.AIRConstraintEvaluatorTied.eval_eq : ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
      e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w'
constructor:
  ZkStarks.AIRConstraintEvaluatorTied.mk.{u_1} {K : Type u_1} [Field K] {M : ℕ}
    {e : ZkStarks.AIRConstraintEvaluator K M} {P : ZkStarks.AIRConstraintPoly K M}
    (eval_eq :
      ∀ (x sv : K) (w w' : ZkStarks.WitnessValueVector K M),
        e.eval x sv w w' = ZkStarks.airConstraintPolyEval P x sv w w') :
    ZkStarks.AIRConstraintEvaluatorTied e P
```

:::
::::

# Practical considerations

## Practical considerations

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:practice`, PDF Section 5.

Section 5 gives implementation and cost analysis. It does not state a formal zero-knowledge theorem.

:::

::::claimComparison
:::paperColumn
Paper statement

Practical considerations

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Section 5 commitment and hashing claim

:::claimMeta
Coverage status is `documented`.

The paper location is Section 5, lines 1092–1099.

This is an implementation-cost claim about FRI commitments and wide traces. The repository does not model commitment cost.

:::

::::claimComparison
:::paperColumn
Paper statement

The size of the evaluation domain $`D` can be kept, at the cost of only a single additional commitment in the batching step of FRI. (Recall that using $`\mathsf{RS}[F,D,\hat k]` with $`\hat k = |H| + \lceil (d+1)/d\cdot h \rceil` in the batching step of FRI does not have significant impact on the overall sampling parameter $`n_D`.) Therefore, in the wide trace regime with many column polynomials to be committed, the hashing costs remain essentially the same.

If the prover runs FRI on the batch polynomial itself, as in Remark 3, the sampling parameter $`n_D` is chosen for the code $`\mathsf{RS}[F,D,K]` tested by the verifier. In Protocol 3 each DEEP quotient in (2) has degree less than $`\hat k-1` and the mask polynomial $`R` ranges over $`F[X]^{\lt \hat k-1}`, so the code must have $`K\geq\hat k-1` to contain the evaluations of every batch polynomial the honest prover can produce.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Section 5 arithmetic cost estimates

:::claimMeta
Coverage status is `documented`.

The paper location is Section 5, lines 1129–1140.

The FFT and arithmetic ratios are asymptotic estimates, not proof claims used by the Lean zero-knowledge results.

:::

::::claimComparison
:::paperColumn
Paper statement

Hence the overall increase of the arithmetic cost per witness column is expected to be roughly

$$`C_\text{zk}/C_\text{non-zk}\approx \left(1 + \frac{4}{3\cdot \log|H|}\right),`

neglecting the $`O(h\cdot \log h)` term. In configurations where $`d \cdot |H| \lt  |D|`, $`\mathsf{Eval}(|H|+h,h)` can be dropped and we obtain the estimate

$$`C_\text{zk}/C_\text{non-zk}\approx \left(1 + \frac{1}{ \log|H|}\right),`

neglecting an $`O(h)` term. In wide trace AIRs, these two ratios are expected to be an upper bound for the overhead.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Table 1 (benchmark scope)

:::claimMeta
Coverage status is `excluded`.

The paper location is LaTeX label `tab:falcon`.

The caption identifies the benchmark. Measured costs and security estimates lie outside the ideal-oracle model.

:::

::::claimComparison
:::paperColumn
Paper statement

The cost of zero-knowledge, including salted commitments, at a target of $`100` bits of proven security, measured on an Apple M4 Pro with $`12` threads.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Fiat-Shamir compilation

:::claimMeta
Coverage status is `excluded`.

The paper location is V2 lines 1165 to 1168.

Salted commitments, random-oracle simulation and concrete Merkle leaves require separate security arguments. Every revealed entry must be covered by the joint observation law.

:::

::::claimComparison
:::paperColumn
Paper statement

The prover hashes each Merkle leaf with an independent uniform salt and uses a fresh uniform salt for each round's Fiat-Shamir challenge. If the salts have $`\kappa` bits and the total number of leaves and of hash queries by the distinguisher is polynomial in $`\kappa`, the simulation argument of Theorem 26.2.1 in \[Building Cryptographic Proofs from Hash Functions\] bounds the zero-knowledge error of one proof in the classical programmable random oracle model by that of the IOP plus a negligible term. A Merkle opening reveals all entries of the leaf, so the IOP simulator must reproduce their joint distribution with the other openings, as in Remark 3 for the first folding step. If the query sets in our bounds account for these entries, the IOP simulation is exact, except in the visible-abort variant of Appendix A, where its error is the abort probability.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

# Formalization in Lean

## Section 6 (formalization snapshot)

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:lean`.

The manuscript describes the older ePrint development. Its splitting, distinct nonzero point and Lagrange avoidance assumptions no longer describe Theorems 6 and 8 here. This revision also proves the coefficient split and cyclic completeness.

:::

::::claimComparison
:::paperColumn
Paper statement

Formalization in Lean

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

# Open problems

## Section 7 (open problems)

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:open`.

Research directions lie outside the finite distribution equalities tracked here.

:::

::::claimComparison
:::paperColumn
Paper statement

Open problems

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

# Appendix A: Permutation arguments

## Appendix A permutation arguments

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:permutation`, PDF Appendix A.

Appendix A treats critical points, cyclic completeness and the statistical effect of a visible abort separately.

:::

::::claimComparison
:::paperColumn
Paper statement

Permutation arguments

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Permutation grand-product identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:grand:product`, PDF Equation (19).

Equal products and a nonzero denominator give ratio one. This direction requires no permutation soundness argument.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\prod_{x\in H} \frac{\alpha - w_1(x)}{\alpha - w_2(x)} = 1.`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_61_1)
#check ZkStarks.grandProductRatio
```

```leanOutput lean_output_61_1
ZkStarks.grandProductRatio.{u_1, u_2} {ι : Type u_1} {F : Type u_2} [Field F] (H : Finset ι) (alpha : F)
  (w₁ w₂ : ι → F) : F
```

```lean -show (name := lean_output_61_2)
#check ZkStarks.grandProductRatio_eq_one_of_products_eq
```

```leanOutput lean_output_61_2
ZkStarks.grandProductRatio_eq_one_of_products_eq.{u_1, u_2} {ι : Type u_1} {F : Type u_2} [Field F] (H : Finset ι)
  (alpha : F) (w₁ w₂ : ι → F) (h_products : ∏ x ∈ H, (alpha - w₁ x) = ∏ x ∈ H, (alpha - w₂ x))
  (h_denominator : ∏ x ∈ H, (alpha - w₂ x) ≠ 0) : ZkStarks.grandProductRatio H alpha w₁ w₂ = 1
```

:::
::::

## Running-product initial constraint

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:running:product:initial:constraint`, PDF Equation (20).

The initial value is one. The cyclic construction below enforces this boundary even at critical challenges.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} (Z(x) - 1) \cdot L_1(x) &= 0, \end{aligned}`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_62_1)
#print ZkStarks.runningProductInitialConstraint
```

```leanOutput lean_output_62_1
@[expose] def ZkStarks.runningProductInitialConstraint.{u_1} : {F : Type u_1} → [Field F] → F → F → Prop :=
fun {F} [Field F] L₁ Z => L₁ * (Z - 1) = 0
```

:::
::::

## Running-product incremental constraint

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:running:product:incremental:constraint`, PDF Equation (21).

This scalar transition applies to adjacent nodes, including the last step back to the initial node. The global construction below uses the muted transition.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} Z(g\cdot x)\cdot (\alpha - w_2(x)) &= Z(x)\cdot (\alpha - w_1(x)), \end{aligned}`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_63_1)
#print ZkStarks.runningProductIncrementalConstraint
```

```leanOutput lean_output_63_1
@[expose] def ZkStarks.runningProductIncrementalConstraint.{u_1} : {F : Type u_1} →
  [Field F] → F → F → F → F → F → Prop :=
fun {F} [Field F] alpha w₁ w₂ Z Znext => Znext * (alpha - w₂) = Z * (alpha - w₁)
```

:::
::::

## Statistical distance for one visible abort

:::claimMeta
Coverage status is `checked`.

The paper location is V2 line 1250.

Under a uniform challenge and a common completed view on success, replacing exactly the challenges in R by a distinguishable abort gives event distance equal to the mass of R. This calculation assumes the stated abort behavior.

:::

::::claimComparison
:::paperColumn
Paper statement

If the prover visibly aborts exactly when $`\alpha\in R`, the statistical distance between the honest and simulated views for one execution is therefore $`\Pr[\alpha\in R]=|R|/|F|\leq |H|/|F|` for uniform $`\alpha`.

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_64_1)
#check ZkStarks.visibleAbort_distance
```

```leanOutput lean_output_64_1
ZkStarks.visibleAbort_distance.{u_1, u_2} {F : Type u_1} [Field F] {V : Type u_2} [Fintype F] (R : Finset F)
  (μ : PMF (F × V)) (uniform : PMF.map Prod.fst μ = ZkStarks.FiniteLaw.uniform) :
  have honest := PMF.map (fun v => (v.1, if v.1 ∈ R then none else some v.2)) μ;
  have sim := PMF.map (fun v => (v.1, some v.2)) μ;
  ⨆ E, honest.toOuterMeasure E - sim.toOuterMeasure E = ↑R.card / ↑(Fintype.card F)
```

Lean context

```lean -show (name := lean_context_64_1)
#check ZkStarks.FiniteLaw.uniform
```

```leanOutput lean_context_64_1
ZkStarks.FiniteLaw.uniform.{u_1} {A : Type u_1} [Fintype A] [Nonempty A] : PMF A
```

:::
::::

## Original running-product critical-point failures

:::claimMeta
Coverage status is `checked`.

The paper location is Appendix A, discussion before the weakened constraint.

Proves local inconsistency when a backward critical point meets the first boundary, or a forward critical point meets the last boundary.

:::

::::claimComparison
:::paperColumn
Paper statement

It now depends on the position of forward and backward propagation points (if present), whether the constraint system is satisfiable.

* If the first critical point on $`H` is a backward propagation point, including the case $`x=1`, then this contradicts the initial boundary condition imposed by (20). Likewise, if the last critical point of the domain is a forward propagation point.

* If both first and last critical points are of the respective other types, then the prover may choose $`Z` throughout zero between these points. On the remaining interval around $`x= 1` the values of $`Z` are uniquely determined from (20) together with (21), and the resulting $`Z(X)` satisfies the constraints over the entire domain $`H`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_65_1)
#check ZkStarks.originalRunningProduct_unsatisfiable_at_first_backward_critical_point
```

```leanOutput lean_output_65_1
ZkStarks.originalRunningProduct_unsatisfiable_at_first_backward_critical_point.{u_1} {F : Type u_1} [Field F]
  (alpha w₁ : F) (h₁ : w₁ ≠ alpha) :
  ¬∃ Z Znext,
      ZkStarks.runningProductInitialConstraint 1 Z ∧ ZkStarks.runningProductIncrementalConstraint alpha w₁ alpha Z Znext
```

```lean -show (name := lean_output_65_2)
#check ZkStarks.originalRunningProduct_unsatisfiable_at_last_forward_critical_point
```

```leanOutput lean_output_65_2
ZkStarks.originalRunningProduct_unsatisfiable_at_last_forward_critical_point.{u_1} {F : Type u_1} [Field F]
  (alpha w₂ : F) (h₂ : w₂ ≠ alpha) :
  ¬∃ Z Znext,
      ZkStarks.runningProductInitialConstraint 1 Znext ∧
        ZkStarks.runningProductIncrementalConstraint alpha alpha w₂ Z Znext
```

:::
::::

## Muted complete running-product constraint

:::claimMeta
Coverage status is `checked`.

The paper location is Appendix A, lines 1287–1293.

The modified transition agrees with the original at regular points and accepts the two critical boundary cases. The cyclic construction below treats all positions.

:::

::::claimComparison
:::paperColumn
Paper statement

This leads to the following weakened, but complete system of constraints:

$$`\begin{aligned} L_1(x)\cdot (Z(x) - 1) &= 0, \\ (\alpha - w_1(x))\cdot (\alpha - w_2(x))\cdot \big(Z(g\cdot x)\cdot (\alpha - w_2(x)) - Z(x)\cdot (\alpha - w_1(x))\big) & = 0, \end{aligned}`

for all $`x\in H`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_66_1)
#print ZkStarks.mutedRunningProductIncrementalConstraint
```

```leanOutput lean_output_66_1
@[expose] def ZkStarks.mutedRunningProductIncrementalConstraint.{u_1} : {F : Type u_1} →
  [Field F] → F → F → F → F → F → Prop :=
fun {F} [Field F] alpha w₁ w₂ Z Znext => (alpha - w₁) * (alpha - w₂) * (Znext * (alpha - w₂) - Z * (alpha - w₁)) = 0
```

```lean -show (name := lean_output_66_2)
#check ZkStarks.mutedRunningProductIncrementalConstraint_iff_of_regular
```

```leanOutput lean_output_66_2
ZkStarks.mutedRunningProductIncrementalConstraint_iff_of_regular.{u_1} {F : Type u_1} [Field F]
  {alpha w₁ w₂ Z Znext : F} (h₁ : alpha - w₁ ≠ 0) (h₂ : alpha - w₂ ≠ 0) :
  ZkStarks.mutedRunningProductIncrementalConstraint alpha w₁ w₂ Z Znext ↔
    ZkStarks.runningProductIncrementalConstraint alpha w₁ w₂ Z Znext
```

```lean -show (name := lean_output_66_3)
#check ZkStarks.mutedRunningProduct_accepts_first_backward_critical_point
```

```leanOutput lean_output_66_3
ZkStarks.mutedRunningProduct_accepts_first_backward_critical_point.{u_1} {F : Type u_1} [Field F] (alpha w₁ Znext : F) :
  ZkStarks.runningProductInitialConstraint 1 1 ∧
    ZkStarks.mutedRunningProductIncrementalConstraint alpha w₁ alpha 1 Znext
```

```lean -show (name := lean_output_66_4)
#check ZkStarks.mutedRunningProduct_accepts_last_forward_critical_point
```

```leanOutput lean_output_66_4
ZkStarks.mutedRunningProduct_accepts_last_forward_critical_point.{u_1} {F : Type u_1} [Field F] (alpha w₂ Z : F) :
  ZkStarks.runningProductInitialConstraint 1 1 ∧ ZkStarks.mutedRunningProductIncrementalConstraint alpha alpha w₂ Z 1
```

:::
::::

## Global cyclic completeness

:::claimMeta
Coverage status is `checked`.

The paper location is V2 lines 1299 to 1301.

Given distinct cyclic nodes and equal products, interpolation supplies a polynomial of degree below the cycle length. It starts at one and satisfies every muted transition, including wraparound.

:::

::::claimComparison
:::paperColumn
Paper statement

In the presence of critical points, the prover may craft a satisfying polynomial $`Z(X)` as indicated above in the second case. If $`g^a` and $`g^b` are the first and last critical points in the order $`1,g,\ldots,g^{|H|-1}`, set $`Z(g^j)=0` for $`a\lt j\le b` and propagate from $`Z(1)=1` forward to $`g^a` and backward to $`g^{b+1}`. Both factors are nonzero on the transitions used for propagation, while each remaining transition is muted or has zero on both sides, so interpolating the row values over $`H` gives a satisfying $`Z(X)`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_67_1)
#check ZkStarks.cycleMultipliers
```

```leanOutput lean_output_67_1
ZkStarks.cycleMultipliers.{u_1} {F : Type u_1} [Field F] {n : ℕ} (a b : ℕ → F)
  (same : ∏ i ∈ Finset.range n, a i = ∏ i ∈ Finset.range n, b i) :
  ∃ r, ∏ i ∈ Finset.range n, r i = 1 ∧ ∀ i < n, a i ≠ 0 → b i ≠ 0 → r i * b i = a i
```

```lean -show (name := lean_output_67_2)
#check ZkStarks.mutedRunningProduct_complete
```

```leanOutput lean_output_67_2
ZkStarks.mutedRunningProduct_complete.{u_1} {F : Type u_1} [Field F] {n : ℕ} (hn : 0 < n) (x : ℕ → F)
  (hinj : Set.InjOn x ↑(Finset.range n)) (wrap : x n = x 0) (alpha : F) (w₁ w₂ : ℕ → F)
  (same : ∏ i ∈ Finset.range n, (alpha - w₁ i) = ∏ i ∈ Finset.range n, (alpha - w₂ i)) :
  ∃ Z,
    Z.degree < ↑n ∧
      Polynomial.eval (x 0) Z = 1 ∧
        ∀ i < n,
          ZkStarks.mutedRunningProductIncrementalConstraint alpha (w₁ i) (w₂ i) (Polynomial.eval (x i) Z)
            (Polynomial.eval (x (i + 1)) Z)
```

:::
::::

## Permutation soundness bound

:::claimMeta
Coverage status is `excluded`.

The paper location is V2 lines 1312 to 1315.

Completeness for equal products does not establish the acceptance bound for unequal multisets. The latter is a soundness claim.

:::

::::claimComparison
:::paperColumn
Paper statement

For fixed columns with unequal multisets of values, let $`U=\{w_i(x):x\in H,\ i=1,2\}`. For $`\alpha` outside $`U`, the recursion from $`Z(1)=1` stays nonzero, so a satisfying $`Z` gives (19) by multiplication around $`H`. Hence $`\alpha` is a root of the difference of the two monic product polynomials in $`Y`. Their root multiplicities differ and their leading terms cancel, so this difference is nonzero of degree at most $`|H|-1`. Thus for uniform $`\alpha\in F` the probability that the modified constraints admit a $`Z` is at most $`(|U|+|H|-1)/|F|`.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Fractional decomposition and leakage

:::claimMeta
Coverage status is `documented`.

The paper location is Appendix A, lines 1317–1321.

The disclosure example and statistical recommendation for logarithmic derivatives are outside the running-product proof.

:::

::::claimComparison
:::paperColumn
Paper statement

In certain applications (e.g. zero-knowledge virtual machines) permutation arguments are combined with lookup arguments into an overall argument based on fractional decompositions. For such arguments, perfect zero-knowledge is often too costly, and we suggest using statistical zero-knowledge.

For $`\alpha\notin R`, the logarithmic derivative argument \[Multivariate lookups based on logarithmic derivatives\] uses a running sum with increment $`1/(\alpha-w_1(x))-1/(\alpha-w_2(x))`. With an auxiliary column for the inverses $`1/(\alpha-w_1(x))`, the recursion becomes a polynomial constraint after multiplication by $`\alpha-w_2(x)`. Summing the increments shows that the recursion holds also at the last point of the domain exactly when $`\sum_{x\in H}1/(\alpha-w_1(x))=\sum_{x\in H}1/(\alpha-w_2(x))`, so the verifier need not receive either sum. Sending either sum can reveal a witness value even on a successful run. For example, if $`w_1` and $`w_2` are constant with value $`a`, their common sum $`s=|H|/(\alpha-a)` gives $`a=\alpha-|H|/s`. With the two auxiliary columns randomized as in Corollary 1 and the sums kept private, a visible abort on $`R` gives the same statistical distance as for the original grand product.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::
