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

The ledger contains `56` items. Of these, `45` are checked,
`10` are documented, `1` are gaps, and
`0` are excluded. Formal coverage is `45/46`.
This fraction counts checked rows among rows marked checked or gap. It does
not count documented rows or measure how much of each mathematical claim is proved.

Span's native environment inventory reports `26` paper objects,
`21` fully formalized matches, and `80.8%` coverage.
Its `28` alignment entries include `21` coherent,
`2` paper-only, `2` Lean-only, and `3` incoherent spans.
The curated ledger also tracks supporting equations, section containers, and
unlabeled claims. Native Span diagnostics remain in `build/span/compare.txt`
and `build/span/stats.json`; the curated statuses do not erase those diagnostics.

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

The normalized honest experiment samples full randomized witnesses before verifier coins and uses the same polynomials for openings and batching. The simulator constructs surrogates from the witness-independent opening law.

:::

::::claimComparison
:::paperColumn
Paper statement

Let $`F` be an extension field of $`\mathbb F_p`, of degree $`e = [F:\mathbb F_p]`, and take $`h\leq |H|` satisfying

$$`e\cdot n_F + n_D \leq h,`

where $`n_F, n_D\geq 1` are the number of DEEP queries and FRI queries, respectively, as used below. The oracles are the values of the respective polynomials over $`D`.

* Given polynomials $`w_1(X),\ldots, w_M(X)\in \mathbb F_p[X]^{\lt |H|}`, the prover samples $`r_i(X)\leftarrow \mathbb F_p[X]^{\lt  h}`, $`i=1,\ldots, M`, and sends the oracles for

$$`\hat w_i(X) = w_i(X) + v_H(X) \cdot r_i(X),`

$`i= 1, \ldots, M`, to the verifier.

* The verifier samples $`n_F\geq 1` queries $`z_1, \ldots z_{n_F}\leftarrow F\setminus (D\cup H)` and sends them to prover, which responds with the values

$$`\vec v_{i,F} = \hat w_i(z)|_{z\in Q_F} \in F^{Q_F}`

for every $`i=1, \ldots, M`, where $`Q_F = \{z_1,\ldots, z_{n_F}\}`. Then, both prover run Protocol 2 with $`n_D` query rounds on the DEEP quotients of $`\hat w_1(X), \ldots, \hat w_M(X)` with respect to the claims $`\vec v_{i,F}`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_2_1)
#check ZkStarks.Protocol1Ideal.honestLaw
```

```leanOutput lean_output_2_1
ZkStarks.Protocol1Ideal.honestLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin n_F ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e) (coins : PMF Coins)
  (w : Fin M → Polynomial (ZMod p)) : PMF (ZkStarks.Protocol1Ideal.View queries)
```

```lean -show (name := lean_output_2_2)
#check ZkStarks.Protocol1Ideal.simulatorLaw
```

```leanOutput lean_output_2_2
ZkStarks.Protocol1Ideal.simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin n_F ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e) (coins : PMF Coins) :
  PMF (ZkStarks.Protocol1Ideal.View queries)
```

```lean -show (name := lean_output_2_3)
#check ZkStarks.Protocol1Ideal.honestLaw_eq_simulatorLaw
```

```leanOutput lean_output_2_3
ZkStarks.Protocol1Ideal.honestLaw_eq_simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin n_F ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e) (coins : PMF Coins)
  (hbudget : e * n_F + n_D ≤ h)
  (hsafe :
    ∀ (c : Coins) (x : ↥(queries c).Q_D) (j : Fin n_F), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ↑((points c) j))
  (w : Fin M → Polynomial (ZMod p)) (hw : ∀ (i : Fin M), (w i).degree < ↑H.card) :
  ZkStarks.Protocol1Ideal.honestLaw queries points lambda coins w =
    ZkStarks.Protocol1Ideal.simulatorLaw queries points lambda coins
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
  (points : (c : Coins) → Fin n_F ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e) (coins : PMF Coins)
  (hbudget : e * n_F + n_D ≤ h)
  (hsafe :
    ∀ (c : Coins) (x : ↥(queries c).Q_D) (j : Fin n_F), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ↑((points c) j))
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

Claim-specific DEEP quotients and an independent polynomial mask supply the full batch. Interpolating surrogates give the same normalized law by Lemma 2. The separate two-component split and individual FRI degree bounds are documented below.

:::

::::claimComparison
:::paperColumn
Paper statement

Given oracles $`\hat w_1(X), \ldots, \hat w_M(X) \in \mathbb F_p[X]^{\lt |H| + h}` and evaluation claims $`\vec v_{i,F} = \hat w_i(z)|_{z\in Q_F}` over a set $`Q_F = \{z_1,\ldots, z_{|Q_F|}\} \subset F\setminus (D\cup H)` of size $`|Q_F|\leq n_F`.

* The prover samples a mask polynomial $`R(X)\leftarrow F[X]^{\lt |H| + h - 1}` and sends its oracle to the verifier, which responds with a batching randomness $`\lambda \leftarrow F`.

* The prover provides $`h_0(X), h_1(X)\in F[X]^{\lt |H|}` subject to

$$`\begin{aligned} h(X) &= h_0(X) + X^{h-1}\cdot h_1(X) \\ &= R(X) + \sum_{i=1}^M \lambda^{|Q_F|\cdot (i-1)} \cdot \sum_{j = 1}^{|Q_F|} \lambda^{j} \cdot \frac{\hat w_i(X) - v_i(z_j)}{X - z_j}, \end{aligned}`

and both prover and verifier run FRI on $`h_0(X), h_1(X)` for $`\mathsf{RS}[F, D, |H|]` with $`n_D` query rounds.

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
ZkStarks.IdealOraclePMF.honestLaw_eq_simulatorLaw.{u_1, u_2, u_3, u_4, u_5} {p e : ℕ} [Fact (Nat.Prime p)]
  [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type u_1} [Fintype I] {S : Type u_2} {Early : Type u_3}
  {Coins : Type u_4} {V : Early → Coins → Type u_5} (Q : Early → Coins → Fin m → Finset (GaloisField p e))
  (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e) (family : Early → Coins → I → Fin m)
  (points : Early → Coins → I → GaloisField p e)
  (hQ : ∀ (a : Early) (c : Coins) (i : Fin m), (Q a c i).card ≤ H.card + hdeg)
  (hpoints : ∀ (a : Early) (c : Coins) (j : I), points a c j ∈ Q a c (family a c j))
  (hQD : ∀ (a : Early) (c : Coins) (i : Fin m), ∀ x ∈ QD a c, (algebraMap (ZMod p) (GaloisField p e)) x ∈ Q a c i)
  (hsafe : ∀ (a : Early) (c : Coins) (x : ↥(QD a c)) (j : I), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points a c j)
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
ZkStarks.IdealOraclePMF.honestLaw.{u_1, u_2, u_3, u_4, u_5} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type u_1} [Fintype I] {S : Type u_2} {Early : Type u_3} {Coins : Type u_4}
  {V : Early → Coins → Type u_5} (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
  (family : Early → Coins → I → Fin m) (points : Early → Coins → I → GaloisField p e) (source : PMF S)
  (early : PMF Early) (coins : Early → PMF Coins) (observe : (a : Early) → (c : Coins) → S → V a c)
  (polynomials : Early → S → Fin m → Polynomial (GaloisField p e)) : PMF (ZkStarks.IdealOraclePMF.View QD V)
```

```lean -show (name := lean_context_5_3)
#check ZkStarks.IdealOraclePMF.simulatorLaw
```

```leanOutput lean_context_5_3
ZkStarks.IdealOraclePMF.simulatorLaw.{u_1, u_3, u_4, u_5} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type u_1} [Fintype I] {Early : Type u_3} {Coins : Type u_4}
  {V : Early → Coins → Type u_5} (Q : Early → Coins → Fin m → Finset (GaloisField p e))
  (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e) (family : Early → Coins → I → Fin m)
  (points : Early → Coins → I → GaloisField p e) (early : PMF Early) (coins : Early → PMF Coins)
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

Defines the actual masked sum of DEEP quotients with ordered batching powers and proves its degree bound. The h\_0/h\_1 decomposition is outside this checked row.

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
#check ZkStarks.protocol2ClaimBatch_mem_degreeLT
```

```leanOutput lean_output_6_2
ZkStarks.protocol2ClaimBatch_mem_degreeLT.{u_1, u_2} {F : Type u_1} {I : Type u_2} [Field F] [Fintype I] {m B : ℕ}
  (lambda : F) (family : I → Fin m) (points : I → F) (polynomials : Fin m → Polynomial F)
  (hdegree : ∀ (i : Fin m), (polynomials i).degree < ↑B) :
  ZkStarks.protocol2ClaimBatch lambda family points polynomials ∈ Polynomial.degreeLT F (B - 1)
```

:::
::::

## Protocol 2 arbitrary decomposition remark

:::claimMeta
Coverage status is `documented`.

The paper location is PDF Remark 1 after Protocol 2, page 7.

Full-batch indistinguishability supports every normalized FRI continuation. The particular two-component split and its degree bounds are not separately formalized.

:::

::::claimComparison
:::paperColumn
Paper statement

The decomposition into $`h_0(X)` and $`h_1(X)` is not unique, due to the overlap of monomial powers in $`F[X]^{\lt |H|}` and $`X^{h-1}\cdot F[X]^{\lt |H|}`. In practice, the prover chooses $`h_0(X)` corresponding to $`1, X,\ldots, X^{|H|-1}` in $`h(X)`, and $`h_1(X)` corresponding to the remaining powers $`X^{|H|},\ldots, X^{|H|+h-1}`, but any other way is admissible.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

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

$$`\bar Q = \bigcup_{\phi\in\mathsf{Gal}(F/\mathbb F_p)} \phi^k (Q_F) \cup Q_D.`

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

The proof of the lemma shows that the distribution of the queried values is uniform over the range of the evaluation map $`E: \mathbb F_p[X] \longrightarrow F^{Q}` over the set $`Q= Q_F \cup Q_D`, and it can be efficiently simulated for example by sampling uniformly from $`\mathbb F_p[X]^{\lt |H| + h}` and applying $`E`. In the terminology of \[Aurora: Transparent Succinct Arguments for R1CS.\] the lemma states that Protocol 1 is perfect honest-verifier zero-knowledge against query bound $`n_D`, meaning that it is zero-knowledge even under further (at most) $`n_D` queries beyond the protocol execution.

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

Fix $`Q_F` and $`Q_D` as in Lemma 1, and fix $`\lambda\in F` in Protocol 2. Given the values $`\hat w_i(z)|_{z\in Q_F\cup Q_D}`, $`i=1,\ldots, M`, the joint distribution of $`R(z)|_{z\in Q_D}` and the batch polynomial $`h(X)` is independent of $`\hat w_1(X), \ldots, \hat w_M(X)`.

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

The full masked batch has the same PMF under the honest source and simulator. Any normalized randomized continuation acting on that batch and the permitted openings preserves this equality.

:::

::::claimComparison
:::paperColumn
Paper statement

With $`h(X)` being independent of $`\hat w_1(X), \ldots, \hat w_M(X)`, so is the distribution of the component polynomials $`h_0(X)` and $`h_1(X)`, as well as the entire further transcript of FRI is also independent.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_15_1)
#check ZkStarks.PerfectHVZKAt.bind
```

```leanOutput lean_output_15_1
ZkStarks.PerfectHVZKAt.bind.{u_1, u_2, u_3} {Witness : Type u_1} {View : Type u_2} {NextView : Type u_3}
  {honest : Witness → PMF View} {simulator : PMF View} (h : ZkStarks.PerfectHVZKAt honest simulator)
  (continuation : View → PMF NextView) :
  ZkStarks.PerfectHVZKAt (fun witness => (honest witness).bind continuation) (simulator.bind continuation)
```

```lean -show (name := lean_output_15_2)
#check ZkStarks.IdealOraclePMF.honestLaw_eq_simulatorLaw
```

```leanOutput lean_output_15_2
ZkStarks.IdealOraclePMF.honestLaw_eq_simulatorLaw.{u_1, u_2, u_3, u_4, u_5} {p e : ℕ} [Fact (Nat.Prime p)]
  [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type u_1} [Fintype I] {S : Type u_2} {Early : Type u_3}
  {Coins : Type u_4} {V : Early → Coins → Type u_5} (Q : Early → Coins → Fin m → Finset (GaloisField p e))
  (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e) (family : Early → Coins → I → Fin m)
  (points : Early → Coins → I → GaloisField p e)
  (hQ : ∀ (a : Early) (c : Coins) (i : Fin m), (Q a c i).card ≤ H.card + hdeg)
  (hpoints : ∀ (a : Early) (c : Coins) (j : I), points a c j ∈ Q a c (family a c j))
  (hQD : ∀ (a : Early) (c : Coins) (i : Fin m), ∀ x ∈ QD a c, (algebraMap (ZMod p) (GaloisField p e)) x ∈ Q a c i)
  (hsafe : ∀ (a : Early) (c : Coins) (x : ↥(QD a c)) (j : I), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points a c j)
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

```lean -show (name := lean_context_15_1)
#print ZkStarks.PerfectHVZKAt
```

```leanOutput lean_context_15_1
@[expose] def ZkStarks.PerfectHVZKAt.{u_1, u_2} : {Witness : Type u_1} →
  {View : Type u_2} → (Witness → PMF View) → PMF View → Prop :=
fun {Witness} {View} honest simulator => ∀ (witness : Witness), honest witness = simulator
```

```lean -show (name := lean_context_15_2)
#check ZkStarks.IdealOraclePMF.honestLaw
```

```leanOutput lean_context_15_2
ZkStarks.IdealOraclePMF.honestLaw.{u_1, u_2, u_3, u_4, u_5} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type u_1} [Fintype I] {S : Type u_2} {Early : Type u_3} {Coins : Type u_4}
  {V : Early → Coins → Type u_5} (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e)
  (family : Early → Coins → I → Fin m) (points : Early → Coins → I → GaloisField p e) (source : PMF S)
  (early : PMF Early) (coins : Early → PMF Coins) (observe : (a : Early) → (c : Coins) → S → V a c)
  (polynomials : Early → S → Fin m → Polynomial (GaloisField p e)) : PMF (ZkStarks.IdealOraclePMF.View QD V)
```

```lean -show (name := lean_context_15_3)
#check ZkStarks.IdealOraclePMF.simulatorLaw
```

```leanOutput lean_context_15_3
ZkStarks.IdealOraclePMF.simulatorLaw.{u_1, u_3, u_4, u_5} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m : ℕ} {I : Type u_1} [Fintype I] {Early : Type u_3} {Coins : Type u_4}
  {V : Early → Coins → Type u_5} (Q : Early → Coins → Fin m → Finset (GaloisField p e))
  (QD : Early → Coins → Finset (ZMod p)) (lambda : Early → Coins → GaloisField p e) (family : Early → Coins → I → Fin m)
  (points : Early → Coins → I → GaloisField p e) (early : PMF Early) (coins : Early → PMF Coins)
  (openings : (a : Early) → (c : Coins) → PMF (V a c))
  (values : (a : Early) → (c : Coins) → V a c → (i : Fin m) → ↥(Q a c i) → GaloisField p e) :
  PMF (ZkStarks.IdealOraclePMF.View QD V)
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
Lean declarations

```lean -show (name := lean_output_17_1)
#check ZkStarks.theorem4_protocol1_toy_iop_hvzk
```

```leanOutput lean_output_17_1
ZkStarks.theorem4_protocol1_toy_iop_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} {Next : Type u_2} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin n_F ≃ ↥(queries c).Q_F) (lambda : Coins → GaloisField p e) (coins : PMF Coins)
  (hbudget : e * n_F + n_D ≤ h)
  (hsafe :
    ∀ (c : Coins) (x : ↥(queries c).Q_D) (j : Fin n_F), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ↑((points c) j))
  (w : Fin M → Polynomial (ZMod p)) (hw : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.Protocol1Ideal.QueryView queries → PMF Next) :
  ((ZkStarks.Protocol1Ideal.honestLaw queries points lambda coins w).bind fun v =>
      continuation (ZkStarks.Protocol1Ideal.project queries v)) =
    (ZkStarks.Protocol1Ideal.simulatorLaw queries points lambda coins).bind fun v =>
      continuation (ZkStarks.Protocol1Ideal.project queries v)
```

```lean -show (name := lean_output_17_2)
#check ZkStarks.theorem4_protocol1_toy_iop_witness_hvzk
```

```leanOutput lean_output_17_2
ZkStarks.theorem4_protocol1_toy_iop_witness_hvzk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (h_bound : e * n_F + n_D ≤ hdeg) : ZkStarks.ToyFullWitnessProtocolZK H hdeg M n_F n_D qs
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

```lean -show (name := lean_context_17_4)
#print ZkStarks.ToyFullWitnessProtocolZK
```

```leanOutput lean_context_17_4
structure ZkStarks.ToyFullWitnessProtocolZK {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) : Prop
number of parameters: 10
fields:
  ZkStarks.ToyFullWitnessProtocolZK.h_degree_reduction : ZkStarks.Prob.EvaluationRangeDegreeReduction
      (ZkStarks.toyWitnessQuerySet qs) hdeg
  ZkStarks.ToyFullWitnessProtocolZK.h_disjoint : ∀ q ∈ ZkStarks.toyWitnessQuerySet qs,
      q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H
  ZkStarks.ToyFullWitnessProtocolZK.h_full_simulator_correct : ∀ (w : Fin M → Polynomial (ZMod p))
      [inst : MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
      [inst_1 : DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
      [inst_2 : MeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
      [inst_3 : DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
      [inst_4 : MeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)]
      [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)],
      ZkStarks.fullSimulatorTranscriptCountingMeasure qs = ZkStarks.fullHonestTranscriptCountingMeasure qs w
  ZkStarks.ToyFullWitnessProtocolZK.h_full_simulator_probability_correct : ∀ (w : Fin M → Polynomial (ZMod p))
      [inst : MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
      [inst_1 : DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
      [inst_2 : MeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
      [inst_3 : DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
      [inst_4 : MeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)]
      [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)],
      ZkStarks.fullSimulatorTranscriptProbabilityMeasure qs = ZkStarks.fullHonestTranscriptProbabilityMeasure qs w
constructor:
  ZkStarks.ToyFullWitnessProtocolZK.mk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)}
    {hdeg M n_F n_D : ℕ} {qs : ZkStarks.QuerySet' p e H hdeg n_F n_D}
    (h_degree_reduction : ZkStarks.Prob.EvaluationRangeDegreeReduction (ZkStarks.toyWitnessQuerySet qs) hdeg)
    (h_disjoint : ∀ q ∈ ZkStarks.toyWitnessQuerySet qs, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
    (h_full_simulator_correct :
      ∀ (w : Fin M → Polynomial (ZMod p)) [inst : MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
        [inst_1 : DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
        [inst_2 : MeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
        [inst_3 : DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
        [inst_4 : MeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)]
        [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)],
        ZkStarks.fullSimulatorTranscriptCountingMeasure qs = ZkStarks.fullHonestTranscriptCountingMeasure qs w)
    (h_full_simulator_probability_correct :
      ∀ (w : Fin M → Polynomial (ZMod p)) [inst : MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
        [inst_1 : DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
        [inst_2 : MeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
        [inst_3 : DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
        [inst_4 : MeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)]
        [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)],
        ZkStarks.fullSimulatorTranscriptProbabilityMeasure qs = ZkStarks.fullHonestTranscriptProbabilityMeasure qs w) :
    ZkStarks.ToyFullWitnessProtocolZK H hdeg M n_F n_D qs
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

The paper's lower masking bound supplies the descended-envelope correction and the honest FFT ideal-oracle theorem. The trace-size upper bound is not needed by those results.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`2\cdot d\cdot\left(e \cdot n_F + n_D\right) + n_D \leq h \leq |H|,`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_19_1)
#check ZkStarks.FFTIdeal.paperCorrection
```

```leanOutput lean_output_19_1
ZkStarks.FFTIdeal.paperCorrection.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {h M C : ℕ}
  {K : Type u_1} [Field K] [DecidableEq K] [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
  [IsScalarTower (ZMod p) (GaloisField p e) K] {D : Finset (ZMod p)} {QF : Finset (GaloisField p e)}
  {QD : Finset (ZMod p)} {n_F n_D : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (fs : ZkStarks.AIRPaperFieldSetup K (ZkStarks.mappedAIR air P) D)
  (qs : ZkStarks.AIRPaperQuerySetSetup K (ZkStarks.mappedAIR air P) H D g fs QF QD n_F n_D)
  (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h) :
  ZkStarks.QbarWitnessCorrectionInterpolable H (ZkStarks.FFTIdeal.paperData air g P fs qs).Qbar h
```

```lean -show (name := lean_output_19_2)
#check ZkStarks.theorem6_protocol3_hvzk
```

```leanOutput lean_output_19_2
ZkStarks.theorem6_protocol3_hvzk.{u_1, u_2, u_3} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)}
  {h M C n_F n_D : ℕ} {K : Type u_1} {Coins : Type u_2} {Next : Type u_3} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
  [Algebra (GaloisField p e) K] [IsScalarTower (ZMod p) (GaloisField p e) K]
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : Finset.image (fun x => g * x) H = H)
  (QF : GaloisField p e → Coins → Finset (GaloisField p e)) (QD : GaloisField p e → Coins → Finset (ZMod p))
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (hrules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (hsel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (fs : ZkStarks.AIRPaperFieldSetup K (ZkStarks.mappedAIR air P) D)
  (qs :
    ∀ (a : GaloisField p e) (c : Coins),
      ZkStarks.AIRPaperQuerySetSetup K (ZkStarks.mappedAIR air P) H D g fs (QF a c) (QD a c) n_F n_D)
  (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(QF a c))
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(QD a c)) (j : ZkStarks.AIRBatch.Claim M air.reducedDegree n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) air.reducedDegree
          (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) (continuation : ZkStarks.FFTIdeal.View air QF QD → PMF Next) :
  (ZkStarks.FFTIdeal.honestLaw air g QF QD P fs hH htied points lambda early coins w hw).bind continuation =
    (ZkStarks.FFTIdeal.simulatorLaw air g QF QD P fs qs hbudget points lambda early coins).bind continuation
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
#print ZkStarks.AIRPaperFieldSetup
```

```leanOutput lean_context_19_2
structure ZkStarks.AIRPaperFieldSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C)
  (D : Finset (ZMod p)) : Type u_1
number of parameters: 13
fields:
  ZkStarks.AIRPaperFieldSetup.h_vD_power_splits : (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
        (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits
  ZkStarks.AIRPaperFieldSetup.h_degree_pos : 0 < air.reducedDegree
  ZkStarks.AIRPaperFieldSetup.ζ : Ksplit
  ZkStarks.AIRPaperFieldSetup.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
constructor:
  ZkStarks.AIRPaperFieldSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {air : ZkStarks.AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (h_vD_power_splits :
      (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
          (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits)
    (h_degree_pos : 0 < air.reducedDegree) (ζ : Ksplit) (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) :
    ZkStarks.AIRPaperFieldSetup Ksplit air D
```

```lean -show (name := lean_context_19_3)
#print ZkStarks.AIRPaperQuerySetSetup
```

```leanOutput lean_context_19_3
structure ZkStarks.AIRPaperQuerySetSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D) (Q_F : Finset (ZkStarks.AIRProtocolField p e))
  (Q_D : Finset (ZMod p)) (n_F n_D : ℕ) : Prop
number of parameters: 21
fields:
  ZkStarks.AIRPaperQuerySetSetup.h_nF : Q_F.card ≤ n_F
  ZkStarks.AIRPaperQuerySetSetup.h_nD : Q_D.card ≤ n_D
  ZkStarks.AIRPaperQuerySetSetup.h_degree_base_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_D : Q_D ⊆ D
  ZkStarks.AIRPaperQuerySetSetup.h_QF_subset_safe : Q_F ⊆
      ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_safe : Q_D ⊆
      ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
        fieldSetup.toGlobalRootProvider.rootBase
constructor:
  ZkStarks.AIRPaperQuerySetSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
    [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
    {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
    {fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D} {Q_F : Finset (ZkStarks.AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : ↑air.reducedDegree ≠ 0) (h_QD_subset_D : Q_D ⊆ D)
    (h_QF_subset_safe : Q_F ⊆ ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ)
    (h_QD_subset_safe :
      Q_D ⊆
        ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
          fieldSetup.toGlobalRootProvider.rootBase) :
    ZkStarks.AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F Q_D n_F n_D
```

```lean -show (name := lean_context_19_4)
#check ZkStarks.mappedAIR
```

```leanOutput lean_context_19_4
ZkStarks.mappedAIR.{u_1, u_2} {p : ℕ} [Fact (Nat.Prime p)] {F : Type u_1} {K : Type u_2} [Field F] [Field K]
  [Algebra (ZMod p) F] [Algebra (ZMod p) K] [Algebra F K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p F M C)
  (P : Fin C → ZkStarks.AIRConstraintPoly F M) : ZkStarks.AIRConstraintSystem p K M C
```

:::
::::

## Protocol 3 (IOP for AIR using DEEP-ALI)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `prot:deep_ali`.

Constraint polynomials, AIR satisfaction, the paper's selector/constraint degree rules, and the derived quotient identity are formalized in ZkStarks.Lemmas.AIRSatisfaction.

:::

::::claimComparison
:::paperColumn
Paper statement

Let $`\mathbb F_p`, $`H`, $`D`, and $`F` as above and let $`\hat w_1(X), \cdots \hat w_M(X) \in \mathbb F_p[X]^{\lt |H| + h}` be the randomized witness polynomials, satisfying the AIR constraints specified by $`s_i` and $`P_i`, $`i=1,\ldots, C` over $`H`. The verifier is given oracle access to $`[\hat w_i]`, i.e. the values $`\hat w_i(X)` over $`D`, for each $`i=1, \ldots, M`.

* The verifier challenges the prover with a random value $`\lambda\leftarrow F`, for which the prover computes $`q(X)\in F[X]^{\lt  d\cdot |H| + \mathsf (d+1)\cdot h}` such that

$$`\begin{aligned} \sum_{i=1}^{C} \lambda^{i-1}\cdot P_i\left({s_i}(X), {\hat w_1}(X), \cdots , {\hat w_M}(X) , {\hat w_1}(g \cdot X), \cdots , {\hat w_M}(g \cdot X)\right) \\ = Z_H(X)\cdot q(X). \end{aligned}`

It splits it into the unique polynomials $`q_j(X)\in F[X]^{\lt  \hat k}`, $`j=1,\ldots, d`, with $`\hat k = |H| + \lceil \frac{d+1}{d}\cdot h \rceil`, subject to

$$`q(X) = \sum_{j=1}^{d} X^{(j-1)} \cdot q_{j}(X^d),`

and provides the verifier oracle access to their values over $`D`.

* The verifier sends the prover random DEEP queries $`z_\text{j} \leftarrow F \setminus \left( \bar D \cup H \right)`, $`j=1,\ldots, n_F`, where $`\bar D := \{y\in F : y^d \in D \}`, on which the prover responds with evaluation claims

$$`(v_{i,j,1}, v_{i,j,2}) = \left(\hat w_i(z_j), \hat w_i(g \cdot z_j) \right),`

$`i=1,\ldots, M` and $`v_i = q_i(z_j^d)`, $`i =1,\ldots, d`, for each $`j`. Both prover and verifier then run batch FRI on the DEEP quotients corresponding to the evaluation claims, i.e. Protocol 2, with $`h` replaced by $`\lceil (d+1)/d\cdot h \rceil`, and using $`n_D` query rounds. The verifier accepts if Protocol 2 passes and if the evaluation claims satisfy the overall identity (4) at each $`X= z_j`, $`j=1,\ldots, n_F`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_20_1)
#print ZkStarks.AIRQuotientWitness
```

```leanOutput lean_output_20_1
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

```lean -show (name := lean_output_20_2)
#check ZkStarks.FFTIdeal.paperEnvironment
```

```leanOutput lean_output_20_2
ZkStarks.FFTIdeal.paperEnvironment.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {M C : ℕ}
  {K : Type u_1} [Field K] [DecidableEq K] [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
  [IsScalarTower (ZMod p) (GaloisField p e) K] {D : Finset (ZMod p)} {QF : Finset (GaloisField p e)}
  {QD : Finset (ZMod p)} {n_F n_D : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (fs : ZkStarks.AIRPaperFieldSetup K (ZkStarks.mappedAIR air P) D)
  (qs : ZkStarks.AIRPaperQuerySetSetup K (ZkStarks.mappedAIR air P) H D g fs QF QD n_F n_D) :
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment M C K (ZkStarks.mappedAIR air P) H g QF QD n_F n_D ⋯
```

```lean -show (name := lean_output_20_3)
#check ZkStarks.FFTIdeal.quotientWitness
```

```leanOutput lean_output_20_3
ZkStarks.FFTIdeal.quotientWitness {p e : ℕ} [Fact (Nat.Prime p)] {H : Finset (ZMod p)} {h M C : ℕ}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : Finset.image (fun x => g * x) H = H)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e)) (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (hd : 0 < air.reducedDegree)
  (s : ZkStarks.FFTIdeal.Source p h M) :
  ZkStarks.AIRQuotientWitness air H g (ZkStarks.canonicalAIRRandomizedWitness H w s) challenges
```

```lean -show (name := lean_output_20_4)
#print ZkStarks.AIRConstraintVar
```

```leanOutput lean_output_20_4
inductive ZkStarks.AIRConstraintVar : ℕ → Type
number of parameters: 1
constructors:
ZkStarks.AIRConstraintVar.selector : {M : ℕ} → ZkStarks.AIRConstraintVar M
ZkStarks.AIRConstraintVar.currentWitness : {M : ℕ} → Fin M → ZkStarks.AIRConstraintVar M
ZkStarks.AIRConstraintVar.nextWitness : {M : ℕ} → Fin M → ZkStarks.AIRConstraintVar M
```

```lean -show (name := lean_output_20_5)
#print ZkStarks.AIRConstraintPoly
```

```leanOutput lean_output_20_5
@[reducible, expose] def ZkStarks.AIRConstraintPoly.{u_2} : (K : Type u_2) → [Field K] → ℕ → Type u_2 :=
fun K [Field K] M => MvPolynomial (ZkStarks.AIRConstraintVar M) K
```

```lean -show (name := lean_output_20_6)
#print ZkStarks.AIRDerivedQuotient
```

```leanOutput lean_output_20_6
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

```lean -show (name := lean_output_20_7)
#check ZkStarks.AIRDerivedQuotient.quotient_degree_lt_paper_budget
```

```leanOutput lean_output_20_7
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
#print ZkStarks.AIRPaperFieldSetup
```

```leanOutput lean_context_20_3
structure ZkStarks.AIRPaperFieldSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C)
  (D : Finset (ZMod p)) : Type u_1
number of parameters: 13
fields:
  ZkStarks.AIRPaperFieldSetup.h_vD_power_splits : (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
        (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits
  ZkStarks.AIRPaperFieldSetup.h_degree_pos : 0 < air.reducedDegree
  ZkStarks.AIRPaperFieldSetup.ζ : Ksplit
  ZkStarks.AIRPaperFieldSetup.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
constructor:
  ZkStarks.AIRPaperFieldSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {air : ZkStarks.AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (h_vD_power_splits :
      (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
          (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits)
    (h_degree_pos : 0 < air.reducedDegree) (ζ : Ksplit) (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) :
    ZkStarks.AIRPaperFieldSetup Ksplit air D
```

```lean -show (name := lean_context_20_4)
#print ZkStarks.AIRPaperQuerySetSetup
```

```leanOutput lean_context_20_4
structure ZkStarks.AIRPaperQuerySetSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D) (Q_F : Finset (ZkStarks.AIRProtocolField p e))
  (Q_D : Finset (ZMod p)) (n_F n_D : ℕ) : Prop
number of parameters: 21
fields:
  ZkStarks.AIRPaperQuerySetSetup.h_nF : Q_F.card ≤ n_F
  ZkStarks.AIRPaperQuerySetSetup.h_nD : Q_D.card ≤ n_D
  ZkStarks.AIRPaperQuerySetSetup.h_degree_base_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_D : Q_D ⊆ D
  ZkStarks.AIRPaperQuerySetSetup.h_QF_subset_safe : Q_F ⊆
      ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_safe : Q_D ⊆
      ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
        fieldSetup.toGlobalRootProvider.rootBase
constructor:
  ZkStarks.AIRPaperQuerySetSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
    [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
    {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
    {fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D} {Q_F : Finset (ZkStarks.AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : ↑air.reducedDegree ≠ 0) (h_QD_subset_D : Q_D ⊆ D)
    (h_QF_subset_safe : Q_F ⊆ ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ)
    (h_QD_subset_safe :
      Q_D ⊆
        ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
          fieldSetup.toGlobalRootProvider.rootBase) :
    ZkStarks.AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F Q_D n_F n_D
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

## AIR quotient-component FFT recovery

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:air:quotientfftdecomposition`, PDF Equation (6).

Primitive-root Fourier orthogonality proves that inverse-DFT recovery on a nonzero multiplicative coset returns the quotient components at the powered base point.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`(q_1(z^d), \ldots, q_d(z^d)) = \textsf{FFT}(q(X)|_{z\cdot U}),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_23_1)
#print ZkStarks.PrimitiveRootFFTCosetRecoveryInterface
```

```leanOutput lean_output_23_1
structure ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_F : Finset K) : Type u_1
number of parameters: 9
fields:
  ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.ζ : K
  ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
  ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.h_degree_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.h_query_nonzero : ∀ z ∈ Q_F, z ≠ 0
constructor:
  ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
    [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {Q_F : Finset K} (ζ : K)
    (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) (h_degree_nonzero : ↑air.reducedDegree ≠ 0)
    (h_query_nonzero : ∀ z ∈ Q_F, z ≠ 0) : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F
```

```lean -show (name := lean_output_23_2)
#check ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.recovers_components
```

```leanOutput lean_output_23_2
ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.recovers_components.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1}
  [Field K] [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C)
  (H : Finset (ZMod p)) (g : ZMod p) (w : Fin M → Polynomial (ZMod p)) (challenges : ZkStarks.AIRChallenges K)
  (qw : ZkStarks.AIRQuotientWitness air H g w challenges) (Q_F : Finset K)
  (fft : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F) {z : K} (hzQ : z ∈ Q_F) :
  (fft.recoverComponents z fun u => Polynomial.eval (z * ↑u) qw.quotient) = fun j =>
    Polynomial.eval (z ^ air.reducedDegree) (qw.components j)
```

Lean context

```lean -show (name := lean_context_23_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_23_1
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

```lean -show (name := lean_context_23_2)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_23_2
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

:::
::::

## Lemma 3 (Quotient components)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:air:evaluation`.

The descended base-field envelope and the paper budget give witness-independent Qbar observations. The honest-prover pushforward theorem connects reconstruction to the quotient and residue components computed from the randomized valid witness.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that inequality (3) holds. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), q_1(z^d), \ldots, q_d(z^d))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), q_1(z), \ldots, q_d(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the (non-randomized) witness polynomials $`(w_1(X), \ldots, w_M(X))`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_24_1)
#check ZkStarks.airPaperLayerTwoJointMeasure_witness_independent
```

```leanOutput lean_output_24_1
ZkStarks.airPaperLayerTwoJointMeasure_witness_independent.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)}
  {g : ZMod p} {Q_F : Finset K} {Q_D : Finset (ZMod p)} (challenges : ZkStarks.AIRChallenges K)
  (data : ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D)
  [MeasurableSpace (↥data.Qbar → ZkStarks.WitnessValueVector K M)]
  (bar_interface : ZkStarks.AIRQbarWitnessMeasureInterface data) (w w' : Fin M → Polynomial (ZMod p)) :
  ZkStarks.airPaperLayerTwoJointMeasure challenges data bar_interface w =
    ZkStarks.airPaperLayerTwoJointMeasure challenges data bar_interface w'
```

```lean -show (name := lean_output_24_2)
#check ZkStarks.FFTIdeal.observe_law
```

```leanOutput lean_output_24_2
ZkStarks.FFTIdeal.observe_law.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {h M C : ℕ}
  {K : Type u_1} [Field K] [DecidableEq K] [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
  [IsScalarTower (ZMod p) (GaloisField p e) K] {QF : Finset (GaloisField p e)} {QD : Finset (ZMod p)}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (data :
    ZkStarks.AIRLayerTwoCosetReconstructionData (ZkStarks.mappedAIR air P) H g (ZkStarks.liftedProtocolQueries K QF) QD)
  (hH : Finset.image (fun x => g * x) H = H) (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (hd : 0 < air.reducedDegree)
  (hcorr : ZkStarks.QbarWitnessCorrectionInterpolable H data.Qbar h) :
  MeasureTheory.Measure.map (ZkStarks.FFTIdeal.observe air g hH challenges P htied w hw hd QF QD)
      (ZkStarks.canonicalAIRWitnessMaskMeasure p h M) =
    ZkStarks.FFTIdeal.simulatorOpenings air g P data challenges hcorr
```

```lean -show (name := lean_output_24_3)
#check ZkStarks.FFTIdeal.paperCorrection
```

```leanOutput lean_output_24_3
ZkStarks.FFTIdeal.paperCorrection.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {h M C : ℕ}
  {K : Type u_1} [Field K] [DecidableEq K] [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
  [IsScalarTower (ZMod p) (GaloisField p e) K] {D : Finset (ZMod p)} {QF : Finset (GaloisField p e)}
  {QD : Finset (ZMod p)} {n_F n_D : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (fs : ZkStarks.AIRPaperFieldSetup K (ZkStarks.mappedAIR air P) D)
  (qs : ZkStarks.AIRPaperQuerySetSetup K (ZkStarks.mappedAIR air P) H D g fs QF QD n_F n_D)
  (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h) :
  ZkStarks.QbarWitnessCorrectionInterpolable H (ZkStarks.FFTIdeal.paperData air g P fs qs).Qbar h
```

```lean -show (name := lean_output_24_4)
#check ZkStarks.airPaperLayerTwoReconstruction_recovers_honest_transcript
```

```leanOutput lean_output_24_4
ZkStarks.airPaperLayerTwoReconstruction_recovers_honest_transcript.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1}
  [Field K] [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C}
  {H : Finset (ZMod p)} {g : ZMod p} {Q_F : Finset K} {Q_D : Finset (ZMod p)} (challenges : ZkStarks.AIRChallenges K)
  (data : ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D) (w : Fin M → Polynomial (ZMod p))
  (qw : ZkStarks.AIRQuotientWitness air H g w challenges) :
  (ZkStarks.reconstructLayerTwoTranscriptFromQbar air H g challenges Q_F Q_D data fun y =>
      ZkStarks.witnessEvalAt w ↑y) =
    ZkStarks.layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D
```

```lean -show (name := lean_output_24_5)
#check ZkStarks.AIRQuotientWitness.ofSatisfaction
```

```leanOutput lean_output_24_5
ZkStarks.AIRQuotientWitness.ofSatisfaction.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (h_d_pos : 0 < air.reducedDegree) :
  ZkStarks.AIRQuotientWitness air H g w challenges
```

Lean context

```lean -show (name := lean_context_24_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_24_1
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

```lean -show (name := lean_context_24_2)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_24_2
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_24_3)
#print ZkStarks.AIRPaperFieldSetup
```

```leanOutput lean_context_24_3
structure ZkStarks.AIRPaperFieldSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C)
  (D : Finset (ZMod p)) : Type u_1
number of parameters: 13
fields:
  ZkStarks.AIRPaperFieldSetup.h_vD_power_splits : (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
        (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits
  ZkStarks.AIRPaperFieldSetup.h_degree_pos : 0 < air.reducedDegree
  ZkStarks.AIRPaperFieldSetup.ζ : Ksplit
  ZkStarks.AIRPaperFieldSetup.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
constructor:
  ZkStarks.AIRPaperFieldSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {air : ZkStarks.AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (h_vD_power_splits :
      (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
          (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits)
    (h_degree_pos : 0 < air.reducedDegree) (ζ : Ksplit) (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) :
    ZkStarks.AIRPaperFieldSetup Ksplit air D
```

```lean -show (name := lean_context_24_4)
#print ZkStarks.AIRPaperQuerySetSetup
```

```leanOutput lean_context_24_4
structure ZkStarks.AIRPaperQuerySetSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D) (Q_F : Finset (ZkStarks.AIRProtocolField p e))
  (Q_D : Finset (ZMod p)) (n_F n_D : ℕ) : Prop
number of parameters: 21
fields:
  ZkStarks.AIRPaperQuerySetSetup.h_nF : Q_F.card ≤ n_F
  ZkStarks.AIRPaperQuerySetSetup.h_nD : Q_D.card ≤ n_D
  ZkStarks.AIRPaperQuerySetSetup.h_degree_base_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_D : Q_D ⊆ D
  ZkStarks.AIRPaperQuerySetSetup.h_QF_subset_safe : Q_F ⊆
      ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_safe : Q_D ⊆
      ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
        fieldSetup.toGlobalRootProvider.rootBase
constructor:
  ZkStarks.AIRPaperQuerySetSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
    [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
    {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
    {fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D} {Q_F : Finset (ZkStarks.AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : ↑air.reducedDegree ≠ 0) (h_QD_subset_D : Q_D ⊆ D)
    (h_QF_subset_safe : Q_F ⊆ ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ)
    (h_QD_subset_safe :
      Q_D ⊆
        ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
          fieldSetup.toGlobalRootProvider.rootBase) :
    ZkStarks.AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F Q_D n_F n_D
```

:::
::::

## AIR query-root polynomial

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:air:query-root-polynomial`.

The reconstruction data constructs Qbar from the Galois, shifted, and root-expanded query sets and records the vanishing and avoidance facts needed for reconstruction.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} p(X) &= \prod_{w\in Q_1} (X^d - w^d) \cdot \prod_{x\in Q_2} (X^d - x) \cdot \prod_{x\in Q_3} (X - x), \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_25_1)
#print ZkStarks.AIRLayerTwoCosetReconstructionData
```

```leanOutput lean_output_25_1
structure ZkStarks.AIRLayerTwoCosetReconstructionData.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (Q_F : Finset K) (Q_D : Finset (ZMod p)) : Type u_1
number of parameters: 13
fields:
  ZkStarks.AIRLayerTwoCosetReconstructionData.Qbar : Finset K
  ZkStarks.AIRLayerTwoCosetReconstructionData.fft : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_deep_query_mem : ∀ z ∈ Q_F, z ∈ self.Qbar
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_deep_shifted_query_mem : ∀ z ∈ Q_F,
      ZkStarks.embedBasePoint g * z ∈ self.Qbar
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_deep_coset_mem : ∀ z ∈ Q_F,
      ∀ (u : ↥self.fft.support), z * ↑u ∈ self.Qbar
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_deep_shifted_coset_mem : ∀ z ∈ Q_F,
      ∀ (u : ↥self.fft.support), ZkStarks.embedBasePoint g * (z * ↑u) ∈ self.Qbar
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_deep_vanishing_ne_zero : ∀ z ∈ Q_F,
      ∀ (u : ↥self.fft.support), Polynomial.eval (z * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0
  ZkStarks.AIRLayerTwoCosetReconstructionData.friRootBase : ↥Q_D → K
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_fri_root_pow : ∀ (x : ↥Q_D),
      self.friRootBase x ^ air.reducedDegree = ZkStarks.embedBasePoint ↑x
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_fri_root_nonzero : ∀ (x : ↥Q_D), self.friRootBase x ≠ 0
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_fri_query_mem : ∀ (x : ↥Q_D), ZkStarks.embedBasePoint ↑x ∈ self.Qbar
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_fri_coset_mem : ∀ (x : ↥Q_D) (u : ↥self.fft.support),
      self.friRootBase x * ↑u ∈ self.Qbar
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_fri_shifted_coset_mem : ∀ (x : ↥Q_D) (u : ↥self.fft.support),
      ZkStarks.embedBasePoint g * (self.friRootBase x * ↑u) ∈ self.Qbar
  ZkStarks.AIRLayerTwoCosetReconstructionData.h_fri_vanishing_ne_zero : ∀ (x : ↥Q_D) (u : ↥self.fft.support),
      Polynomial.eval (self.friRootBase x * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0
constructor:
  ZkStarks.AIRLayerTwoCosetReconstructionData.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
    [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)}
    {g : ZMod p} {Q_F : Finset K} {Q_D : Finset (ZMod p)} (Qbar : Finset K)
    (fft : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F) (h_deep_query_mem : ∀ z ∈ Q_F, z ∈ Qbar)
    (h_deep_shifted_query_mem : ∀ z ∈ Q_F, ZkStarks.embedBasePoint g * z ∈ Qbar)
    (h_deep_coset_mem : ∀ z ∈ Q_F, ∀ (u : ↥fft.support), z * ↑u ∈ Qbar)
    (h_deep_shifted_coset_mem : ∀ z ∈ Q_F, ∀ (u : ↥fft.support), ZkStarks.embedBasePoint g * (z * ↑u) ∈ Qbar)
    (h_deep_vanishing_ne_zero :
      ∀ z ∈ Q_F,
        ∀ (u : ↥fft.support), Polynomial.eval (z * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0)
    (friRootBase : ↥Q_D → K)
    (h_fri_root_pow : ∀ (x : ↥Q_D), friRootBase x ^ air.reducedDegree = ZkStarks.embedBasePoint ↑x)
    (h_fri_root_nonzero : ∀ (x : ↥Q_D), friRootBase x ≠ 0)
    (h_fri_query_mem : ∀ (x : ↥Q_D), ZkStarks.embedBasePoint ↑x ∈ Qbar)
    (h_fri_coset_mem : ∀ (x : ↥Q_D) (u : ↥fft.support), friRootBase x * ↑u ∈ Qbar)
    (h_fri_shifted_coset_mem : ∀ (x : ↥Q_D) (u : ↥fft.support), ZkStarks.embedBasePoint g * (friRootBase x * ↑u) ∈ Qbar)
    (h_fri_vanishing_ne_zero :
      ∀ (x : ↥Q_D) (u : ↥fft.support),
        Polynomial.eval (friRootBase x * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0) :
    ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D
```

```lean -show (name := lean_output_25_2)
#check ZkStarks.AIRLayerTwoCosetReconstructionData.ofEnvironments
```

```leanOutput lean_output_25_2
ZkStarks.AIRLayerTwoCosetReconstructionData.ofEnvironments.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (Q_F : Finset K) (Q_D : Finset (ZMod p)) (fftEnv : ZkStarks.AIRPrimitiveRootFFTEnvironment air Q_F)
  (friRoots : ZkStarks.AIRFRIRootBaseEnvironment air Q_D)
  (qbarCompat : ZkStarks.AIRLayerTwoQbarCompatibility air H g Q_F Q_D fftEnv.toFFTInterface friRoots) :
  ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D
```

Lean context

```lean -show (name := lean_context_25_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_25_1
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

```lean -show (name := lean_context_25_2)
#print ZkStarks.AIRPrimitiveRootFFTEnvironment
```

```leanOutput lean_context_25_2
structure ZkStarks.AIRPrimitiveRootFFTEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_F : Finset K) : Type u_1
number of parameters: 9
fields:
  ZkStarks.AIRPrimitiveRootFFTEnvironment.ζ : K
  ZkStarks.AIRPrimitiveRootFFTEnvironment.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
  ZkStarks.AIRPrimitiveRootFFTEnvironment.h_degree_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.AIRPrimitiveRootFFTEnvironment.h_query_nonzero : ∀ z ∈ Q_F, z ≠ 0
constructor:
  ZkStarks.AIRPrimitiveRootFFTEnvironment.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
    [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {Q_F : Finset K} (ζ : K)
    (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) (h_degree_nonzero : ↑air.reducedDegree ≠ 0)
    (h_query_nonzero : ∀ z ∈ Q_F, z ≠ 0) : ZkStarks.AIRPrimitiveRootFFTEnvironment air Q_F
```

```lean -show (name := lean_context_25_3)
#print ZkStarks.AIRFRIRootBaseEnvironment
```

```leanOutput lean_context_25_3
structure ZkStarks.AIRFRIRootBaseEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_D : Finset (ZMod p)) : Type u_1
number of parameters: 9
fields:
  ZkStarks.AIRFRIRootBaseEnvironment.rootBase : ↥Q_D → K
  ZkStarks.AIRFRIRootBaseEnvironment.h_root_pow : ∀ (x : ↥Q_D),
      self.rootBase x ^ air.reducedDegree = ZkStarks.embedBasePoint ↑x
  ZkStarks.AIRFRIRootBaseEnvironment.h_root_nonzero : ∀ (x : ↥Q_D), self.rootBase x ≠ 0
constructor:
  ZkStarks.AIRFRIRootBaseEnvironment.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
    {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {Q_D : Finset (ZMod p)} (rootBase : ↥Q_D → K)
    (h_root_pow : ∀ (x : ↥Q_D), rootBase x ^ air.reducedDegree = ZkStarks.embedBasePoint ↑x)
    (h_root_nonzero : ∀ (x : ↥Q_D), rootBase x ≠ 0) : ZkStarks.AIRFRIRootBaseEnvironment air Q_D
```

```lean -show (name := lean_context_25_4)
#print ZkStarks.AIRLayerTwoQbarCompatibility
```

```leanOutput lean_context_25_4
structure ZkStarks.AIRLayerTwoQbarCompatibility.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (Q_F : Finset K) (Q_D : Finset (ZMod p)) (fft : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F)
  (friRoots : ZkStarks.AIRFRIRootBaseEnvironment air Q_D) : Type u_1
number of parameters: 15
fields:
  ZkStarks.AIRLayerTwoQbarCompatibility.Qbar : Finset K
  ZkStarks.AIRLayerTwoQbarCompatibility.h_deep_query_mem : ∀ z ∈ Q_F, z ∈ self.Qbar
  ZkStarks.AIRLayerTwoQbarCompatibility.h_deep_shifted_query_mem : ∀ z ∈ Q_F, ZkStarks.embedBasePoint g * z ∈ self.Qbar
  ZkStarks.AIRLayerTwoQbarCompatibility.h_deep_coset_mem : ∀ z ∈ Q_F, ∀ (u : ↥fft.support), z * ↑u ∈ self.Qbar
  ZkStarks.AIRLayerTwoQbarCompatibility.h_deep_shifted_coset_mem : ∀ z ∈ Q_F,
      ∀ (u : ↥fft.support), ZkStarks.embedBasePoint g * (z * ↑u) ∈ self.Qbar
  ZkStarks.AIRLayerTwoQbarCompatibility.h_deep_vanishing_ne_zero : ∀ z ∈ Q_F,
      ∀ (u : ↥fft.support), Polynomial.eval (z * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0
  ZkStarks.AIRLayerTwoQbarCompatibility.h_fri_query_mem : ∀ (x : ↥Q_D), ZkStarks.embedBasePoint ↑x ∈ self.Qbar
  ZkStarks.AIRLayerTwoQbarCompatibility.h_fri_coset_mem : ∀ (x : ↥Q_D) (u : ↥fft.support),
      friRoots.rootBase x * ↑u ∈ self.Qbar
  ZkStarks.AIRLayerTwoQbarCompatibility.h_fri_shifted_coset_mem : ∀ (x : ↥Q_D) (u : ↥fft.support),
      ZkStarks.embedBasePoint g * (friRoots.rootBase x * ↑u) ∈ self.Qbar
  ZkStarks.AIRLayerTwoQbarCompatibility.h_fri_vanishing_ne_zero : ∀ (x : ↥Q_D) (u : ↥fft.support),
      Polynomial.eval (friRoots.rootBase x * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0
constructor:
  ZkStarks.AIRLayerTwoQbarCompatibility.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
    [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)} {g : ZMod p}
    {Q_F : Finset K} {Q_D : Finset (ZMod p)} {fft : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F}
    {friRoots : ZkStarks.AIRFRIRootBaseEnvironment air Q_D} (Qbar : Finset K) (h_deep_query_mem : ∀ z ∈ Q_F, z ∈ Qbar)
    (h_deep_shifted_query_mem : ∀ z ∈ Q_F, ZkStarks.embedBasePoint g * z ∈ Qbar)
    (h_deep_coset_mem : ∀ z ∈ Q_F, ∀ (u : ↥fft.support), z * ↑u ∈ Qbar)
    (h_deep_shifted_coset_mem : ∀ z ∈ Q_F, ∀ (u : ↥fft.support), ZkStarks.embedBasePoint g * (z * ↑u) ∈ Qbar)
    (h_deep_vanishing_ne_zero :
      ∀ z ∈ Q_F,
        ∀ (u : ↥fft.support), Polynomial.eval (z * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0)
    (h_fri_query_mem : ∀ (x : ↥Q_D), ZkStarks.embedBasePoint ↑x ∈ Qbar)
    (h_fri_coset_mem : ∀ (x : ↥Q_D) (u : ↥fft.support), friRoots.rootBase x * ↑u ∈ Qbar)
    (h_fri_shifted_coset_mem :
      ∀ (x : ↥Q_D) (u : ↥fft.support), ZkStarks.embedBasePoint g * (friRoots.rootBase x * ↑u) ∈ Qbar)
    (h_fri_vanishing_ne_zero :
      ∀ (x : ↥Q_D) (u : ↥fft.support),
        Polynomial.eval (friRoots.rootBase x * ↑u) (ZkStarks.vanishingPoly (ZkStarks.embeddedTraceDomain H)) ≠ 0) :
    ZkStarks.AIRLayerTwoQbarCompatibility air H g Q_F Q_D fft friRoots
```

:::
::::

## AIR Qbar degree bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:air:qbar-degree-bound`.

Bounds the degree of a descended base-field envelope that vanishes on Qbar by the paper's mixed-query expression. The envelope may contain repeated roots; equality with the squarefree polynomial is not asserted.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\deg v(X) = |\bar Q| \leq 2\cdot d\cdot (e\cdot n_F + n_D) + n_D \leq h.`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_26_1)
#check ZkStarks.splittingFieldEnvironment_baseFieldEnvelope_natDegree_le
```

```leanOutput lean_output_26_1
ZkStarks.splittingFieldEnvironment_baseFieldEnvelope_natDegree_le.{u_2} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ}
  [Fact (e > 0)] {Ksplit : Type u_2} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H : Finset (ZMod p)} {g : ZMod p}
  {Q_F_base : Finset (ZkStarks.AIRProtocolField p e)} {Q_D : Finset (ZMod p)} {n_F n_D h : ℕ}
  {h_d_pos : 0 < air.reducedDegree}
  (_env : ZkStarks.AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D n_F n_D h_d_pos)
  (h_nF : Q_F_base.card ≤ n_F) (h_nD : Q_D.card ≤ n_D) (h_budget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h) :
  (ZkStarks.baseFieldEnvelopePolynomial g air.reducedDegree h_d_pos Q_F_base Q_D).degree ≤ ↑h
```

```lean -show (name := lean_output_26_2)
#check ZkStarks.baseFieldEnvelopePolynomial_natDegree_le
```

```leanOutput lean_output_26_2
ZkStarks.baseFieldEnvelopePolynomial_natDegree_le {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p)
  {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) {n_F n_D : ℕ}
  (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D) :
  (ZkStarks.baseFieldEnvelopePolynomial g d_air h_d_pos Q_F Q_D).natDegree ≤ 2 * d_air * (e * n_F + n_D) + n_D
```

Lean context

```lean -show (name := lean_context_26_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_26_1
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

```lean -show (name := lean_context_26_2)
#print ZkStarks.AIRProtocolField
```

```leanOutput lean_context_26_2
@[reducible, expose] def ZkStarks.AIRProtocolField : (p : ℕ) → [Fact (Nat.Prime p)] → (e : ℕ) → [Fact (e > 0)] → Type :=
fun p [Fact (Nat.Prime p)] e [Fact (e > 0)] => GaloisField p e
```

```lean -show (name := lean_context_26_3)
#print ZkStarks.AIRLayerTwoSplittingFieldEnvironment
```

```leanOutput lean_context_26_3
structure ZkStarks.AIRLayerTwoSplittingFieldEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  (M C : ℕ) (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H : Finset (ZMod p)) (g : ZMod p)
  (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) (n_F n_D : ℕ)
  (h_d_pos : 0 < air.reducedDegree) : Type u_1
number of parameters: 20
fields:
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.splitting : ZkStarks.AIRSplittingFieldSetup Ksplit g air.reducedDegree
      Q_F Q_D n_F n_D
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.ζ : Ksplit
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.h_degree_base_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.h_QF_zero_not_mem : 0 ∉ Q_F
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.friRootBase : ↥Q_D → Ksplit
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.h_friRootBase_pow : ∀ (x : ↥Q_D),
      self.friRootBase x ^ air.reducedDegree = (algebraMap (ZMod p) Ksplit) ↑x
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.h_QD_zero_not_mem : 0 ∉ Q_D
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.h_deep_coset_not_mem_trace : ∀
      z ∈ ZkStarks.liftedProtocolQueries Ksplit Q_F,
      ∀ (i : Fin air.reducedDegree), z * self.ζ ^ ↑i ∉ ZkStarks.embeddedTraceDomain H
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.h_fri_coset_not_mem_trace : ∀ (x : ↥Q_D) (i : Fin air.reducedDegree),
      self.friRootBase x * self.ζ ^ ↑i ∉ ZkStarks.embeddedTraceDomain H
constructor:
  ZkStarks.AIRLayerTwoSplittingFieldEnvironment.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
    {M C : ℕ} {Ksplit : Type u_1} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
    [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
    {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H : Finset (ZMod p)} {g : ZMod p}
    {Q_F : Finset (ZkStarks.AIRProtocolField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ}
    {h_d_pos : 0 < air.reducedDegree}
    (splitting : ZkStarks.AIRSplittingFieldSetup Ksplit g air.reducedDegree Q_F Q_D n_F n_D) (ζ : Ksplit)
    (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) (h_degree_base_nonzero : ↑air.reducedDegree ≠ 0)
    (h_QF_zero_not_mem : 0 ∉ Q_F) (friRootBase : ↥Q_D → Ksplit)
    (h_friRootBase_pow : ∀ (x : ↥Q_D), friRootBase x ^ air.reducedDegree = (algebraMap (ZMod p) Ksplit) ↑x)
    (h_QD_zero_not_mem : 0 ∉ Q_D)
    (h_deep_coset_not_mem_trace :
      ∀ z ∈ ZkStarks.liftedProtocolQueries Ksplit Q_F,
        ∀ (i : Fin air.reducedDegree), z * ζ ^ ↑i ∉ ZkStarks.embeddedTraceDomain H)
    (h_fri_coset_not_mem_trace :
      ∀ (x : ↥Q_D) (i : Fin air.reducedDegree), friRootBase x * ζ ^ ↑i ∉ ZkStarks.embeddedTraceDomain H) :
    ZkStarks.AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F Q_D n_F n_D h_d_pos
```

```lean -show (name := lean_context_26_4)
#check ZkStarks.baseFieldEnvelopePolynomial
```

```leanOutput lean_context_26_4
ZkStarks.baseFieldEnvelopePolynomial {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p) (d_air : ℕ)
  (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Polynomial (ZMod p)
```

:::
::::

## AIR Qbar randomizer kernel

:::claimMeta
Coverage status is `gap`.

The paper location is LaTeX label `eq:air:qbar-randomizer-kernel`.

The protocol proof uses a descended envelope and its inverse certificate. The exact bounded-kernel identity for the squarefree Qbar vanishing polynomial is not proved.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`v_H(X) \cdot \mathbb F_p[X]^{\lt  h} \:\cap\: \ker E = v_H(X)\cdot v(X) \cdot \mathbb F_p[X]^{\lt  h - |\bar Q|},`

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

The tracking reference is docs/protocol-model.md#supporting-identities.

:::
::::

## AIR Qbar evaluation image

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:air:qbar-evaluation-image`.

The masked, bounded-polynomial, and full-polynomial evaluation images are equal under the correction property derived from the paper's field, query, and masking assumptions.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`E\left(v_H(X) \cdot \mathbb F_p[X]^{\lt  h}\right) = E\left(\mathbb F_p[X]^{\lt  |H| + h}\right) = E\left(\mathbb F_p[X]\right).`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_28_1)
#check ZkStarks.qbar_evaluation_images
```

```leanOutput lean_output_28_1
ZkStarks.qbar_evaluation_images.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {H : Finset (ZMod p)} {Qbar : Finset K} {h : ℕ} (hcorr : ZkStarks.QbarWitnessCorrectionInterpolable H Qbar h) :
  ((Set.range fun r => ZkStarks.qbarEvaluation Qbar (ZkStarks.vanishingPoly H * ↑r)) =
      Set.range fun f => ZkStarks.qbarEvaluation Qbar ↑f) ∧
    (Set.range fun f => ZkStarks.qbarEvaluation Qbar ↑f) = Set.range (ZkStarks.qbarEvaluation Qbar)
```

```lean -show (name := lean_output_28_2)
#check ZkStarks.FFTIdeal.paperCorrection
```

```leanOutput lean_output_28_2
ZkStarks.FFTIdeal.paperCorrection.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)} {h M C : ℕ}
  {K : Type u_1} [Field K] [DecidableEq K] [Algebra (ZMod p) K] [Algebra (GaloisField p e) K]
  [IsScalarTower (ZMod p) (GaloisField p e) K] {D : Finset (ZMod p)} {QF : Finset (GaloisField p e)}
  {QD : Finset (ZMod p)} {n_F n_D : ℕ} (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (fs : ZkStarks.AIRPaperFieldSetup K (ZkStarks.mappedAIR air P) D)
  (qs : ZkStarks.AIRPaperQuerySetSetup K (ZkStarks.mappedAIR air P) H D g fs QF QD n_F n_D)
  (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h) :
  ZkStarks.QbarWitnessCorrectionInterpolable H (ZkStarks.FFTIdeal.paperData air g P fs qs).Qbar h
```

Lean context

```lean -show (name := lean_context_28_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_28_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_28_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_28_2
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

```lean -show (name := lean_context_28_3)
#print ZkStarks.AIRPaperFieldSetup
```

```leanOutput lean_context_28_3
structure ZkStarks.AIRPaperFieldSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C)
  (D : Finset (ZMod p)) : Type u_1
number of parameters: 13
fields:
  ZkStarks.AIRPaperFieldSetup.h_vD_power_splits : (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
        (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits
  ZkStarks.AIRPaperFieldSetup.h_degree_pos : 0 < air.reducedDegree
  ZkStarks.AIRPaperFieldSetup.ζ : Ksplit
  ZkStarks.AIRPaperFieldSetup.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
constructor:
  ZkStarks.AIRPaperFieldSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {air : ZkStarks.AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (h_vD_power_splits :
      (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
          (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits)
    (h_degree_pos : 0 < air.reducedDegree) (ζ : Ksplit) (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) :
    ZkStarks.AIRPaperFieldSetup Ksplit air D
```

```lean -show (name := lean_context_28_4)
#print ZkStarks.AIRPaperQuerySetSetup
```

```leanOutput lean_context_28_4
structure ZkStarks.AIRPaperQuerySetSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D) (Q_F : Finset (ZkStarks.AIRProtocolField p e))
  (Q_D : Finset (ZMod p)) (n_F n_D : ℕ) : Prop
number of parameters: 21
fields:
  ZkStarks.AIRPaperQuerySetSetup.h_nF : Q_F.card ≤ n_F
  ZkStarks.AIRPaperQuerySetSetup.h_nD : Q_D.card ≤ n_D
  ZkStarks.AIRPaperQuerySetSetup.h_degree_base_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_D : Q_D ⊆ D
  ZkStarks.AIRPaperQuerySetSetup.h_QF_subset_safe : Q_F ⊆
      ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_safe : Q_D ⊆
      ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
        fieldSetup.toGlobalRootProvider.rootBase
constructor:
  ZkStarks.AIRPaperQuerySetSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
    [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
    {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
    {fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D} {Q_F : Finset (ZkStarks.AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : ↑air.reducedDegree ≠ 0) (h_QD_subset_D : Q_D ⊆ D)
    (h_QF_subset_safe : Q_F ⊆ ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ)
    (h_QD_subset_safe :
      Q_D ⊆
        ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
          fieldSetup.toGlobalRootProvider.rootBase) :
    ZkStarks.AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F Q_D n_F n_D
```

:::
::::

## Remark after Lemma 3 (simulating query roots)

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `rem:air:zk`.

The algebraic reconstruction uses root and coset data. The paper's probabilistic polynomial-time construction and its cost analysis are not formalized.

:::

::::claimComparison
:::paperColumn
Paper statement

The usage of splitting fields in the proof of Lemma 3 raises another interesting aspect, namely the running time for simulating the distribution of the queried values. This can be efficiently done by means of the evaluation map $`E` over $`\bar Q`, but for that one has to explicitly construct the set of roots $`\bar Q`. The splitting field $`K` of $`v_D(X^d)` can be generated in probabilistic polynomial time:

* Construct a cyclotomic extension $`K'` of $`F`, which contains all $`(d\cdot |D|)`-th roots of unity. For this, determine the extension degree $`n = [K':F]` as the smallest $`n`, $`1\leq n\leq d`, so that $`d\cdot |D|` divides $`|F|^n - 1`, and sample a monic random polynomial of degree $`n`, and check it on irreducibility using Rabin's test. (By the Moreau necklace counting function, the probability of a random polynomial being irreducible is $`\gt  1 - 1/|F|^{1/2}`.)

* Build an extension $`K` of $`K'` which contains a $`d`-root of any $`a\in D`. For this factorize $`X^d - a` into irreducibles, choose the one of lowest degree for defining $`K'`. To obtain all roots from $`\bar Q = Q_1\cup Q_2 \cup Q_D`, determine the subgroup $`U` of all $`(d\cdot |D|)`-th roots of unity in $`K`. (This is done in probabilistic polynomial time.) Compute the complete preimage of $`D` under the $`d`-th power map by multiplying the defining element of $`K/K'` with all elements of $`U`. The requested evaluation set $`Q_1` for each out-of-domain query is computed by means of $`U`. With the preimage of $`D`, the requested evaluation set $`Q_2` is easily derived, and we are finished. All of the above steps run in probabilistic polynomial time, with respect to the size of the AIR and the security parameter.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Theorem 6 (AIR DEEP-ALI HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:air`.

The honest source computes the randomized AIR quotient and FFT components before later queries. Qbar reconstruction proves the opening law. Lemma 2 compares the full batch, including witness claims at `z` and `g*z` and component claims at `z^d`, with simulator interpolants. A probability-valued continuation receives that batch. The model excludes concrete commitment security and FRI soundness.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol 3 is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_30_1)
#check ZkStarks.theorem6_protocol3_hvzk
```

```leanOutput lean_output_30_1
ZkStarks.theorem6_protocol3_hvzk.{u_1, u_2, u_3} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)}
  {h M C n_F n_D : ℕ} {K : Type u_1} {Coins : Type u_2} {Next : Type u_3} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
  [Algebra (GaloisField p e) K] [IsScalarTower (ZMod p) (GaloisField p e) K]
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hH : Finset.image (fun x => g * x) H = H)
  (QF : GaloisField p e → Coins → Finset (GaloisField p e)) (QD : GaloisField p e → Coins → Finset (ZMod p))
  (P : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (htied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (P i))
  (hrules : ∀ (i : Fin C), MvPolynomial.totalDegree (P i) ≤ air.reducedDegree + 1)
  (hsel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (fs : ZkStarks.AIRPaperFieldSetup K (ZkStarks.mappedAIR air P) D)
  (qs :
    ∀ (a : GaloisField p e) (c : Coins),
      ZkStarks.AIRPaperQuerySetSetup K (ZkStarks.mappedAIR air P) H D g fs (QF a c) (QD a c) n_F n_D)
  (hbudget : 2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(QF a c))
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(QD a c)) (j : ZkStarks.AIRBatch.Claim M air.reducedDegree n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) air.reducedDegree
          (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) (continuation : ZkStarks.FFTIdeal.View air QF QD → PMF Next) :
  (ZkStarks.FFTIdeal.honestLaw air g QF QD P fs hH htied points lambda early coins w hw).bind continuation =
    (ZkStarks.FFTIdeal.simulatorLaw air g QF QD P fs qs hbudget points lambda early coins).bind continuation
```

Lean context

```lean -show (name := lean_context_30_1)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_30_1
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

```lean -show (name := lean_context_30_2)
#print ZkStarks.AIRPaperFieldSetup
```

```leanOutput lean_context_30_2
structure ZkStarks.AIRPaperFieldSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C)
  (D : Finset (ZMod p)) : Type u_1
number of parameters: 13
fields:
  ZkStarks.AIRPaperFieldSetup.h_vD_power_splits : (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
        (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits
  ZkStarks.AIRPaperFieldSetup.h_degree_pos : 0 < air.reducedDegree
  ZkStarks.AIRPaperFieldSetup.ζ : Ksplit
  ZkStarks.AIRPaperFieldSetup.h_primitive : IsPrimitiveRoot self.ζ air.reducedDegree
constructor:
  ZkStarks.AIRPaperFieldSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
    [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {air : ZkStarks.AIRConstraintSystem p Ksplit M C}
    {D : Finset (ZMod p)}
    (h_vD_power_splits :
      (Polynomial.map (algebraMap (ZkStarks.AIRProtocolField p e) Ksplit)
          (ZkStarks.protocolVDPowerPolynomial air.reducedDegree D)).Splits)
    (h_degree_pos : 0 < air.reducedDegree) (ζ : Ksplit) (h_primitive : IsPrimitiveRoot ζ air.reducedDegree) :
    ZkStarks.AIRPaperFieldSetup Ksplit air D
```

```lean -show (name := lean_context_30_3)
#print ZkStarks.AIRPaperQuerySetSetup
```

```leanOutput lean_context_30_3
structure ZkStarks.AIRPaperQuerySetSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D) (Q_F : Finset (ZkStarks.AIRProtocolField p e))
  (Q_D : Finset (ZMod p)) (n_F n_D : ℕ) : Prop
number of parameters: 21
fields:
  ZkStarks.AIRPaperQuerySetSetup.h_nF : Q_F.card ≤ n_F
  ZkStarks.AIRPaperQuerySetSetup.h_nD : Q_D.card ≤ n_D
  ZkStarks.AIRPaperQuerySetSetup.h_degree_base_nonzero : ↑air.reducedDegree ≠ 0
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_D : Q_D ⊆ D
  ZkStarks.AIRPaperQuerySetSetup.h_QF_subset_safe : Q_F ⊆
      ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
  ZkStarks.AIRPaperQuerySetSetup.h_QD_subset_safe : Q_D ⊆
      ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
        fieldSetup.toGlobalRootProvider.rootBase
constructor:
  ZkStarks.AIRPaperQuerySetSetup.mk.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
    {Ksplit : Type u_1} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
    [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
    {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
    {fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D} {Q_F : Finset (ZkStarks.AIRProtocolField p e)}
    {Q_D : Finset (ZMod p)} {n_F n_D : ℕ} (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D)
    (h_degree_base_nonzero : ↑air.reducedDegree ≠ 0) (h_QD_subset_D : Q_D ⊆ D)
    (h_QF_subset_safe : Q_F ⊆ ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ)
    (h_QD_subset_safe :
      Q_D ⊆
        ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g fieldSetup.ζ
          fieldSetup.toGlobalRootProvider.rootBase) :
    ZkStarks.AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F Q_D n_F n_D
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

```lean -show (name := lean_output_32_1)
#check ZkStarks.canonicalDecompositionPolynomial
```

```leanOutput lean_output_32_1
ZkStarks.canonicalDecompositionPolynomial {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (components : Fin d → Polynomial (GaloisField p e)) : Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_32_2)
#check ZkStarks.canonicalAIRBlocks_decomposition
```

```leanOutput lean_output_32_2
ZkStarks.canonicalAIRBlocks_decomposition {p e : ℕ} [Fact (Nat.Prime p)] (k n : ℕ) (q : Polynomial (GaloisField p e)) :
  ZkStarks.canonicalDecompositionPolynomial k (ZkStarks.canonicalAIRBlocks k n q) = q
```

```lean -show (name := lean_output_32_3)
#check ZkStarks.canonicalAIRBlocks_degree_lt
```

```leanOutput lean_output_32_3
ZkStarks.canonicalAIRBlocks_degree_lt {p e : ℕ} [Fact (Nat.Prime p)] (k n : ℕ) (q : Polynomial (GaloisField p e))
  (hq : q.degree < ↑(k * (n + 1))) (i : Fin (n + 1)) : (ZkStarks.canonicalAIRBlocks k n q i).degree < ↑k
```

```lean -show (name := lean_output_32_4)
#check ZkStarks.canonicalBlockSize
```

```leanOutput lean_output_32_4
ZkStarks.canonicalBlockSize (N h n : ℕ) : ℕ
```

Lean context

```lean -show (name := lean_context_32_1)
#check ZkStarks.canonicalAIRBlocks
```

```leanOutput lean_context_32_1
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

```lean -show (name := lean_output_33_1)
#check ZkStarks.canonicalRandomizedComponents
```

```leanOutput lean_output_33_1
ZkStarks.canonicalRandomizedComponents {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (randomizers : Fin (d - 1) → Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  Fin d → Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_33_2)
#check ZkStarks.canonicalDecompositionPolynomial_randomizedComponents
```

```leanOutput lean_output_33_2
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

```lean -show (name := lean_output_34_1)
#check ZkStarks.canonicalRandomizationStep
```

```leanOutput lean_output_34_1
ZkStarks.canonicalRandomizationStep {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ) (i : Fin (d - 1))
  (randomizer : Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  Fin d → Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_34_2)
#check ZkStarks.canonicalRandomizedComponents
```

```leanOutput lean_output_34_2
ZkStarks.canonicalRandomizedComponents {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ} (blockSize : ℕ)
  (randomizers : Fin (d - 1) → Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e)) :
  Fin d → Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_34_3)
#check ZkStarks.canonicalDecompositionPolynomial_randomizedComponents
```

```leanOutput lean_output_34_3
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

```lean -show (name := lean_output_35_1)
#check ZkStarks.canonicalAIR_openings_simulator_correct
```

```leanOutput lean_output_35_1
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

```lean -show (name := lean_context_35_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_35_1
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

```lean -show (name := lean_context_35_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_35_2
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

```lean -show (name := lean_context_35_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_35_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_35_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_35_4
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

$$`2 \cdot\left(e \cdot n_F + n_D\right) \leq h \leq |H|,`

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

## Lemma 4 (Canonical decomposition evaluation)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:canonicaldecomposition:evaluation`.

The joint opening measure follows from AIR satisfaction and the two masking budgets. `theorem7_canonical_opening_hvzk` states that it equals one simulator measure for every valid witness.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations (9) and (10) hold. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the witness polynomials $`(w_1(X), \ldots, w_M(X))`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_37_1)
#check ZkStarks.theorem7_canonical_opening_hvzk
```

```leanOutput lean_output_37_1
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

```lean -show (name := lean_output_37_2)
#check ZkStarks.canonicalAIR_transcript_simulator_correct
```

```leanOutput lean_output_37_2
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

```lean -show (name := lean_output_37_3)
#check ZkStarks.canonicalPolynomialMaskLaw_eq_of_sum_eq
```

```leanOutput lean_output_37_3
ZkStarks.canonicalPolynomialMaskLaw_eq_of_sum_eq.{u_2} {n : ℕ} {F : Type u_2} [Field F] {hp : ℕ} [Fintype F]
  [MeasurableSpace F] [MeasurableSpace ↥(Polynomial.degreeLT F hp)]
  [DiscreteMeasurableSpace ↥(Polynomial.degreeLT F hp)] (Q : Finset F) (hQ : Q.card ≤ hp) (a : ↥Q → F)
  (q q' : Fin (n + 1) → ↥Q → F) (h : ZkStarks.canonicalValueSum a q' = ZkStarks.canonicalValueSum a q) :
  MeasureTheory.Measure.map (fun t => ZkStarks.canonicalMaskValues a q (ZkStarks.canonicalPolynomialMaskValues Q t))
      (ZkStarks.canonicalUniformMasks (↥(Polynomial.degreeLT F hp)) n) =
    MeasureTheory.Measure.map (fun t => ZkStarks.canonicalMaskValues a q' (ZkStarks.canonicalPolynomialMaskValues Q t))
      (ZkStarks.canonicalUniformMasks (↥(Polynomial.degreeLT F hp)) n)
```

```lean -show (name := lean_output_37_4)
#check ZkStarks.canonicalAIRHonestTranscript_eq_map
```

```leanOutput lean_output_37_4
ZkStarks.canonicalAIRHonestTranscript_eq_map {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} (g : ZMod p) (qs : ZkStarks.QuerySet' p e H h n_F n_D) (w : Fin M → Polynomial (ZMod p))
  (k n hp : ℕ)
  (components : (Fin M → ZkStarks.Prob.PolynomialsDegreeLt p h) → Fin (n + 1) → Polynomial (GaloisField p e)) :
  ZkStarks.canonicalAIRHonestTranscript g qs w k n hp components =
    MeasureTheory.Measure.map (ZkStarks.canonicalAIRProjectOpenings g qs)
      (ZkStarks.canonicalAIRHonestOpenings g qs w k n hp components)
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
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_37_2
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_37_3)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_37_3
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

```lean -show (name := lean_context_37_4)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_37_4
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

The IOP from Protocol 3, with quotient decomposition 8 instead of 5, is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_38_1)
#check ZkStarks.theorem7_canonical_hvzk
```

```leanOutput lean_output_38_1
ZkStarks.theorem7_canonical_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} {Next : Type u_2}
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_reduced : air.reducedDegree = n + 1)
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ air.reducedDegree + 1)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.CanonicalIdeal.QueryView queries → PMF Next) :
  ((ZkStarks.CanonicalIdeal.honestLaw g queries air hH constraintPoly h_tied points lambda early coins w hw hp).bind
      fun v => continuation (ZkStarks.CanonicalIdeal.project g queries v)) =
    (ZkStarks.CanonicalIdeal.simulatorLaw g queries air points lambda early coins hp).bind fun v =>
      continuation (ZkStarks.CanonicalIdeal.project g queries v)
```

```lean -show (name := lean_output_38_2)
#check ZkStarks.CanonicalIdeal.honestLaw_eq_simulatorLaw
```

```leanOutput lean_output_38_2
ZkStarks.CanonicalIdeal.honestLaw_eq_simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (hg : g ≠ 0) (hH : Finset.image (fun x => g * x) H = H)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ n + 2)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) :
  ZkStarks.CanonicalIdeal.honestLaw g queries air hH constraintPoly h_tied points lambda early coins w hw hp =
    ZkStarks.CanonicalIdeal.simulatorLaw g queries air points lambda early coins hp
```

```lean -show (name := lean_output_38_3)
#check ZkStarks.CanonicalIdeal.polynomials_degree
```

```leanOutput lean_output_38_3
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
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_38_2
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

```lean -show (name := lean_context_38_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_38_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_38_4)
#print ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_38_4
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

```lean -show (name := lean_output_39_1)
#check ZkStarks.LagrangeCosetGeometry.components
```

```leanOutput lean_output_39_1
ZkStarks.LagrangeCosetGeometry.components.{u_1} {F : Type u_1} [Field F] {n : ℕ}
  (G : ZkStarks.LagrangeCosetGeometry F n) (q : Polynomial F) : Fin (n + 1) → Polynomial F
```

```lean -show (name := lean_output_39_2)
#check ZkStarks.LagrangeCosetGeometry.decomposition
```

```leanOutput lean_output_39_2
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

```lean -show (name := lean_output_40_1)
#check ZkStarks.lagrangeSelectorPolynomial
```

```leanOutput lean_output_40_1
ZkStarks.lagrangeSelectorPolynomial.{u_1} {F : Type u_1} [Field F] {n : ℕ} (vanishing : Fin (n + 1) → Polynomial F)
  (c : Fin (n + 1) → F) (i : Fin (n + 1)) : Polynomial F
```

```lean -show (name := lean_output_40_2)
#print ZkStarks.LagrangeCosetGeometry
```

```leanOutput lean_output_40_2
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

The paper location is LaTeX label `e:zk:quotients:lagrange`, PDF Equation (13).

Defines the masked component polynomials and proves their evaluation formula, including the compensating final component.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} \hat q_i(X) &= q_i(X) + v_{H_i}(X) \cdot t_i(X) \in F[X]^{\lt  |H| + h_p}, \end{aligned}`

with $`t_i(X)\leftarrow F[X]^{\lt  h_p}` and $`h_p` as specified below, and

$$`\begin{aligned} \hat q_d(X) &= q_d(X) - v_{H_d}(X) \cdot \sum_{k=1}^{d-1} c_d^{-1}\cdot c_i\cdot t_i(X), \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_41_1)
#check ZkStarks.lagrangeMaskPolynomials
```

```leanOutput lean_output_41_1
ZkStarks.lagrangeMaskPolynomials.{u_1} {F : Type u_1} [Field F] {n : ℕ} (vanishing : Fin (n + 1) → Polynomial F)
  (c : Fin (n + 1) → F) (q : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial F) : Fin (n + 1) → Polynomial F
```

```lean -show (name := lean_output_41_2)
#check ZkStarks.eval_lagrangeMaskPolynomials
```

```leanOutput lean_output_41_2
ZkStarks.eval_lagrangeMaskPolynomials.{u_1} {F : Type u_1} [Field F] {n : ℕ} (vanishing : Fin (n + 1) → Polynomial F)
  (c : Fin (n + 1) → F) (q : Fin (n + 1) → Polynomial F) (t : Fin n → Polynomial F) (z : F) :
  (fun i => Polynomial.eval z (ZkStarks.lagrangeMaskPolynomials vanishing c q t i)) =
    ZkStarks.lagrangeMaskValues (fun i => Polynomial.eval z (vanishing i)) c (fun i => Polynomial.eval z (q i)) fun i =>
      Polynomial.eval z (t i)
```

Lean context

```lean -show (name := lean_context_41_1)
#check ZkStarks.lagrangeMaskValues
```

```leanOutput lean_context_41_1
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

```lean -show (name := lean_output_42_1)
#check ZkStarks.LagrangeCosetGeometry.masked_decomposition
```

```leanOutput lean_output_42_1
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

```lean -show (name := lean_output_43_1)
#check ZkStarks.lagrangeAIR_openings_simulator_correct
```

```leanOutput lean_output_43_1
ZkStarks.lagrangeAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (hsafe : ∀ (i : Fin (n + 1)), ∀ z ∈ ZkStarks.toyWitnessQuerySet qs, z ∉ G.cosets i)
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

```lean -show (name := lean_context_43_1)
#print ZkStarks.QuerySet'
```

```leanOutput lean_context_43_1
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

```lean -show (name := lean_context_43_2)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_43_2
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

```lean -show (name := lean_context_43_3)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_43_3
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

```lean -show (name := lean_context_43_4)
#check ZkStarks.toyWitnessQuerySet
```

```leanOutput lean_context_43_4
ZkStarks.toyWitnessQuerySet {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
  (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) : Finset (GaloisField p e)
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

```lean -show (name := lean_output_44_1)
#check ZkStarks.lagrangeAIR_openings_simulator_correct
```

```leanOutput lean_output_44_1
ZkStarks.lagrangeAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (hsafe : ∀ (i : Fin (n + 1)), ∀ z ∈ ZkStarks.toyWitnessQuerySet qs, z ∉ G.cosets i)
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
#check ZkStarks.toyWitnessQuerySet
```

```leanOutput lean_context_44_4
ZkStarks.toyWitnessQuerySet {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg n_F n_D : ℕ}
  (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) : Finset (GaloisField p e)
```

:::
::::

## Lemma 5 (Lagrange decomposition evaluation)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:lagrange:decomposition:evaluation`.

The honest prover derives its quotient from the full randomized witness and constructs its Lagrange components. Cross-family masking hides individual component values conditional on their weighted total. The proof uses both masking budgets and avoidance of every decomposition coset.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations (16) and (17) hold. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the witness polynomials $`(w_1(X), \ldots, w_M(X))`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_45_1)
#check ZkStarks.lagrangePolynomialMaskLaw_eq_of_sum_eq
```

```leanOutput lean_output_45_1
ZkStarks.lagrangePolynomialMaskLaw_eq_of_sum_eq.{u_1} {F : Type u_1} [Field F] {n hp : ℕ} [Fintype F]
  [MeasurableSpace F] [MeasurableSpace ↥(Polynomial.degreeLT F hp)]
  [DiscreteMeasurableSpace ↥(Polynomial.degreeLT F hp)] (Q : Finset F) (hQ : Q.card ≤ hp) (v : Fin (n + 1) → ↥Q → F)
  (c : Fin (n + 1) → F) (q q' : Fin (n + 1) → ↥Q → F) (hv : ∀ (i : Fin (n + 1)) (z : ↥Q), v i z ≠ 0)
  (hc : c (Fin.last n) ≠ 0)
  (h :
    ∀ (z : ↥Q),
      (ZkStarks.lagrangeValueSum (fun i => v i z) c fun i => q' i z) =
        ZkStarks.lagrangeValueSum (fun i => v i z) c fun i => q i z) :
  ZkStarks.lagrangePolynomialMaskMeasure Q v c q = ZkStarks.lagrangePolynomialMaskMeasure Q v c q'
```

```lean -show (name := lean_output_45_2)
#check ZkStarks.lagrangeAIR_openings_simulator_correct
```

```leanOutput lean_output_45_2
ZkStarks.lagrangeAIR_openings_simulator_correct {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M C n hp : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p) (hg : g ≠ 0)
  (hH : Finset.image (fun x => g * x) H = H) (qs : ZkStarks.QuerySet' p e H h n_F n_D)
  (hsafe : ∀ (i : Fin (n + 1)), ∀ z ∈ ZkStarks.toyWitnessQuerySet qs, z ∉ G.cosets i)
  (h_budget : 2 * (e * n_F + n_D) ≤ h) (hp_budget : n_F + n_D ≤ hp)
  (challenges : ZkStarks.AIRChallenges (GaloisField p e))
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) :
  ZkStarks.lagrangeAIRHonestOpenings G g qs w hp
      (ZkStarks.lagrangeAIRComponents G air g hH challenges constraintPoly h_tied w hw) =
    ZkStarks.lagrangeAIRSimulatorOpenings G air g qs challenges hp
```

```lean -show (name := lean_output_45_3)
#check ZkStarks.LagrangeIdeal.observe_law
```

```leanOutput lean_output_45_3
ZkStarks.LagrangeIdeal.observe_law {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M n n_F n_D : ℕ} (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (g : ZMod p)
  (qs : ZkStarks.QuerySet' p e H h n_F n_D) (w : Fin M → Polynomial (ZMod p))
  (components : (Fin M → ZkStarks.Prob.PolynomialsDegreeLt p h) → Fin (n + 1) → Polynomial (GaloisField p e)) :
  MeasureTheory.Measure.map
      (ZkStarks.LagrangeIdeal.observe g qs w fun s =>
        ZkStarks.lagrangeMaskPolynomials G.vanishing G.constants (components s.1) fun j => ↑(s.2 j))
      (ZkStarks.LagrangeIdeal.sourceLaw p e h hp M n) =
    ZkStarks.lagrangeAIRHonestOpenings G g qs w hp components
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
#print ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_45_2
@[expose] def ZkStarks.Prob.PolynomialsDegreeLt : (p : ℕ) → [Fact (Nat.Prime p)] → ℕ → Type :=
fun p [Fact (Nat.Prime p)] h => { poly // poly.degree < ↑h }
```

```lean -show (name := lean_context_45_3)
#print ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_45_3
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

```lean -show (name := lean_context_45_4)
#print ZkStarks.AIRChallenges
```

```leanOutput lean_context_45_4
structure ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
number of parameters: 1
fields:
  ZkStarks.AIRChallenges.lambda : K
constructor:
  ZkStarks.AIRChallenges.mk.{u_1} {K : Type u_1} (lambda : K) : ZkStarks.AIRChallenges K
```

:::
::::

## Theorem 8 (Lagrange decomposition HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:lagrange`.

The honest experiment fixes witnesses before the AIR challenge and quotient oracles before later queries. Openings and batching use the same full polynomial source. The simulator constructs surrogates, and Lemma 2 equates the entire masked batch law. A probability-valued FRI continuation receives that batch and permitted openings. The source laws are normalized; concrete hash and FRI security are outside this model.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol 3, with quotient decomposition 15 instead of 5, is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_46_1)
#check ZkStarks.theorem8_lagrange_hvzk
```

```leanOutput lean_output_46_1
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
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hsafe :
    ∀ (a : GaloisField p e) (c : Coins) (i : Fin (n + 1)),
      ∀ z ∈ ZkStarks.toyWitnessQuerySet (queries a c), z ∉ G.cosets i)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.LagrangeIdeal.FullQueryView queries → PMF Next) :
  ((ZkStarks.LagrangeIdeal.fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw
          hp).bind
      fun v => continuation (ZkStarks.LagrangeIdeal.fullProject g queries v)) =
    (ZkStarks.LagrangeIdeal.fullSimulatorLaw g queries G air points lambda early coins hp).bind fun v =>
      continuation (ZkStarks.LagrangeIdeal.fullProject g queries v)
```

```lean -show (name := lean_output_46_2)
#check ZkStarks.LagrangeIdeal.fullHonestLaw_eq_simulatorLaw
```

```leanOutput lean_output_46_2
ZkStarks.LagrangeIdeal.fullHonestLaw_eq_simulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (hcard : ∀ (i : Fin (n + 1)), (G.cosets i).card = H.card)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (hg : g ≠ 0) (hH : Finset.image (fun x => g * x) H = H)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ n + 2)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hbudget : 2 * (e * n_F + n_D) ≤ h) (hpbudget : n_F + n_D ≤ hp)
  (hsafe :
    ∀ (a : GaloisField p e) (c : Coins) (i : Fin (n + 1)),
      ∀ z ∈ ZkStarks.toyWitnessQuerySet (queries a c), z ∉ G.cosets i)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card) :
  ZkStarks.LagrangeIdeal.fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw hp =
    ZkStarks.LagrangeIdeal.fullSimulatorLaw g queries G air points lambda early coins hp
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
#print ZkStarks.LagrangeCosetGeometry
```

```leanOutput lean_context_46_2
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

```lean -show (name := lean_context_46_3)
#check ZkStarks.LagrangeIdeal.FullQueryView
```

```leanOutput lean_context_46_3
ZkStarks.LagrangeIdeal.FullQueryView.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h M n n_F n_D : ℕ} {Coins : Type u_1} (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D) :
  Type u_1
```

```lean -show (name := lean_context_46_4)
#check ZkStarks.LagrangeIdeal.fullHonestLaw
```

```leanOutput lean_context_46_4
ZkStarks.LagrangeIdeal.fullHonestLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (hH : Finset.image (fun x => g * x) H = H) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hp : ℕ) : PMF (ZkStarks.LagrangeIdeal.FullView g queries)
```

```lean -show (name := lean_context_46_5)
#check ZkStarks.LagrangeIdeal.fullSimulatorLaw
```

```leanOutput lean_context_46_5
ZkStarks.LagrangeIdeal.fullSimulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h M C n n_F n_D : ℕ} {Coins : Type u_1} (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : PMF (GaloisField p e))
  (coins : GaloisField p e → PMF Coins) (hp : ℕ) : PMF (ZkStarks.LagrangeIdeal.FullView g queries)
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

The paper location is PDF Section 5, page 17, first two paragraphs.

This is an implementation-cost claim about FRI commitments and wide traces. The repository does not model commitment cost.

:::

::::claimComparison
:::paperColumn
Paper statement

The size of the evaluation domain $`D` can be kept, at the cost of only a single additional commitment in the batching step of FRI. (Recall that using $`\mathsf{RS}[F,D,\hat k]` with $`\hat k = |H| + \lceil (d+1)/d\cdot h \rceil` in the batching step of FRI does not have significant impact on the overall sampling parameter $`n_D`.) Therefore, in the wide trace regime with many column polynomials to be commitment, the hashing costs remain essentially the same.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::

## Section 5 arithmetic cost estimates

:::claimMeta
Coverage status is `documented`.

The paper location is PDF Section 5, pages 17 to 18.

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

# Appendix A: Permutation arguments

## Appendix A permutation arguments

:::claimMeta
Coverage status is `documented`.

The paper location is LaTeX label `s:permutation`, PDF Appendix A.

This section container includes formal constraint rows and separate documented statistical-ZK guidance.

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

The paper location is LaTeX label `e:grand:product`, PDF Equation (18).

Defines the finite-domain ratio in Equation (18) and proves it equals one from product equality and a nonzero denominator. Permutation equivalence and soundness are not proved.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\prod_{x\in H} \frac{\alpha - w_1(x)}{\alpha - w_2(x)} = 1.`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_51_1)
#check ZkStarks.grandProductRatio
```

```leanOutput lean_output_51_1
ZkStarks.grandProductRatio.{u_1, u_2} {ι : Type u_1} {F : Type u_2} [Field F] (H : Finset ι) (alpha : F)
  (w₁ w₂ : ι → F) : F
```

```lean -show (name := lean_output_51_2)
#check ZkStarks.grandProductRatio_eq_one_of_products_eq
```

```leanOutput lean_output_51_2
ZkStarks.grandProductRatio_eq_one_of_products_eq.{u_1, u_2} {ι : Type u_1} {F : Type u_2} [Field F] (H : Finset ι)
  (alpha : F) (w₁ w₂ : ι → F) (h_products : ∏ x ∈ H, (alpha - w₁ x) = ∏ x ∈ H, (alpha - w₂ x))
  (h_denominator : ∏ x ∈ H, (alpha - w₂ x) ≠ 0) : ZkStarks.grandProductRatio H alpha w₁ w₂ = 1
```

:::
::::

## Running-product initial constraint

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:running:product:initial:constraint`, PDF Equation (19).

Defines the scalar boundary equation. A global cyclic running-product witness is not constructed.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} (Z(x) - 1) \cdot L_1(x) &= 0, \end{aligned}`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_52_1)
#print ZkStarks.runningProductInitialConstraint
```

```leanOutput lean_output_52_1
@[expose] def ZkStarks.runningProductInitialConstraint.{u_1} : {F : Type u_1} → [Field F] → F → F → Prop :=
fun {F} [Field F] L₁ Z => L₁ * (Z - 1) = 0
```

:::
::::

## Running-product incremental constraint

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:running:product:incremental:constraint`, PDF Equation (20).

Defines the scalar adjacent-point equation. Global satisfiability over the trace domain is not proved.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} Z(g\cdot x)\cdot (\alpha - w_2(x)) &= Z(x)\cdot (\alpha - w_1(x)), \end{aligned}`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_53_1)
#print ZkStarks.runningProductIncrementalConstraint
```

```leanOutput lean_output_53_1
@[expose] def ZkStarks.runningProductIncrementalConstraint.{u_1} : {F : Type u_1} →
  [Field F] → F → F → F → F → F → Prop :=
fun {F} [Field F] alpha w₁ w₂ Z Znext => Znext * (alpha - w₂) = Z * (alpha - w₁)
```

:::
::::

## Original running-product critical-point failures

:::claimMeta
Coverage status is `checked`.

The paper location is PDF Appendix A, pages 20 to 21, critical-point discussion.

Proves local inconsistency when a backward critical point meets the first boundary, or a forward critical point meets the last boundary.

:::

::::claimComparison
:::paperColumn
Paper statement

It now depends on the position of forward and backward propagation points (if present), whether the constraint system is satisfiable.

* If the first critical point on $`H` is a backward propagation point, including the case $`x=1`, then this contradicts the initial boundary condition imposed by (19). Likewise, if the last critical point of the domain is a forward propagation point.

* If both first and last critical points are of the respective other types, then the prover may choose $`Z` throughout zero between these points. On the remaining interval around $`x= 1` the values of $`Z` are uniquely determined from (19) together with (20), and the resulting $`Z(X)` satisfies the constraints over the entire domain $`H`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_54_1)
#check ZkStarks.originalRunningProduct_unsatisfiable_at_first_backward_critical_point
```

```leanOutput lean_output_54_1
ZkStarks.originalRunningProduct_unsatisfiable_at_first_backward_critical_point.{u_1} {F : Type u_1} [Field F]
  (alpha w₁ : F) (h₁ : w₁ ≠ alpha) :
  ¬∃ Z Znext,
      ZkStarks.runningProductInitialConstraint 1 Z ∧ ZkStarks.runningProductIncrementalConstraint alpha w₁ alpha Z Znext
```

```lean -show (name := lean_output_54_2)
#check ZkStarks.originalRunningProduct_unsatisfiable_at_last_forward_critical_point
```

```leanOutput lean_output_54_2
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

The paper location is PDF Appendix A, page 21, weakened complete constraint.

Proves equivalence with the original equation at regular points and acceptance at the two critical boundary cases. Global completeness and statistical zero knowledge are not proved.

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

```lean -show (name := lean_output_55_1)
#print ZkStarks.mutedRunningProductIncrementalConstraint
```

```leanOutput lean_output_55_1
@[expose] def ZkStarks.mutedRunningProductIncrementalConstraint.{u_1} : {F : Type u_1} →
  [Field F] → F → F → F → F → F → Prop :=
fun {F} [Field F] alpha w₁ w₂ Z Znext => (alpha - w₁) * (alpha - w₂) * (Znext * (alpha - w₂) - Z * (alpha - w₁)) = 0
```

```lean -show (name := lean_output_55_2)
#check ZkStarks.mutedRunningProductIncrementalConstraint_iff_of_regular
```

```leanOutput lean_output_55_2
ZkStarks.mutedRunningProductIncrementalConstraint_iff_of_regular.{u_1} {F : Type u_1} [Field F]
  {alpha w₁ w₂ Z Znext : F} (h₁ : alpha - w₁ ≠ 0) (h₂ : alpha - w₂ ≠ 0) :
  ZkStarks.mutedRunningProductIncrementalConstraint alpha w₁ w₂ Z Znext ↔
    ZkStarks.runningProductIncrementalConstraint alpha w₁ w₂ Z Znext
```

```lean -show (name := lean_output_55_3)
#check ZkStarks.mutedRunningProduct_accepts_first_backward_critical_point
```

```leanOutput lean_output_55_3
ZkStarks.mutedRunningProduct_accepts_first_backward_critical_point.{u_1} {F : Type u_1} [Field F] (alpha w₁ Znext : F) :
  ZkStarks.runningProductInitialConstraint 1 1 ∧
    ZkStarks.mutedRunningProductIncrementalConstraint alpha w₁ alpha 1 Znext
```

```lean -show (name := lean_output_55_4)
#check ZkStarks.mutedRunningProduct_accepts_last_forward_critical_point
```

```leanOutput lean_output_55_4
ZkStarks.mutedRunningProduct_accepts_last_forward_critical_point.{u_1} {F : Type u_1} [Field F] (alpha w₂ Z : F) :
  ZkStarks.runningProductInitialConstraint 1 1 ∧ ZkStarks.mutedRunningProductIncrementalConstraint alpha alpha w₂ Z 1
```

:::
::::

## Fractional-decomposition statistical-ZK guidance

:::claimMeta
Coverage status is `documented`.

The paper location is PDF Appendix A, final paragraph on page 21.

This is a recommendation about an engineering tradeoff and does not state a precise theorem.

:::

::::claimComparison
:::paperColumn
Paper statement

In certain applications (e.g. zero-knowledge virtual machines) permutation arguments are combined with lookup arguments into an overall argument based on fractional decompositions. For these combined arguments perfect zero-knowledge is often too costly, and we suggest to keep with statistical zero-knowledge.

:::

:::leanColumn
Lean coverage

The excerpt is documented here without a corresponding Lean proof.

:::
::::
