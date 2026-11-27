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
Lean declarations. Checked declarations are compiled below with `#check`.

The ledger contains `56` items. Of these, `48` are checked,
`8` are documented, `0` are gaps, and
`0` excluded. Formal coverage is `48/48`.

# BSCR randomization and extension fields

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

This is a section container. Its protocols, formulas, lemmas, remarks, and theorem have separate ledger entries.

:::
::::

# Protocol 1 (Toy IOP using FRI)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `prot:toy`.

The listed Lean declarations compile and formalize this paper item.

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

for every $`i=1, \ldots, M`, where $`Q_F = \{z_1,\ldots, z_{n_F}\}`. Then, both prover run Protocol prot:batchFRI with $`n_D` query rounds on the DEEP quotients of $`\hat w_1(X), \ldots, \hat w_M(X)` with respect to the claims $`\vec v_{i,F}`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_2_1)
#check ZkStarks.honestTranscriptCountingMeasure
```

```leanOutput lean_output_2_1
ZkStarks.honestTranscriptCountingMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (w : Fin M → Polynomial (ZMod p))
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)] :
  MeasureTheory.Measure (ZkStarks.ProtocolTranscript p e M qs.Q_F)
```

```lean -show (name := lean_output_2_2)
#check ZkStarks.simulatorTranscriptCountingMeasure
```

```leanOutput lean_output_2_2
ZkStarks.simulatorTranscriptCountingMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)] :
  MeasureTheory.Measure (ZkStarks.ProtocolTranscript p e M qs.Q_F)
```

```lean -show (name := lean_output_2_3)
#check ZkStarks.ToyFullWitnessProtocolZK
```

```leanOutput lean_output_2_3
ZkStarks.ToyFullWitnessProtocolZK {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) : Prop
```

Lean context

```lean -show (name := lean_context_2_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_2_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_2_2)
#check ZkStarks.ProtocolTranscript
```

```leanOutput lean_context_2_2
ZkStarks.ProtocolTranscript (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (M : ℕ)
  (Q_F : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_2_3)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_2_3
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_2_4)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_2_4
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

:::
::::

# Protocol 1 masking budget

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:size:S`, PDF Equation (1).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`e\cdot n_F + n_D \leq h,`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_3_1)
#check ZkStarks.protocol1MaskingBudget
```

```leanOutput lean_output_3_1
ZkStarks.protocol1MaskingBudget (extensionDegree n_F n_D : ℕ) : ℕ
```

```lean -show (name := lean_output_3_2)
#check ZkStarks.protocol1MaskingBudget_le
```

```leanOutput lean_output_3_2
ZkStarks.protocol1MaskingBudget_le (extensionDegree n_F n_D : ℕ) :
  extensionDegree * n_F + n_D ≤ ZkStarks.protocol1MaskingBudget extensionDegree n_F n_D
```

```lean -show (name := lean_output_3_3)
#check ZkStarks.qF_card_mul_le_h
```

```leanOutput lean_output_3_3
ZkStarks.qF_card_mul_le_h {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
  (qs : ZkStarks.QuerySet' p e H h n_F n_D) (h_bound : e * n_F + n_D ≤ h) : e * qs.Q_F.card ≤ h
```

Lean context

```lean -show (name := lean_context_3_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_3_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

:::
::::

# Protocol 1 randomized witness formula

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
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_4_1
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

:::
::::

# Protocol 2 (FRI batch evaluation proof with zk)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `prot:batchFRI`.

The listed Lean declarations compile and formalize this paper item.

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
#check ZkStarks.MaskBatchTranscript
```

```leanOutput lean_output_5_1
ZkStarks.MaskBatchTranscript (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (Q_D : Finset (ZMod p)) : Type
```

```lean -show (name := lean_output_5_2)
#check ZkStarks.paperMaskBatchTranscriptMap
```

```leanOutput lean_output_5_2
ZkStarks.paperMaskBatchTranscriptMap {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) → ZkStarks.MaskBatchTranscript p e Q_D
```

```lean -show (name := lean_output_5_3)
#check ZkStarks.Protocol2DeepQuotientData
```

```leanOutput lean_output_5_3
ZkStarks.Protocol2DeepQuotientData {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} (points : Fin m → GaloisField p e)
  (values : Fin M → Fin m → GaloisField p e) (w_hat : Fin M → Polynomial (ZMod p)) : Type
```

```lean -show (name := lean_output_5_4)
#check ZkStarks.protocol2DeepQuotientBatchPart
```

```leanOutput lean_output_5_4
ZkStarks.protocol2DeepQuotientBatchPart {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} {points : Fin m → GaloisField p e}
  {values : Fin M → Fin m → GaloisField p e} {w_hat : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat) : Polynomial (GaloisField p e)
```

Lean context

```lean -show (name := lean_context_5_1)
#check ZkStarks.ExtensionMaskPolynomialSource
```

```leanOutput lean_context_5_1
ZkStarks.ExtensionMaskPolynomialSource (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (N : ℕ) : Type
```

:::
::::

# Protocol 2 batch polynomial

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:batching`, PDF Equation (2).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} h(X) &= h_0(X) + X^{h-1}\cdot h_1(X) \\ &= R(X) + \sum_{i=1}^M \lambda^{|Q_F|\cdot (i-1)} \cdot \sum_{j = 1}^{|Q_F|} \lambda^{j} \cdot \frac{\hat w_i(X) - v_i(z_j)}{X - z_j}, \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_6_1)
#check ZkStarks.batchPolynomial
```

```leanOutput lean_output_6_1
ZkStarks.batchPolynomial (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [_he : Fact (e > 0)] (M : ℕ) (lambda : GaloisField p e)
  (w_hat : Fin M → Polynomial (ZMod p)) (R : Polynomial (ZMod p)) : Polynomial (GaloisField p e)
```

```lean -show (name := lean_output_6_2)
#check ZkStarks.paperMaskBatchTranscriptMap
```

```leanOutput lean_output_6_2
ZkStarks.paperMaskBatchTranscriptMap {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) → ZkStarks.MaskBatchTranscript p e Q_D
```

Lean context

```lean -show (name := lean_context_6_1)
#check ZkStarks.ExtensionMaskPolynomialSource
```

```leanOutput lean_context_6_1
ZkStarks.ExtensionMaskPolynomialSource (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (N : ℕ) : Type
```

:::
::::

# Protocol 2 arbitrary decomposition remark

:::claimMeta
Coverage status is `checked`.

The paper location is PDF Remark 1 after Protocol 2, page 7.

The paper allows any decomposition h = h₀ + X^(h-1) h₁. Protocol2FRIDecomposition records the reconstruction law used by the linked FRI view.

:::

::::claimComparison
:::paperColumn
Paper statement

The source is identified by the paper locator above.

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_7_1)
#check ZkStarks.Protocol2FRIDecomposition
```

```leanOutput lean_output_7_1
ZkStarks.Protocol2FRIDecomposition (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (hdeg : ℕ) : Type
```

:::
::::

# Lemma 1 (Extension field evaluation)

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
ZkStarks.lemma1_extension_field_evaluation (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)]
  (H : Finset (ZMod p)) (hdeg M : ℕ) (w : Fin M → Polynomial (ZMod p)) (n_F n_D : ℕ)
  (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (h_bound : e * n_F + n_D ≤ hdeg) (_h_H_nonempty : H.Nonempty)
  (_h_h_pos : hdeg > 0) [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)] (i : Fin M) :
  ZkStarks.Prob.EvaluationsUniform H (w i) qs.Q_F hdeg ∧ ZkStarks.Prob.EvaluationsIndependent H qs.Q_F hdeg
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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_8_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_8_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_8_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_8_3)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_8_3
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_8_4)
#check ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_8_4
ZkStarks.Prob.EvaluationRange {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (h : ℕ) : Type
```

:::
::::

# Lemma 1 Galois closure

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:galois-closure`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\bar Q = \bigcup_{\phi\in\mathsf{Gal}(F/\mathbb F_p)} \phi^k (Q_F) \cup Q_D`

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

# Lemma 1 degree bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:degree-bound`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\deg v(X) = |\bar Q| \leq e\cdot n_F + n_D`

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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_10_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

:::
::::

# Lemma 1 randomizer kernel

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:randomizer-kernel`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\ker(E) \cap v_H(X) \cdot \mathbb F_p[X]^{\lt  h} = v_H(X) \cdot v(X)\cdot \mathbb F_p[X]^{\lt  h -|\bar Q|}`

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

# Lemma 1 evaluation image

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:lemma1:evaluation-image`.

This support row captures the range-valued image statement used to compare the paper proof with the Lean range codomain.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`E(v_H(X)\cdot \mathbb F_p[X]^{\lt h}) = E(\mathbb F_p[X]^{\lt |H| + h}) = E(\mathbb F_p[X])`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_12_1)
#check ZkStarks.Prob.EvaluationRangeDegreeReduction
```

```leanOutput lean_output_12_1
ZkStarks.Prob.EvaluationRangeDegreeReduction {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  (Q : Finset (GaloisField p e)) (h : ℕ) : Prop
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
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_12_1
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_12_2)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_12_2
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_12_3)
#check ZkStarks.Prob.EvaluationsUniform
```

```leanOutput lean_context_12_3
ZkStarks.Prob.EvaluationsUniform {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] : Prop
```

:::
::::

# Remark after Lemma 1 (range-valued simulator)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `rem:evaluation`.

The range-valued probability law and its ambient pushforward state the simulator distribution described in the remark.

:::

::::claimComparison
:::paperColumn
Paper statement

The proof of the lemma shows that the distribution of the queried values is uniform over the range of the evaluation map $`E: \mathbb F_p[X] \longrightarrow F^{Q}` over the set $`Q= Q_F \cup Q_D`, and it can be efficiently simulated for example by sampling uniformly from $`\mathbb F_p[X]^{\lt |H| + h}` and applying $`E`. In the terminology of `Aurora` the lemma states that Protocol prot:toy is perfect honest-verifier zero-knowledge against query bound $`n_D`, meaning that it is zero-knowledge even under further (at most) $`n_D` queries beyond the protocol execution.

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
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_13_1
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_13_2)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_13_2
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_13_3)
#check ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_13_3
ZkStarks.Prob.EvaluationRange {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (h : ℕ) : Type
```

```lean -show (name := lean_context_13_4)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_13_4
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

:::
::::

# Lemma 2 (Decoupling Lemma)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:decoupling`.

The first theorem proves equality of the pre-FRI probability laws. The second transports that equality through any deterministic FRI transcript map.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`Q_F` and $`Q_D` as in Lemma lem:evaluation, and fix $`\lambda\in F` in Protocol prot:batchFRI. Given the values $`\hat w_i(z)|_{z\in Q_F\cup Q_D}`, $`i=1,\ldots, M`, the joint distribution of $`R(z)|_{z\in Q_D}` and the batch polynomial $`h(X)` is independent of $`\hat w_1(X), \ldots, \hat w_M(X)`.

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
#check ZkStarks.deterministic_simulator_correct_of_pretranscript_eq
```

```leanOutput lean_output_14_2
ZkStarks.deterministic_simulator_correct_of_pretranscript_eq.{u_1, u_2} {PreTranscript : Type u_1}
  {Transcript : Type u_2} [MeasurableSpace PreTranscript] [MeasurableSpace Transcript]
  (transcriptMap : PreTranscript → Transcript) {μ_honest μ_simulator : MeasureTheory.Measure PreTranscript}
  (hμ : μ_honest = μ_simulator) :
  ZkStarks.deterministicHonestTranscriptMeasure transcriptMap μ_honest =
    ZkStarks.deterministicSimulatorTranscriptMeasure transcriptMap μ_simulator
```

Lean context

```lean -show (name := lean_context_14_1)
#check ZkStarks.Protocol2BatchDifferenceCertificate
```

```leanOutput lean_context_14_1
ZkStarks.Protocol2BatchDifferenceCertificate {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat') : Type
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
#check ZkStarks.deterministicHonestTranscriptMeasure
```

```leanOutput lean_context_14_3
ZkStarks.deterministicHonestTranscriptMeasure.{u_1, u_2} {PreTranscript : Type u_1} {Transcript : Type u_2}
  [MeasurableSpace PreTranscript] [MeasurableSpace Transcript] (transcriptMap : PreTranscript → Transcript)
  (μ_honest : MeasureTheory.Measure PreTranscript) : MeasureTheory.Measure Transcript
```

```lean -show (name := lean_context_14_4)
#check ZkStarks.deterministicSimulatorTranscriptMeasure
```

```leanOutput lean_context_14_4
ZkStarks.deterministicSimulatorTranscriptMeasure.{u_1, u_2} {PreTranscript : Type u_1} {Transcript : Type u_2}
  [MeasurableSpace PreTranscript] [MeasurableSpace Transcript] (transcriptMap : PreTranscript → Transcript)
  (μ_simulator : MeasureTheory.Measure PreTranscript) : MeasureTheory.Measure Transcript
```

:::
::::

# Remark after Lemma 2 (FRI transcript independence)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `rem:decoupling`.

The deterministic pushforward theorem and the Protocol 2 view theorem prove that folded components and the linked FRI view remain witness-independent.

:::

::::claimComparison
:::paperColumn
Paper statement

With $`h(X)` being independent of $`\hat w_1(X), \ldots, \hat w_M(X)`, so is the distribution of the component polynomials $`h_0(X)` and $`h_1(X)`, as well as the entire further transcript of FRI is also independent.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_15_1)
#check ZkStarks.deterministic_simulator_correct_of_pretranscript_eq
```

```leanOutput lean_output_15_1
ZkStarks.deterministic_simulator_correct_of_pretranscript_eq.{u_1, u_2} {PreTranscript : Type u_1}
  {Transcript : Type u_2} [MeasurableSpace PreTranscript] [MeasurableSpace Transcript]
  (transcriptMap : PreTranscript → Transcript) {μ_honest μ_simulator : MeasureTheory.Measure PreTranscript}
  (hμ : μ_honest = μ_simulator) :
  ZkStarks.deterministicHonestTranscriptMeasure transcriptMap μ_honest =
    ZkStarks.deterministicSimulatorTranscriptMeasure transcriptMap μ_simulator
```

```lean -show (name := lean_output_15_2)
#check ZkStarks.protocol2FRIViewProbabilityMeasure_eq_of_protocol2_inputs
```

```leanOutput lean_output_15_2
ZkStarks.protocol2FRIViewProbabilityMeasure_eq_of_protocol2_inputs {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ}
  [he : Fact (e > 0)] {H : Finset (ZMod p)} {hdeg : ℕ} {Q_D : Finset (ZMod p)} {m M : ℕ}
  {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat')
  (decomp : ZkStarks.Protocol2FRIDecomposition p e hdeg) (h_w_deg : ∀ (i : Fin M), (w_hat i).natDegree < H.card + hdeg)
  (h_w_deg' : ∀ (i : Fin M), (w_hat' i).natDegree < H.card + hdeg) (h_budget_pos : 2 ≤ H.card + hdeg)
  (h_qd_disjoint : ∀ (x : ↥Q_D) (j : Fin m), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (h_qd_witness_eval :
    ∀ (i : Fin M) (x : ↥Q_D),
      Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (w_hat i) =
        Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x)
          (w_hat' i)) :
  ZkStarks.protocol2FRIViewProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data) decomp =
    ZkStarks.protocol2FRIViewProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data') decomp
```

Lean context

```lean -show (name := lean_context_15_1)
#check ZkStarks.deterministicHonestTranscriptMeasure
```

```leanOutput lean_context_15_1
ZkStarks.deterministicHonestTranscriptMeasure.{u_1, u_2} {PreTranscript : Type u_1} {Transcript : Type u_2}
  [MeasurableSpace PreTranscript] [MeasurableSpace Transcript] (transcriptMap : PreTranscript → Transcript)
  (μ_honest : MeasureTheory.Measure PreTranscript) : MeasureTheory.Measure Transcript
```

```lean -show (name := lean_context_15_2)
#check ZkStarks.deterministicSimulatorTranscriptMeasure
```

```leanOutput lean_context_15_2
ZkStarks.deterministicSimulatorTranscriptMeasure.{u_1, u_2} {PreTranscript : Type u_1} {Transcript : Type u_2}
  [MeasurableSpace PreTranscript] [MeasurableSpace Transcript] (transcriptMap : PreTranscript → Transcript)
  (μ_simulator : MeasureTheory.Measure PreTranscript) : MeasureTheory.Measure Transcript
```

```lean -show (name := lean_context_15_3)
#check ZkStarks.protocol2FRIViewProbabilityMeasure
```

```leanOutput lean_context_15_3
ZkStarks.protocol2FRIViewProbabilityMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e))
  (decomp : ZkStarks.Protocol2FRIDecomposition p e hdeg) : MeasureTheory.Measure (ZkStarks.Protocol2FRIView p e Q_D)
```

:::
::::

# Lemma 2 affine batch space

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:decoupling:affine-batch-space`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`L_{\vec v_1,\ldots, \vec v_M, \vec r} =\left\{ h(X) \in F[X]^{\lt |H|+ h - 1} \: : \: h(X) \text{ satisfies \text{(\ref{e:batching})} at all } z\in Q_D \right\}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_16_1)
#check ZkStarks.MaskBatchTranscript
```

```leanOutput lean_output_16_1
ZkStarks.MaskBatchTranscript (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (Q_D : Finset (ZMod p)) : Type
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
#check ZkStarks.ExtensionMaskPolynomialSource
```

```leanOutput lean_context_16_1
ZkStarks.ExtensionMaskPolynomialSource (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (N : ℕ) : Type
```

```lean -show (name := lean_context_16_2)
#check ZkStarks.Protocol2BatchDifferenceCertificate
```

```leanOutput lean_context_16_2
ZkStarks.Protocol2BatchDifferenceCertificate {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat') : Type
```

```lean -show (name := lean_context_16_3)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure
```

```leanOutput lean_context_16_3
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  MeasureTheory.Measure (ZkStarks.MaskBatchTranscript p e Q_D)
```

:::
::::

# Theorem 4 (Toy IOP HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk`.

The honest experiment fixes witness and mask polynomials before independent verifier choices. Lemma 1 simulates the permitted openings. Lemma 2 proves equality of the coupled full-batch law with interpolating surrogates constructed by the simulator. Any probability-valued FRI continuation of that full batch has the same law. Concrete hash and FRI security are outside this model.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol prot:toy is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_17_1)
#check ZkStarks.theorem4_protocol1_toy_iop_hvzk
```

```leanOutput lean_output_17_1
ZkStarks.theorem4_protocol1_toy_iop_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} {Next : Type u_2} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
  [Countable Coins] [MeasurableSpace Next] (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin n_F → ↥(queries c).Q_F) (lambda : Coins → GaloisField p e)
  (coins : MeasureTheory.Measure Coins) [MeasureTheory.IsProbabilityMeasure coins] (hbudget : e * n_F + n_D ≤ h)
  (hsafe :
    ∀ (c : Coins) (x : ↥(queries c).Q_D) (j : Fin n_F), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ↑(points c j))
  (w : Fin M → Polynomial (ZMod p)) (hw : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.Protocol1Ideal.QueryView queries → MeasureTheory.ProbabilityMeasure Next) :
  ((ZkStarks.Protocol1Ideal.honestLaw queries points lambda coins w).bind fun v =>
      ↑(continuation (ZkStarks.Protocol1Ideal.project queries v))) =
    (ZkStarks.Protocol1Ideal.simulatorLaw queries points lambda coins).bind fun v =>
      ↑(continuation (ZkStarks.Protocol1Ideal.project queries v))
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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_17_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_17_2)
#check ZkStarks.Protocol1Ideal.QueryView
```

```leanOutput lean_context_17_2
ZkStarks.Protocol1Ideal.QueryView.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D) : Type u_1
```

```lean -show (name := lean_context_17_3)
#check ZkStarks.Protocol1Ideal.honestLaw
```

```leanOutput lean_context_17_3
ZkStarks.Protocol1Ideal.honestLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} [MeasurableSpace Coins] (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (points : (c : Coins) → Fin n_F → ↥(queries c).Q_F) (lambda : Coins → GaloisField p e)
  (coins : MeasureTheory.Measure Coins) (w : Fin M → Polynomial (ZMod p)) :
  MeasureTheory.Measure (ZkStarks.Protocol1Ideal.View queries)
```

```lean -show (name := lean_context_17_4)
#check ZkStarks.Protocol1Ideal.project
```

```leanOutput lean_context_17_4
ZkStarks.Protocol1Ideal.project.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D M : ℕ} {Coins : Type u_1} (queries : Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (v : ZkStarks.Protocol1Ideal.View queries) : ZkStarks.Protocol1Ideal.QueryView queries
```

:::
::::

# Zero-knowledge for a simple AIR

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

This is a section container. Protocol 3 and each formal equation or result have separate ledger entries.

:::
::::

# AIR masking budget

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:air:randomness:degree`, PDF Equation (3).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`2\cdot d\cdot\left(e \cdot n_F + n_D\right) + n_D \leq h \leq |H|,`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_19_1)
#check ZkStarks.airLayerTwoMaskingBudget
```

```leanOutput lean_output_19_1
ZkStarks.airLayerTwoMaskingBudget.{u_2} {p : ℕ} [Fact (Nat.Prime p)] {e M C : ℕ} {Ksplit : Type u_2} [Field Ksplit]
  [Algebra (ZMod p) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (n_F n_D : ℕ) : ℕ
```

```lean -show (name := lean_output_19_2)
#check ZkStarks.airLayerTwoMaskingBudget_le
```

```leanOutput lean_output_19_2
ZkStarks.airLayerTwoMaskingBudget_le.{u_2} {p : ℕ} [Fact (Nat.Prime p)] {e M C : ℕ} {Ksplit : Type u_2} [Field Ksplit]
  [Algebra (ZMod p) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (n_F n_D : ℕ) :
  2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ ZkStarks.airLayerTwoMaskingBudget air n_F n_D
```

Lean context

```lean -show (name := lean_context_19_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_19_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

:::
::::

# Protocol 3 (IOP for AIR using DEEP-ALI)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `prot:deep\_ali`.

Constraint polynomials, AIR satisfaction, the paper's selector/constraint degree rules, and the derived quotient identity are formalized in ZkStarks.Lemmas.AIRSatisfaction.

:::

::::claimComparison
:::paperColumn
Paper statement

Let $`\mathbb F_p`, $`H`, $`D`, and $`F` as above and let $`\hat w_1(X), \cdots \hat w_M(X) \in \mathbb F_p[X]^{\lt |H| + h}` be the randomized witness polynomials, satisfying the AIR constraints specified by $`s_i` and $`P_i`, $`i=1,\ldots, C` over $`H`. The verifier is given oracle access to $`[\hat w_i]`, i.e. the values $`\hat w_i(X)` over $`D`, for each $`i=1, \ldots, M`.

* The verifier challenges the prover with a random value $`\lambda\leftarrow F`, for which the prover computes $`q(X)\in F[X]^{\lt  d\cdot |H| + \mathsf (d+1)\cdot h}` such that

$$`\begin{aligned} \sum_{i=1}^{C} \lambda^{i-1}\cdot P_i\left({s_i}(X), {\hat w_1}(X), \cdots , {\hat w_M}(X) , {\hat w_1}(g \cdot X), \cdots , {\hat w_M}(g \cdot X)\right) \\ = Z_H(X)\cdot q(X). \end{aligned}`

It splits it into the unique polynomials $`q_j(X)\in F[X]^{\lt  \hat k}`, $`j=1,\ldots, d`, with $`\hat k = |H| + \ceil{\frac{d+1}{d}\cdot h}`, subject to

$$`q(X) = \sum_{j=1}^{d} X^{(j-1)} \cdot q_{j}(X^d),`

and provides the verifier oracle access to their values over $`D`.

* The verifier sends the prover random DEEP queries $`z_\text{j} \leftarrow F \setminus \left( \bar D \cup H \right)`, $`j=1,\ldots, n_F`, where $`\bar D := \{y\in F : y^d \in D \}`, on which the prover responds with evaluation claims

$$`(v_{i,j,1}, v_{i,j,2}) = \left(\hat w_i(z_j), \hat w_i(g \cdot z_j) \right),`

$`i=1,\ldots, M` and $`v_i = q_i(z_j^d)`, $`i =1,\ldots, d`, for each $`j`. Both prover and verifier then run batch FRI on the DEEP quotients corresponding to the evaluation claims, i.e. Protocol prot:batchFRI, with $`h` replaced by $`\ceil{(d+1)/d\cdot h}`, and using $`n_D` query rounds. The verifier accepts if Protocol prot:batchFRI passes and if the evaluation claims satisfy the overall identity `e:air:overall:constraint` at each $`X= z_j`, $`j=1,\ldots, n_F`.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_20_1)
#check ZkStarks.AIRQuotientWitness
```

```leanOutput lean_output_20_1
ZkStarks.AIRQuotientWitness.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (w : Fin M → Polynomial (ZMod p)) (challenges : ZkStarks.AIRChallenges K) : Type u_1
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
#check ZkStarks.AIRConstraintVar
```

```leanOutput lean_output_20_4
ZkStarks.AIRConstraintVar (M : ℕ) : Type
```

```lean -show (name := lean_output_20_5)
#check ZkStarks.AIRConstraintPoly
```

```leanOutput lean_output_20_5
ZkStarks.AIRConstraintPoly.{u_2} (K : Type u_2) [Field K] (M : ℕ) : Type u_2
```

```lean -show (name := lean_output_20_6)
#check ZkStarks.AIRDerivedQuotient
```

```leanOutput lean_output_20_6
ZkStarks.AIRDerivedQuotient.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (w : Fin M → Polynomial (ZMod p)) : Type u_1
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
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_20_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_20_2)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_20_2
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_20_3)
#check ZkStarks.AIRPaperFieldSetup
```

```leanOutput lean_context_20_3
ZkStarks.AIRPaperFieldSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ} (Ksplit : Type u_1)
  [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C)
  (D : Finset (ZMod p)) : Type u_1
```

```lean -show (name := lean_context_20_4)
#check ZkStarks.AIRPaperQuerySetSetup
```

```leanOutput lean_context_20_4
ZkStarks.AIRPaperQuerySetSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D) (Q_F : Finset (ZkStarks.AIRProtocolField p e))
  (Q_D : Finset (ZMod p)) (n_F n_D : ℕ) : Prop
```

:::
::::

# AIR overall constraint identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:air:overall:constraint`, PDF Equation (4).

The listed Lean declarations compile and formalize this paper item.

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
#check ZkStarks.AIRDerivedQuotient
```

```leanOutput lean_output_21_2
ZkStarks.AIRDerivedQuotient.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (w : Fin M → Polynomial (ZMod p)) : Type u_1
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
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_21_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_21_3)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_21_3
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_21_4)
#check ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_21_4
ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ} (e : ZkStarks.AIRConstraintEvaluator K M)
  (P : ZkStarks.AIRConstraintPoly K M) : Prop
```

:::
::::

# AIR quotient decomposition

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:quotient:decomposition`, PDF Equation (5).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`q(X) = \sum_{j=1}^{d} X^{(j-1)} \cdot q_{j}(X^d),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_22_1)
#check ZkStarks.AIRQuotientWitness
```

```leanOutput lean_output_22_1
ZkStarks.AIRQuotientWitness.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (w : Fin M → Polynomial (ZMod p)) (challenges : ZkStarks.AIRChallenges K) : Type u_1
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
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_22_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_22_2)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_22_2
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

:::
::::

# AIR quotient-component FFT recovery

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:air:quotientfftdecomposition`, PDF Equation (6).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`(q_1(z^d), \ldots, q_d(z^d)) = \textsf{FFT}(q(X)|_{z\cdot U}),`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_23_1)
#check ZkStarks.PrimitiveRootFFTCosetRecoveryInterface
```

```leanOutput lean_output_23_1
ZkStarks.PrimitiveRootFFTCosetRecoveryInterface.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_F : Finset K) : Type u_1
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
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_23_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_23_2)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_23_2
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

:::
::::

# Lemma 3 (Quotient components)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:air:evaluation`.

The concrete Qbar source uses the descended base-field envelope and the paper masking budget. Deterministic reconstruction gives joint witness and quotient opening independence. A residue-class split constructs semantic quotient witnesses from AIR satisfaction. The final honest-prover pushforward is a separate integration obligation.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that inequality `e:air:randomness:degree` holds. Then the joint distribution of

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
#check ZkStarks.airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
```

```leanOutput lean_output_24_2
ZkStarks.airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget.{u_2} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ}
  [Fact (e > 0)] {M C : ℕ} {Ksplit : Type u_2} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra.IsIntegral (ZMod p) Ksplit] [FiniteDimensional (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
  {Q_F_base : Finset (ZkStarks.AIRProtocolField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ}
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D)
  (querySetup : ZkStarks.AIRPaperQuerySetSetup Ksplit air H D g fieldSetup Q_F_base Q_D n_F n_D)
  (challenges : ZkStarks.AIRChallenges Ksplit) :
  ZkStarks.AIRLayerTwoImplementationOver Ksplit M air.reducedDegree (ZkStarks.liftedProtocolQueries Ksplit Q_F_base) Q_D
```

```lean -show (name := lean_output_24_3)
#check ZkStarks.airPaperLayerTwoReconstruction_recovers_honest_transcript
```

```leanOutput lean_output_24_3
ZkStarks.airPaperLayerTwoReconstruction_recovers_honest_transcript.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1}
  [Field K] [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C}
  {H : Finset (ZMod p)} {g : ZMod p} {Q_F : Finset K} {Q_D : Finset (ZMod p)} (challenges : ZkStarks.AIRChallenges K)
  (data : ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D) (w : Fin M → Polynomial (ZMod p))
  (qw : ZkStarks.AIRQuotientWitness air H g w challenges) :
  (ZkStarks.reconstructLayerTwoTranscriptFromQbar air H g challenges Q_F Q_D data fun y =>
      ZkStarks.witnessEvalAt w ↑y) =
    ZkStarks.layerTwoQueryTranscriptMap air H g w challenges qw Q_F Q_D
```

```lean -show (name := lean_output_24_4)
#check ZkStarks.AIRQuotientWitness.ofSatisfaction
```

```leanOutput lean_output_24_4
ZkStarks.AIRQuotientWitness.ofSatisfaction.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (h_d_pos : 0 < air.reducedDegree) :
  ZkStarks.AIRQuotientWitness air H g w challenges
```

Lean context

```lean -show (name := lean_context_24_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_24_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_24_2)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_24_2
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_24_3)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_24_3
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_24_4)
#check ZkStarks.AIRLayerTwoImplementationOver
```

```leanOutput lean_context_24_4
ZkStarks.AIRLayerTwoImplementationOver.{u_2} {p : ℕ} [Fact (Nat.Prime p)] (K : Type u_2) [Field K] (M d : ℕ)
  (Q_F : Finset K) (Q_D : Finset (ZMod p)) : Type u_2
```

:::
::::

# AIR query-root polynomial

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:air:query-root-polynomial`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} p(X) &= \prod_{w\in Q_1} (X^d - w^d) \cdot \prod_{x\in Q_2} (X^d - x) \cdot \prod_{x\in Q_3} (X - x), \end{aligned}`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_25_1)
#check ZkStarks.AIRLayerTwoCosetReconstructionData
```

```leanOutput lean_output_25_1
ZkStarks.AIRLayerTwoCosetReconstructionData.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (Q_F : Finset K) (Q_D : Finset (ZMod p)) : Type u_1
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
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_25_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_25_2)
#check ZkStarks.AIRPrimitiveRootFFTEnvironment
```

```leanOutput lean_context_25_2
ZkStarks.AIRPrimitiveRootFFTEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_F : Finset K) : Type u_1
```

```lean -show (name := lean_context_25_3)
#check ZkStarks.AIRFRIRootBaseEnvironment
```

```leanOutput lean_context_25_3
ZkStarks.AIRFRIRootBaseEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_D : Finset (ZMod p)) : Type u_1
```

```lean -show (name := lean_context_25_4)
#check ZkStarks.AIRLayerTwoQbarCompatibility
```

```leanOutput lean_context_25_4
ZkStarks.AIRLayerTwoQbarCompatibility.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (Q_F : Finset K) (Q_D : Finset (ZMod p)) (fft : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F)
  (friRoots : ZkStarks.AIRFRIRootBaseEnvironment air Q_D) : Type u_1
```

:::
::::

# AIR Qbar degree bound

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:air:qbar-degree-bound`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\deg v(X) = |\bar Q| \leq 2\cdot d\cdot (e\cdot n_F + n_D) + n_D \leq h`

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
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_26_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_26_2)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_26_2
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_26_3)
#check ZkStarks.baseFieldEnvelopePolynomial
```

```leanOutput lean_context_26_3
ZkStarks.baseFieldEnvelopePolynomial {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p) (d_air : ℕ)
  (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Polynomial (ZMod p)
```

:::
::::

# AIR Qbar randomizer kernel

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:air:qbar-randomizer-kernel`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`v_H(X) \cdot \mathbb F_p[X]^{\lt  h} \:\cap\: \ker E = v_H(X)\cdot v(X) \cdot \mathbb F_p[X]^{\lt  h - |\bar Q|},`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_27_1)
#check ZkStarks.qbarMinpolyProduct
```

```leanOutput lean_output_27_1
ZkStarks.qbarMinpolyProduct.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  (Qbar : Finset K) : Polynomial (ZMod p)
```

```lean -show (name := lean_output_27_2)
#check ZkStarks.qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero
```

```leanOutput lean_output_27_2
ZkStarks.qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1}
  [Field K] [Algebra (ZMod p) K] [Algebra.IsIntegral (ZMod p) K] {H : Finset (ZMod p)} {Qbar : Finset K}
  (h_nonzero : ∀ (z : ↥Qbar), Polynomial.eval₂ (algebraMap (ZMod p) K) (↑z) (ZkStarks.vanishingPoly H) ≠ 0) :
  IsCoprime (ZkStarks.qbarMinpolyProduct Qbar) (ZkStarks.vanishingPoly H)
```

```lean -show (name := lean_output_27_3)
#check ZkStarks.QbarVanishingInverseCertificate
```

```leanOutput lean_output_27_3
ZkStarks.QbarVanishingInverseCertificate.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [Algebra (ZMod p) K] (H : Finset (ZMod p)) (Qbar : Finset K) (h : ℕ) : Type
```

Lean context

```lean -show (name := lean_context_27_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_27_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

:::
::::

# AIR Qbar evaluation image

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:air:qbar-evaluation-image`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`E\left(v_H(X) \cdot \mathbb F_p[X]^{\lt  h}\right) = E\left(\mathbb F_p[X]^{\lt  |H| + h}\right) = E\left(\mathbb F_p[X]\right)`

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_28_1)
#check ZkStarks.QbarPointwiseDegreeReduction
```

```leanOutput lean_output_28_1
ZkStarks.QbarPointwiseDegreeReduction.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  (Qbar : Finset K) (h : ℕ) : Prop
```

```lean -show (name := lean_output_28_2)
#check ZkStarks.airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
```

```leanOutput lean_output_28_2
ZkStarks.airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget.{u_2} {p : ℕ} [Fact (Nat.Prime p)]
  {e : ℕ} [Fact (e > 0)] {M C : ℕ} {Ksplit : Type u_2} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra.IsIntegral (ZMod p) Ksplit] [FiniteDimensional (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
  {Q_F_base : Finset (ZkStarks.AIRProtocolField p e)} {Q_D : Finset (ZMod p)} {n_F n_D : ℕ}
  {h_d_pos : 0 < air.reducedDegree} {ζ : Ksplit} {rootBase : ZMod p → Ksplit}
  (env : ZkStarks.AIRLayerTwoSplittingFieldEnvironment M C Ksplit air H g Q_F_base Q_D n_F n_D h_d_pos)
  [MeasurableSpace (Fin M → ZkStarks.Prob.PolynomialsDegreeLt p (ZkStarks.airLayerTwoMaskingBudget air n_F n_D))]
  [DiscreteMeasurableSpace
      (Fin M → ZkStarks.Prob.PolynomialsDegreeLt p (ZkStarks.airLayerTwoMaskingBudget air n_F n_D))]
  [MeasurableSpace (↥env.toCosetReconstructionData.Qbar → ZkStarks.WitnessValueVector Ksplit M)]
  (h_nF : Q_F_base.card ≤ n_F) (h_nD : Q_D.card ≤ n_D)
  (h_QF_subset : Q_F_base ⊆ ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g ζ)
  (h_QD_subset : Q_D ⊆ ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g ζ rootBase) :
  ZkStarks.AIRQbarWitnessMeasureInterface env.toCosetReconstructionData
```

Lean context

```lean -show (name := lean_context_28_1)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_28_1
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_28_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_28_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_28_3)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_28_3
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_28_4)
#check ZkStarks.AIRQbarWitnessMeasureInterface
```

```leanOutput lean_context_28_4
ZkStarks.AIRQbarWitnessMeasureInterface.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)} {g : ZMod p}
  {Q_F : Finset K} {Q_D : Finset (ZMod p)} (data : ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D)
  [MeasurableSpace (↥data.Qbar → ZkStarks.WitnessValueVector K M)] : Type u_1
```

:::
::::

# Remark after Lemma 3 (simulating query roots)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `rem:air:zk`.

The reconstruction data and splitting-field environment construct the query roots used by the simulator.

:::

::::claimComparison
:::paperColumn
Paper statement

The usage of splitting fields in the proof of Lemma lem:air:evaluation raises another interesting aspect, namely the running time for simulating the distribution of the queried values. This can be efficiently done by means of the evaluation map $`E` over $`\bar Q`, but for that one has to explicitly construct the set of roots $`\bar Q`. The splitting field $`K` of $`v_D(X^d)` can be generated in probabilistic polynomial time:

* Construct a cyclotomic extension $`K'` of $`F`, which contains all $`(d\cdot |D|)`-th roots of unity. For this, determine the extension degree $`n = [K':F]` as the smallest $`n`, $`1\leq n\leq d`, so that $`d\cdot |D|` divides $`|F|^n - 1`, and sample a monic random polynomial of degree $`n`, and check it on irreducibility using Rabin's test. (By the Moreau necklace counting function, the probability of a random polynomial being irreducible is $`\gt  1 - 1/|F|^{1/2}`.)

* Build an extension $`K` of $`K'` which contains a $`d`-root of any $`a\in D`. For this factorize $`X^d - a` into irreducibles, choose the one of lowest degree for defining $`K'`. To obtain all roots from $`\bar Q = Q_1\cup Q_2 \cup Q_D`, determine the subgroup $`U` of all $`(d\cdot |D|)`-th roots of unity in $`K`. (This is done in probabilistic polynomial time.) Compute the complete preimage of $`D` under the $`d`-th power map by multiplying the defining element of $`K/K'` with all elements of $`U`. The requested evaluation set $`Q_1` for each out-of-domain query is computed by means of $`U`. With the preimage of $`D`, the requested evaluation set $`Q_2` is easily derived, and we are finished. All of the above steps run in probabilistic polynomial time, with respect to the size of the AIR and the security parameter.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_29_1)
#check ZkStarks.AIRLayerTwoCosetReconstructionData.ofEnvironments
```

```leanOutput lean_output_29_1
ZkStarks.AIRLayerTwoCosetReconstructionData.ofEnvironments.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (Q_F : Finset K) (Q_D : Finset (ZMod p)) (fftEnv : ZkStarks.AIRPrimitiveRootFFTEnvironment air Q_F)
  (friRoots : ZkStarks.AIRFRIRootBaseEnvironment air Q_D)
  (qbarCompat : ZkStarks.AIRLayerTwoQbarCompatibility air H g Q_F Q_D fftEnv.toFFTInterface friRoots) :
  ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D
```

```lean -show (name := lean_output_29_2)
#check ZkStarks.AIRLayerTwoSplittingFieldEnvironment
```

```leanOutput lean_output_29_2
ZkStarks.AIRLayerTwoSplittingFieldEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (M C : ℕ)
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H : Finset (ZMod p)) (g : ZMod p)
  (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) (n_F n_D : ℕ)
  (h_d_pos : 0 < air.reducedDegree) : Type u_1
```

Lean context

```lean -show (name := lean_context_29_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_29_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_29_2)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_29_2
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_29_3)
#check ZkStarks.AIRPrimitiveRootFFTEnvironment
```

```leanOutput lean_context_29_3
ZkStarks.AIRPrimitiveRootFFTEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_F : Finset K) : Type u_1
```

```lean -show (name := lean_context_29_4)
#check ZkStarks.AIRFRIRootBaseEnvironment
```

```leanOutput lean_context_29_4
ZkStarks.AIRFRIRootBaseEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_D : Finset (ZMod p)) : Type u_1
```

:::
::::

# Theorem 6 (AIR DEEP-ALI HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:air`.

The honest source computes the randomized AIR quotient and FFT components before later queries. Qbar reconstruction proves the opening law. Lemma 2 compares the full batch, including witness claims at `z` and `g*z` and component claims at `z^d`, with simulator interpolants. A probability-valued continuation receives that batch. The model excludes concrete commitment security and FRI soundness.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol prot:deep\_ali is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_30_1)
#check ZkStarks.theorem6_protocol3_hvzk
```

```leanOutput lean_output_30_1
ZkStarks.theorem6_protocol3_hvzk.{u_1, u_2, u_3} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H D : Finset (ZMod p)}
  {h M C n_F n_D : ℕ} {K : Type u_1} {Coins : Type u_2} {Next : Type u_3} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
  [Algebra (GaloisField p e) K] [IsScalarTower (ZMod p) (GaloisField p e) K] [MeasurableSpace Coins]
  [DiscreteMeasurableSpace Coins] [Countable Coins] [MeasurableSpace Next]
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
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  [MeasureTheory.IsProbabilityMeasure early] (coins : GaloisField p e → MeasureTheory.Measure Coins)
  (hcoins : ∀ (a : GaloisField p e), MeasureTheory.IsProbabilityMeasure (coins a))
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(QD a c)) (j : ZkStarks.AIRBatch.Claim M air.reducedDegree n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) air.reducedDegree
          (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.FFTIdeal.View air QF QD → MeasureTheory.ProbabilityMeasure Next) :
  ((ZkStarks.FFTIdeal.honestLaw air g QF QD P fs hH htied points lambda early coins w hw).bind fun v =>
      ↑(continuation v)) =
    (ZkStarks.FFTIdeal.simulatorLaw air g QF QD P fs qs hbudget points lambda early coins).bind fun v =>
      ↑(continuation v)
```

Lean context

```lean -show (name := lean_context_30_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_30_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_30_2)
#check ZkStarks.AIRPaperFieldSetup
```

```leanOutput lean_context_30_2
ZkStarks.AIRPaperFieldSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ} (Ksplit : Type u_1)
  [Field Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] (air : ZkStarks.AIRConstraintSystem p Ksplit M C)
  (D : Finset (ZMod p)) : Type u_1
```

```lean -show (name := lean_context_30_3)
#check ZkStarks.AIRPaperQuerySetSetup
```

```leanOutput lean_context_30_3
ZkStarks.AIRPaperQuerySetSetup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C : ℕ}
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (fieldSetup : ZkStarks.AIRPaperFieldSetup Ksplit air D) (Q_F : Finset (ZkStarks.AIRProtocolField p e))
  (Q_D : Finset (ZMod p)) (n_F n_D : ℕ) : Prop
```

```lean -show (name := lean_context_30_4)
#check ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_30_4
ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ} (e : ZkStarks.AIRConstraintEvaluator K M)
  (P : ZkStarks.AIRConstraintPoly K M) : Prop
```

:::
::::

# Other types of quotient decompositions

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

This is a section container. The canonical and Lagrange formulas and theorems have separate ledger entries.

:::
::::

# Canonical quotient decomposition

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:quotient:canonical`, PDF Equation (8).

The listed Lean declarations compile and formalize this paper item.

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

# Canonical randomized decomposition identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:zk:quotient:canonical`, PDF Equation (8) after randomization.

The listed Lean declarations compile and formalize this paper item.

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

# Canonical randomized quotient components

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `eq:canonical:randomized-quotients`.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} \hat q_1(X) & = q_1(X) + X^{\hat k} \cdot t_1(X), \\ \hat q_2(X) & = q_2(X) + X^{\hat k} \cdot t_2(X) - t_1(X), \\\vdots&\\ \hat q_{d-1}(X) & = q_{d-1}(X) + X^{\hat k} \cdot t_{d-1}(X) - t_{d - 2}(X), \\\intertext{ and eventually } \hat q_{d}(X) & = q_{d}(X) - t_{d - 1}(X) \end{aligned}`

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

# Canonical quotient-randomizer bound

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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_35_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_35_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_35_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_35_3)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_35_3
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_35_4)
#check ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_35_4
ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ} (e : ZkStarks.AIRConstraintEvaluator K M)
  (P : ZkStarks.AIRConstraintPoly K M) : Prop
```

:::
::::

# Canonical witness-randomizer bound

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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_36_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_36_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_36_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_36_3)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_36_3
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_36_4)
#check ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_36_4
ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ} (e : ZkStarks.AIRConstraintEvaluator K M)
  (P : ZkStarks.AIRConstraintPoly K M) : Prop
```

:::
::::

# Lemma 4 (Canonical decomposition evaluation)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:canonicaldecomposition:evaluation`.

The joint opening measure follows from AIR satisfaction and the two masking budgets. `theorem7\_canonical\_opening\_hvzk` states that it equals one simulator measure for every valid witness.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations `e:canonical:degfreedom:quotient` and `e:canonical:degfreedom:witness` hold. Then the joint distribution of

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
  ZkStarks.PerfectHVZKAt (ZkStarks.canonicalAIRHonestOpeningMeasure air g hH qs challenges constraintPoly h_tied k n hp)
    (ZkStarks.canonicalAIRSimulatorTranscript air g qs challenges k n hp)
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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_37_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_37_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_37_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_37_3)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_37_3
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_37_4)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_37_4
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

:::
::::

# Theorem 7 (Canonical decomposition HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:canonical`.

The honest source fixes witness oracles before the AIR challenge and computes its quotient blocks before later queries. A shared full polynomial family supplies openings and batching. Ceiling division gives the actual degree budget. The simulator constructs surrogates, and Lemma 2 equates the entire masked batch law before an abstract FRI continuation. Both source laws are normalized. Concrete hash and FRI security are outside this model.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol prot:deep\_ali, with quotient decomposition e:zk:quotient:canonical instead of e:quotient:decomposition, is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_38_1)
#check ZkStarks.theorem7_canonical_hvzk
```

```leanOutput lean_output_38_1
ZkStarks.theorem7_canonical_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} {Next : Type u_2} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
  [Countable Coins] [MeasurableSpace Next] (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (g : ZMod p)
  (hg : g ≠ 0) (hH : Finset.image (fun x => g * x) H = H)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_reduced : air.reducedDegree = n + 1)
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ air.reducedDegree + 1)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  [MeasureTheory.IsProbabilityMeasure early] (coins : GaloisField p e → MeasureTheory.Measure Coins)
  (hcoins : ∀ (a : GaloisField p e), MeasureTheory.IsProbabilityMeasure (coins a)) (hbudget : 2 * (e * n_F + n_D) ≤ h)
  (hpbudget : n_F + n_D ≤ hp)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.CanonicalIdeal.QueryView queries → MeasureTheory.ProbabilityMeasure Next) :
  ((ZkStarks.CanonicalIdeal.honestLaw g queries air hH constraintPoly h_tied points lambda early coins w hw hp).bind
      fun v => ↑(continuation (ZkStarks.CanonicalIdeal.project g queries v))) =
    (ZkStarks.CanonicalIdeal.simulatorLaw g queries air points lambda early coins hp).bind fun v =>
      ↑(continuation (ZkStarks.CanonicalIdeal.project g queries v))
```

```lean -show (name := lean_output_38_2)
#check ZkStarks.CanonicalIdeal.honestLaw_isProbabilityMeasure
```

```leanOutput lean_output_38_2
ZkStarks.CanonicalIdeal.honestLaw_isProbabilityMeasure.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} [MeasurableSpace Coins]
  [DiscreteMeasurableSpace Coins] (g : ZMod p) (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C) (hH : Finset.image (fun x => g * x) H = H)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  [MeasureTheory.IsProbabilityMeasure early] (coins : GaloisField p e → MeasureTheory.Measure Coins)
  (hcoins : ∀ (a : GaloisField p e), MeasureTheory.IsProbabilityMeasure (coins a)) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) :
  MeasureTheory.IsProbabilityMeasure
    (ZkStarks.CanonicalIdeal.honestLaw g queries air hH constraintPoly h_tied points lambda early coins w hw hp)
```

```lean -show (name := lean_output_38_3)
#check ZkStarks.CanonicalIdeal.simulatorLaw_isProbabilityMeasure
```

```leanOutput lean_output_38_3
ZkStarks.CanonicalIdeal.simulatorLaw_isProbabilityMeasure.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} [MeasurableSpace Coins]
  [DiscreteMeasurableSpace Coins] (g : ZMod p) (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  [MeasureTheory.IsProbabilityMeasure early] (coins : GaloisField p e → MeasureTheory.Measure Coins)
  (hcoins : ∀ (a : GaloisField p e), MeasureTheory.IsProbabilityMeasure (coins a)) :
  MeasureTheory.IsProbabilityMeasure (ZkStarks.CanonicalIdeal.simulatorLaw g queries air points lambda early coins hp)
```

```lean -show (name := lean_output_38_4)
#check ZkStarks.CanonicalIdeal.polynomials_degree
```

```leanOutput lean_output_38_4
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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_38_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_38_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_38_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_38_3)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_38_3
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_38_4)
#check ZkStarks.AIRConstraintEvaluatorTied
```

```leanOutput lean_context_38_4
ZkStarks.AIRConstraintEvaluatorTied.{u_1} {K : Type u_1} [Field K] {M : ℕ} (e : ZkStarks.AIRConstraintEvaluator K M)
  (P : ZkStarks.AIRConstraintPoly K M) : Prop
```

:::
::::

# Lagrange quotient decomposition

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:Lagrange:decomposition`, PDF Equation (11).

The listed Lean declarations compile and formalize this paper item.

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

# Lagrange selector formula

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:Lagrange:selector`, PDF Equation (12).

The listed Lean declarations compile and formalize this paper item.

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
#check ZkStarks.LagrangeCosetGeometry
```

```leanOutput lean_output_40_2
ZkStarks.LagrangeCosetGeometry.{u_1} (F : Type u_1) [Field F] (n : ℕ) : Type u_1
```

:::
::::

# Lagrange randomized quotient components

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:zk:quotients:lagrange`, PDF Equation (13).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} \hat q_i(X) &= q_i(X) + v_{H_i}(X) \cdot t_i(X) \in F[X]^{\lt  |H| + h_p}, \\\intertext{ with $t_i(X)\leftarrow F[X]^{\lt  h_p}$ and $h_p$ as specified below, and } \hat q_d(X) &= q_d(X) - v_{H_d}(X) \cdot \sum_{k=1}^{d-1} c_d^{-1}\cdot c_i\cdot t_i(X), \end{aligned}`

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

# Lagrange randomized decomposition identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:zk:quotient:lagrange`, PDF Equation (15).

The listed Lean declarations compile and formalize this paper item.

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

# Lagrange quotient-randomizer bound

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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_43_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_43_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_43_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_43_3)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_43_3
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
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

# Lagrange witness-randomizer bound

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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_44_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_44_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_44_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_44_3)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_44_3
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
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

# Lemma 5 (Lagrange decomposition evaluation)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `lem:lagrange:decomposition:evaluation`.

The honest prover derives its quotient from the full randomized witness and constructs its Lagrange components. Cross-family masking hides individual component values conditional on their weighted total. The proof uses both masking budgets and avoidance of every decomposition coset.

:::

::::claimComparison
:::paperColumn
Paper statement

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations `e:lagrange:degfreedom:quotient` and `e:lagrange:degfreedom:witness` hold. Then the joint distribution of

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
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_45_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_45_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_45_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_45_3)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_45_3
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_45_4)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_45_4
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

:::
::::

# Theorem 8 (Lagrange decomposition HVZK)

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `thm:zk:lagrange`.

The honest experiment fixes witnesses before the AIR challenge and quotient oracles before later queries. Openings and batching use the same full polynomial source. The simulator constructs surrogates, and Lemma 2 equates the entire masked batch law. A probability-valued FRI continuation receives that batch and permitted openings. The source laws are normalized; concrete hash and FRI security are outside this model.

:::

::::claimComparison
:::paperColumn
Paper statement

The IOP from Protocol prot:deep\_ali, with quotient decomposition e:zk:quotient:lagrange instead of e:quotient:decomposition, is perfect honest-verifier zero-knowledge.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_46_1)
#check ZkStarks.theorem8_lagrange_hvzk
```

```leanOutput lean_output_46_1
ZkStarks.theorem8_lagrange_hvzk.{u_1, u_2} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} {Next : Type u_2} [MeasurableSpace Coins] [DiscreteMeasurableSpace Coins]
  [Countable Coins] [MeasurableSpace Next] (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n)
  (hcard : ∀ (i : Fin (n + 1)), (G.cosets i).card = H.card) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (g : ZMod p) (hg : g ≠ 0) (hH : Finset.image (fun x => g * x) H = H)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (h_reduced : air.reducedDegree = n + 1)
  (h_rules : ∀ (i : Fin C), MvPolynomial.totalDegree (constraintPoly i) ≤ air.reducedDegree + 1)
  (h_sel : ∀ (i : Fin C), (air.selector i).natDegree ≤ H.card - 1) (hpos : 1 ≤ h)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  [MeasureTheory.IsProbabilityMeasure early] (coins : GaloisField p e → MeasureTheory.Measure Coins)
  (hcoins : ∀ (a : GaloisField p e), MeasureTheory.IsProbabilityMeasure (coins a)) (hbudget : 2 * (e * n_F + n_D) ≤ h)
  (hpbudget : n_F + n_D ≤ hp)
  (hsafe :
    ∀ (a : GaloisField p e) (c : Coins) (i : Fin (n + 1)),
      ∀ z ∈ ZkStarks.toyWitnessQuerySet (queries a c), z ∉ G.cosets i)
  (hdeep :
    ∀ (a : GaloisField p e) (c : Coins) (x : ↥(queries a c).Q_D) (j : ZkStarks.AIRBatch.Claim M (n + 1) n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠
        ZkStarks.AIRBatch.point ((algebraMap (ZMod p) (GaloisField p e)) g) 1 (fun j => ↑((points a c) j)) j)
  (w : Fin M → Polynomial (ZMod p)) (hw : ZkStarks.airTraceSatisfiesOnH air g w H)
  (hwdegree : ∀ (i : Fin M), (w i).degree < ↑H.card)
  (continuation : ZkStarks.LagrangeIdeal.FullQueryView queries → MeasureTheory.ProbabilityMeasure Next) :
  ((ZkStarks.LagrangeIdeal.fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw
          hp).bind
      fun v => ↑(continuation (ZkStarks.LagrangeIdeal.fullProject g queries v))) =
    (ZkStarks.LagrangeIdeal.fullSimulatorLaw g queries G air points lambda early coins hp).bind fun v =>
      ↑(continuation (ZkStarks.LagrangeIdeal.fullProject g queries v))
```

```lean -show (name := lean_output_46_2)
#check ZkStarks.LagrangeIdeal.fullHonestLaw_isProbabilityMeasure
```

```leanOutput lean_output_46_2
ZkStarks.LagrangeIdeal.fullHonestLaw_isProbabilityMeasure.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} [MeasurableSpace Coins]
  [DiscreteMeasurableSpace Coins] (g : ZMod p) (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (hH : Finset.image (fun x => g * x) H = H) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  [MeasureTheory.IsProbabilityMeasure early] (coins : GaloisField p e → MeasureTheory.Measure Coins)
  (hcoins : ∀ (a : GaloisField p e), MeasureTheory.IsProbabilityMeasure (coins a)) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) :
  MeasureTheory.IsProbabilityMeasure
    (ZkStarks.LagrangeIdeal.fullHonestLaw g queries G air hH constraintPoly h_tied points lambda early coins w hw hp)
```

```lean -show (name := lean_output_46_3)
#check ZkStarks.LagrangeIdeal.fullSimulatorLaw_isProbabilityMeasure
```

```leanOutput lean_output_46_3
ZkStarks.LagrangeIdeal.fullSimulatorLaw_isProbabilityMeasure.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)]
  {H : Finset (ZMod p)} {h hp M C n n_F n_D : ℕ} {Coins : Type u_1} [MeasurableSpace Coins]
  [DiscreteMeasurableSpace Coins] (g : ZMod p) (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  [MeasureTheory.IsProbabilityMeasure early] (coins : GaloisField p e → MeasureTheory.Measure Coins)
  (hcoins : ∀ (a : GaloisField p e), MeasureTheory.IsProbabilityMeasure (coins a)) :
  MeasureTheory.IsProbabilityMeasure
    (ZkStarks.LagrangeIdeal.fullSimulatorLaw g queries G air points lambda early coins hp)
```

Lean context

```lean -show (name := lean_context_46_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_46_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_46_2)
#check ZkStarks.LagrangeCosetGeometry
```

```leanOutput lean_context_46_2
ZkStarks.LagrangeCosetGeometry.{u_1} (F : Type u_1) [Field F] (n : ℕ) : Type u_1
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
  {h M C n n_F n_D : ℕ} {Coins : Type u_1} [MeasurableSpace Coins] (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (hH : Finset.image (fun x => g * x) H = H) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly (GaloisField p e) M)
  (h_tied : ∀ (i : Fin C), ZkStarks.AIRConstraintEvaluatorTied (air.constraint i) (constraintPoly i))
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  (coins : GaloisField p e → MeasureTheory.Measure Coins) (w : Fin M → Polynomial (ZMod p))
  (hw : ZkStarks.airTraceSatisfiesOnH air g w H) (hp : ℕ) :
  MeasureTheory.Measure (ZkStarks.LagrangeIdeal.FullView g queries)
```

```lean -show (name := lean_context_46_5)
#check ZkStarks.LagrangeIdeal.fullSimulatorLaw
```

```leanOutput lean_context_46_5
ZkStarks.LagrangeIdeal.fullSimulatorLaw.{u_1} {p e : ℕ} [Fact (Nat.Prime p)] [Fact (e > 0)] {H : Finset (ZMod p)}
  {h M C n n_F n_D : ℕ} {Coins : Type u_1} [MeasurableSpace Coins] (g : ZMod p)
  (queries : GaloisField p e → Coins → ZkStarks.QuerySet' p e H h n_F n_D)
  (G : ZkStarks.LagrangeCosetGeometry (GaloisField p e) n) (air : ZkStarks.AIRConstraintSystem p (GaloisField p e) M C)
  (points : (a : GaloisField p e) → (c : Coins) → Fin n_F ≃ ↥(queries a c).Q_F)
  (lambda : GaloisField p e → Coins → GaloisField p e) (early : MeasureTheory.Measure (GaloisField p e))
  (coins : GaloisField p e → MeasureTheory.Measure Coins) (hp : ℕ) :
  MeasureTheory.Measure (ZkStarks.LagrangeIdeal.FullView g queries)
```

:::
::::

# Practical considerations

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

Section 5 gives implementation and cost analysis. It does not state a formal zero-knowledge theorem.

:::
::::

# Section 5 commitment and hashing claim

:::claimMeta
Coverage status is `documented`.

The paper location is PDF Section 5, page 17, first two paragraphs.

This is an implementation-cost claim about FRI commitments and wide traces. The repository does not model commitment cost.

:::

::::claimComparison
:::paperColumn
Paper statement

The source is identified by the paper locator above.

:::

:::leanColumn
Lean coverage

This is an implementation-cost claim about FRI commitments and wide traces. The repository does not model commitment cost.

:::
::::

# Section 5 arithmetic cost estimates

:::claimMeta
Coverage status is `documented`.

The paper location is PDF Section 5, pages 17 to 18.

The FFT and arithmetic ratios are asymptotic estimates, not proof claims used by the Lean zero-knowledge results.

:::

::::claimComparison
:::paperColumn
Paper statement

The source is identified by the paper locator above.

:::

:::leanColumn
Lean coverage

The FFT and arithmetic ratios are asymptotic estimates, not proof claims used by the Lean zero-knowledge results.

:::
::::

# Appendix A permutation arguments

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

This section container includes formal constraint rows and separate documented statistical-ZK guidance.

:::
::::

# Permutation grand-product identity

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:grand:product`, PDF Equation (18).

The listed Lean declarations compile and formalize this paper item.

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

# Running-product initial constraint

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:running:product:initial:constraint`, PDF Equation (19).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} (Z(x) - 1) \cdot L_1(x) &= 0, \\ Z(g\cdot x)\cdot (\alpha - w_2(x)) &= Z(x)\cdot (\alpha - w_1(x)), \end{aligned}`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_52_1)
#check ZkStarks.runningProductInitialConstraint
```

```leanOutput lean_output_52_1
ZkStarks.runningProductInitialConstraint.{u_1} {F : Type u_1} [Field F] (L₁ Z : F) : Prop
```

:::
::::

# Running-product incremental constraint

:::claimMeta
Coverage status is `checked`.

The paper location is LaTeX label `e:running:product:incremental:constraint`, PDF Equation (20).

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

$$`\begin{aligned} (Z(x) - 1) \cdot L_1(x) &= 0, \\ Z(g\cdot x)\cdot (\alpha - w_2(x)) &= Z(x)\cdot (\alpha - w_1(x)), \end{aligned}`

:::

:::leanColumn
Lean declaration

```lean -show (name := lean_output_53_1)
#check ZkStarks.runningProductIncrementalConstraint
```

```leanOutput lean_output_53_1
ZkStarks.runningProductIncrementalConstraint.{u_1} {F : Type u_1} [Field F] (alpha w₁ w₂ Z Znext : F) : Prop
```

:::
::::

# Original running-product critical-point failures

:::claimMeta
Coverage status is `checked`.

The paper location is PDF Appendix A, pages 20 to 21, critical-point discussion.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

The source is identified by the paper locator above.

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

# Muted complete running-product constraint

:::claimMeta
Coverage status is `checked`.

The paper location is PDF Appendix A, page 21, weakened complete constraint.

The listed Lean declarations compile and formalize this paper item.

:::

::::claimComparison
:::paperColumn
Paper statement

The source is identified by the paper locator above.

:::

:::leanColumn
Lean declarations

```lean -show (name := lean_output_55_1)
#check ZkStarks.mutedRunningProductIncrementalConstraint
```

```leanOutput lean_output_55_1
ZkStarks.mutedRunningProductIncrementalConstraint.{u_1} {F : Type u_1} [Field F] (alpha w₁ w₂ Z Znext : F) : Prop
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

# Fractional-decomposition statistical-ZK guidance

:::claimMeta
Coverage status is `documented`.

The paper location is PDF Appendix A, final paragraph on page 21.

This is a recommendation about an engineering tradeoff and does not state a precise theorem.

:::

::::claimComparison
:::paperColumn
Paper statement

The source is identified by the paper locator above.

:::

:::leanColumn
Lean coverage

This is a recommendation about an engineering tradeoff and does not state a precise theorem.

:::
::::
