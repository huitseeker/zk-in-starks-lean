import VersoManual
import ZkStarks

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.deepTerms true
set_option linter.tacticAnalysis false
set_option linter.tacticAnalysis.introMerge false
set_option linter.tacticAnalysis.rwMerge false
set_option linter.tacticAnalysis.mergeWithGrind false
set_option linter.tacticAnalysis.terminalToGrind false
set_option linter.tacticAnalysis.omegaToCutsat false
set_option linter.tacticAnalysis.regressions.linarithToGrind false
set_option linter.tacticAnalysis.regressions.omegaToCutsat false
set_option linter.tacticAnalysis.regressions.ringToGrind false
set_option linter.style.longLine false

#doc (Manual) "Literate Paper" =>

Each section places a span-selected paper fragment next to the current
Lean statement or definition signature for the declarations that back it.
Generated context blocks unfold selected Lean names that those signatures
mention but the paper alignment does not display as top-level statements.

The current ledger has `26` entries, with
`23` coherent paper-to-Lean spans and
`3` paper-only spans.

# 1. Protocol 1 (Toy IOP using FRI)

Paper statement:

Let $`F` be an extension field of $`\mathbb F_p`, of degree $`e = [F:\mathbb F_p]`, and take $`h\leq |H|` satisfying

$$`e\cdot n_F + n_D \leq h,`

where $`n_F, n_D\geq 1` are the number of DEEP queries and FRI queries, respectively, as used below. The oracles are the values of the respective polynomials over $`D`.

* Given polynomials $`w_1(X),\ldots, w_M(X)\in \mathbb F_p[X]^{\lt |H|}`, the prover samples $`r_i(X)\leftarrow \mathbb F_p[X]^{\lt  h}`, $`i=1,\ldots, M`, and sends the oracles for

$$`\hat w_i(X) = w_i(X) + v_H(X) \cdot r_i(X),`

$`i= 1, \ldots, M`, to the verifier.

* The verifier samples $`n_F\geq 1` queries $`z_1, \ldots z_{n_F}\leftarrow F\setminus (D\cup H)` and sends them to prover, which responds with the values

$$`\vec v_{i,F} = \hat w_i(z)|_{z\in Q_F} \in F^{Q_F}`

for every $`i=1, \ldots, M`, where $`Q_F = \{z_1,\ldots, z_{n_F}\}`. Then, both prover run Protocol prot:batchFRI with $`n_D` query rounds on the DEEP quotients of $`\hat w_1(X), \ldots, \hat w_M(X)` with respect to the claims $`\vec v_{i,F}`.

Lean statements:

```lean -show (name := lean_output_1_1)
#check ZkStarks.honestTranscriptMeasure
```

```leanOutput lean_output_1_1
ZkStarks.honestTranscriptMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (w : Fin M → Polynomial (ZMod p))
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)] :
  MeasureTheory.Measure (ZkStarks.ProtocolTranscript p e M qs.Q_F)
```

```lean -show (name := lean_output_1_2)
#check ZkStarks.simulatorTranscriptMeasure
```

```leanOutput lean_output_1_2
ZkStarks.simulatorTranscriptMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)] :
  MeasureTheory.Measure (ZkStarks.ProtocolTranscript p e M qs.Q_F)
```

```lean -show (name := lean_output_1_3)
#check ZkStarks.ToyFullWitnessProtocolZK
```

```leanOutput lean_output_1_3
ZkStarks.ToyFullWitnessProtocolZK {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) : Prop
```

Lean context:

```lean -show (name := lean_context_1_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_1_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_1_2)
#check ZkStarks.ProtocolTranscript
```

```leanOutput lean_context_1_2
ZkStarks.ProtocolTranscript (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (M : ℕ)
  (Q_F : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_1_3)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_1_3
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_1_4)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_1_4
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

# 2. Protocol 1 randomized witness formula

Comparison note:

Support row for statement comparison: this is the paper formula for the randomized witness evaluations used by Lemma 1.

Paper statement:

$$`\hat w_i(X) = w_i(X) + v_H(X) \cdot r_i(X),`

Lean statements:

```lean -show (name := lean_output_2_1)
#check ZkStarks.Prob.randomizedWitnessEval
```

```leanOutput lean_output_2_1
ZkStarks.Prob.randomizedWitnessEval {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (w r : Polynomial (ZMod p)) (q : GaloisField p e) : GaloisField p e
```

```lean -show (name := lean_output_2_2)
#check ZkStarks.Prob.randomizedWitnessEvaluationFun
```

```leanOutput lean_output_2_2
ZkStarks.Prob.randomizedWitnessEvaluationFun {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) : Polynomial (ZMod p) → ZkStarks.Prob.EvaluationSpace Q
```

Lean context:

```lean -show (name := lean_context_2_1)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_2_1
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

# 3. Protocol 2 (FRI batch evaluation proof with zk)

Paper statement:

Given oracles $`\hat w_1(X), \ldots, \hat w_M(X) \in \mathbb F_p[X]^{\lt |H| + h}` and evaluation claims $`\vec v_{i,F} = \hat w_i(z)|_{z\in Q_F}` over a set $`Q_F = \{z_1,\ldots, z_{|Q_F|}\} \subset F\setminus (D\cup H)` of size $`|Q_F|\leq n_F`.

* The prover samples a mask polynomial $`R(X)\leftarrow F[X]^{\lt |H| + h - 1}` and sends its oracle to the verifier, which responds with a batching randomness $`\lambda \leftarrow F`.

* The prover provides $`h_0(X), h_1(X)\in F[X]^{\lt |H|}` subject to

$$`\begin{aligned} h(X) &= h_0(X) + X^{h-1}\cdot h_1(X) \\ &= R(X) + \sum_{i=1}^M \lambda^{|Q_F|\cdot (i-1)} \cdot \sum_{j = 1}^{|Q_F|} \lambda^{j} \cdot \frac{\hat w_i(X) - v_i(z_j)}{X - z_j}, \end{aligned}`

and both prover and verifier run FRI on $`h_0(X), h_1(X)` for $`\mathsf{RS}[F, D, |H|]` with $`n_D` query rounds.

Lean statements:

```lean -show (name := lean_output_3_1)
#check ZkStarks.MaskBatchTranscript
```

```leanOutput lean_output_3_1
ZkStarks.MaskBatchTranscript (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (Q_D : Finset (ZMod p)) : Type
```

```lean -show (name := lean_output_3_2)
#check ZkStarks.paperMaskBatchTranscriptMap
```

```leanOutput lean_output_3_2
ZkStarks.paperMaskBatchTranscriptMap {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) → ZkStarks.MaskBatchTranscript p e Q_D
```

```lean -show (name := lean_output_3_3)
#check ZkStarks.Protocol2DeepQuotientData
```

```leanOutput lean_output_3_3
ZkStarks.Protocol2DeepQuotientData {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} (points : Fin m → GaloisField p e)
  (values : Fin M → Fin m → GaloisField p e) (w_hat : Fin M → Polynomial (ZMod p)) : Type
```

```lean -show (name := lean_output_3_4)
#check ZkStarks.protocol2DeepQuotientBatchPart
```

```leanOutput lean_output_3_4
ZkStarks.protocol2DeepQuotientBatchPart {p : ℕ} [Fact (Nat.Prime p)] {e m M : ℕ} {points : Fin m → GaloisField p e}
  {values : Fin M → Fin m → GaloisField p e} {w_hat : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat) : Polynomial (GaloisField p e)
```

Lean context:

```lean -show (name := lean_context_3_1)
#check ZkStarks.ExtensionMaskPolynomialSource
```

```leanOutput lean_context_3_1
ZkStarks.ExtensionMaskPolynomialSource (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (N : ℕ) : Type
```

# 4. Lemma 1 (Extension field evaluation)

Comparison note:

The Lean path proves range-valued uniformity and witness independence for the paper-shaped mixed extension/base query budget.

Paper statement:

Fix the query sets $`Q_F\subset F\setminus H` and $`Q_D\subseteq D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D`. Then the joint distribution of $`\vec v_i =\hat w_i(z)|_{z\in Q_F\cup Q_D}`, where $`i=1,\ldots, M`, is independent from the (non-randomized) witness polynomials $`w_1(X),\ldots, w_M(X)`.

Lean statements:

```lean -show (name := lean_output_4_1)
#check ZkStarks.lemma1_extension_field_evaluation
```

```leanOutput lean_output_4_1
ZkStarks.lemma1_extension_field_evaluation (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)]
  (H : Finset (ZMod p)) (hdeg M : ℕ) (w : Fin M → Polynomial (ZMod p)) (n_F n_D : ℕ)
  (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (h_bound : e * n_F + n_D ≤ hdeg) (_h_H_nonempty : H.Nonempty)
  (_h_h_pos : hdeg > 0) [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)] (i : Fin M) :
  ZkStarks.Prob.EvaluationsUniform H (w i) qs.Q_F hdeg ∧ ZkStarks.Prob.EvaluationsIndependent H qs.Q_F hdeg
```

```lean -show (name := lean_output_4_2)
#check ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le
```

```leanOutput lean_output_4_2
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

Lean context:

```lean -show (name := lean_context_4_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_4_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_4_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_4_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_4_3)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_4_3
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_4_4)
#check ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_4_4
ZkStarks.Prob.EvaluationRange {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (h : ℕ) : Type
```

# 5. Lemma 1 Galois closure

Paper statement:

$$`\bar Q = \bigcup_{\phi\in\mathsf{Gal}(F/\mathbb F_p)} \phi^k (Q_F) \cup Q_D`

Lean statements:

```lean -show (name := lean_output_5_1)
#check ZkStarks.galoisClosure
```

```leanOutput lean_output_5_1
ZkStarks.galoisClosure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} (Q : Finset (GaloisField p e)) : Finset (GaloisField p e)
```

```lean -show (name := lean_output_5_2)
#check ZkStarks.galoisClosure_card_bound
```

```leanOutput lean_output_5_2
ZkStarks.galoisClosure_card_bound {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} (Q : Finset (GaloisField p e)) :
  (ZkStarks.galoisClosure Q).card ≤ e * Q.card
```

# 6. Lemma 1 degree bound

Paper statement:

$$`\deg v(X) = |\bar Q| \leq e\cdot n_F + n_D`

Lean statements:

```lean -show (name := lean_output_6_1)
#check ZkStarks.galoisClosure_card_bound
```

```leanOutput lean_output_6_1
ZkStarks.galoisClosure_card_bound {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} (Q : Finset (GaloisField p e)) :
  (ZkStarks.galoisClosure Q).card ≤ e * Q.card
```

```lean -show (name := lean_output_6_2)
#check ZkStarks.galoisClosure_card_le_h
```

```leanOutput lean_output_6_2
ZkStarks.galoisClosure_card_le_h {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)}
  {h n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H h n_F n_D) (h_bound : e * n_F + n_D ≤ h) :
  (ZkStarks.galoisClosure qs.Q_F).card ≤ h
```

```lean -show (name := lean_output_6_3)
#check ZkStarks.qF_card_mul_le_h
```

```leanOutput lean_output_6_3
ZkStarks.qF_card_mul_le_h {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)} {h n_F n_D : ℕ}
  (qs : ZkStarks.QuerySet' p e H h n_F n_D) (h_bound : e * n_F + n_D ≤ h) : e * qs.Q_F.card ≤ h
```

Lean context:

```lean -show (name := lean_context_6_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_6_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

# 7. Lemma 1 randomizer kernel

Paper statement:

$$`\ker(E) \cap v_H(X) \cdot \mathbb F_p[X]^{\lt  h} = v_H(X) \cdot v(X)\cdot \mathbb F_p[X]^{\lt  h -|\bar Q|}`

Lean statements:

```lean -show (name := lean_output_7_1)
#check ZkStarks.randomizerSpace
```

```leanOutput lean_output_7_1
ZkStarks.randomizerSpace.{u_1} {F : Type u_1} [Field F] (H : Finset F) (h : ℕ) : Submodule F (Polynomial F)
```

```lean -show (name := lean_output_7_2)
#check ZkStarks.evalMap.kernel_eq_ideal_vanishing
```

```leanOutput lean_output_7_2
ZkStarks.evalMap.kernel_eq_ideal_vanishing.{u_1} {F : Type u_1} [Field F] {Q : Finset F} [DecidableEq F] :
  LinearMap.ker (ZkStarks.evalMap Q) = Submodule.restrictScalars F (Ideal.span {ZkStarks.vanishingPoly Q})
```

Lean context:

```lean -show (name := lean_context_7_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_7_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

```lean -show (name := lean_context_7_2)
#check ZkStarks.evalMap
```

```leanOutput lean_context_7_2
ZkStarks.evalMap.{u_1} {F : Type u_1} [Field F] (Q : Finset F) : Polynomial F →ₗ[F] { x // x ∈ Q } → F
```

# 8. Lemma 1 evaluation image

Comparison note:

This support row captures the range-valued image statement used to compare the paper proof with the Lean range codomain.

Paper statement:

$$`E(v_H(X)\cdot \mathbb F_p[X]^{\lt h}) = E(\mathbb F_p[X]^{\lt |H| + h}) = E(\mathbb F_p[X])`

Lean statements:

```lean -show (name := lean_output_8_1)
#check ZkStarks.Prob.EvaluationRangeDegreeReduction
```

```leanOutput lean_output_8_1
ZkStarks.Prob.EvaluationRangeDegreeReduction {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  (Q : Finset (GaloisField p e)) (h : ℕ) : Prop
```

```lean -show (name := lean_output_8_2)
#check ZkStarks.Prob.evaluationsUniform_of_card_mul_le
```

```leanOutput lean_output_8_2
ZkStarks.Prob.evaluationsUniform_of_card_mul_le {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  (H : Finset (ZMod p)) (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] (h_card : e * Q.card ≤ h)
  (h_disjoint : ∀ q ∈ Q, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H) :
  ZkStarks.Prob.EvaluationsUniform H w Q h
```

Lean context:

```lean -show (name := lean_context_8_1)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_8_1
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_8_2)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_8_2
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_8_3)
#check ZkStarks.Prob.EvaluationsUniform
```

```leanOutput lean_context_8_3
ZkStarks.Prob.EvaluationsUniform {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (w : Polynomial (ZMod p)) (Q : Finset (GaloisField p e)) (h : ℕ)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p h)] [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q)] : Prop
```

# 9. Lemma 2 (Decoupling Lemma)

Paper statement:

Fix $`Q_F` and $`Q_D` as in Lemma lem:evaluation, and fix $`\lambda\in F` in Protocol prot:batchFRI. Given the values $`\hat w_i(z)|_{z\in Q_F\cup Q_D}`, $`i=1,\ldots, M`, the joint distribution of $`R(z)|_{z\in Q_D}` and the batch polynomial $`h(X)` is independent of $`\hat w_1(X), \ldots, \hat w_M(X)`.

Lean statements:

```lean -show (name := lean_output_9_1)
#check ZkStarks.decoupling_lemma
```

```leanOutput lean_output_9_1
ZkStarks.decoupling_lemma (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)] (H : Finset (ZMod p)) (hdeg M : ℕ)
  (_w_hat : Fin M → Polynomial (ZMod p)) (n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (lambda : ZkStarks.BatchingRandomness p e) (R : Polynomial (ZMod p)) (h_R_degree : R.degree < ↑H.card + ↑hdeg)
  (h_bound : e * n_F + n_D ≤ hdeg) (_h_H_nonempty : H.Nonempty) (_h_h_pos : hdeg > 0) :
  ZkStarks.FRIIsolatedTranscript H hdeg M n_F n_D qs lambda R
```

```lean -show (name := lean_output_9_2)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement
```

```leanOutput lean_output_9_2
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement {p : ℕ} [Fact (Nat.Prime p)]
  {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)} {hdeg : ℕ} {Q_D : Finset (ZMod p)} {m M : ℕ}
  {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat')
  (cert : ZkStarks.Protocol2BatchDifferenceCertificate lambda data data')
  (h_qd_disjoint : ∀ (x : { x // x ∈ Q_D }) (j : Fin m), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (h_qd_witness_eval :
    ∀ (i : Fin M) (x : { x // x ∈ Q_D }),
      Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (w_hat i) =
        Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x)
          (w_hat' i)) :
  ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data) =
    ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data')
```

```lean -show (name := lean_output_9_3)
#check ZkStarks.deterministic_simulator_correct_of_pretranscript_eq
```

```leanOutput lean_output_9_3
ZkStarks.deterministic_simulator_correct_of_pretranscript_eq.{u_1, u_2} {PreTranscript : Type u_1}
  {Transcript : Type u_2} [MeasurableSpace PreTranscript] [MeasurableSpace Transcript]
  (transcriptMap : PreTranscript → Transcript) {μ_honest μ_simulator : MeasureTheory.Measure PreTranscript}
  (hμ : μ_honest = μ_simulator) :
  ZkStarks.deterministicHonestTranscriptMeasure transcriptMap μ_honest =
    ZkStarks.deterministicSimulatorTranscriptMeasure transcriptMap μ_simulator
```

Lean context:

```lean -show (name := lean_context_9_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_9_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_9_2)
#check ZkStarks.BatchingRandomness
```

```leanOutput lean_context_9_2
ZkStarks.BatchingRandomness (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_9_3)
#check ZkStarks.FRIIsolatedTranscript
```

```leanOutput lean_context_9_3
ZkStarks.FRIIsolatedTranscript {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (lambda : ZkStarks.BatchingRandomness p e)
  (R : Polynomial (ZMod p)) : Prop
```

```lean -show (name := lean_context_9_4)
#check ZkStarks.Protocol2BatchDifferenceCertificate
```

```leanOutput lean_context_9_4
ZkStarks.Protocol2BatchDifferenceCertificate {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat') : Type
```

# 10. Lemma 2 affine batch space

Paper statement:

$$`L_{\vec v_1,\ldots, \vec v_M, \vec r} =\left\{ h(X) \in F[X]^{\lt |H|+ h - 1} \: : \: h(X) \text{ satisfies \text{(\ref{e:batching})} at all } z\in Q_D \right\}`

Lean statements:

```lean -show (name := lean_output_10_1)
#check ZkStarks.MaskBatchTranscript
```

```leanOutput lean_output_10_1
ZkStarks.MaskBatchTranscript (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (Q_D : Finset (ZMod p)) : Type
```

```lean -show (name := lean_output_10_2)
#check ZkStarks.paperMaskBatchTranscriptMap
```

```leanOutput lean_output_10_2
ZkStarks.paperMaskBatchTranscriptMap {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  ZkStarks.ExtensionMaskPolynomialSource p e (H.card + hdeg - 1) → ZkStarks.MaskBatchTranscript p e Q_D
```

```lean -show (name := lean_output_10_3)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement
```

```leanOutput lean_output_10_3
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure_eq_of_protocol2_deep_quotient_agreement {p : ℕ} [Fact (Nat.Prime p)]
  {e : ℕ} [he : Fact (e > 0)] {H : Finset (ZMod p)} {hdeg : ℕ} {Q_D : Finset (ZMod p)} {m M : ℕ}
  {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat')
  (cert : ZkStarks.Protocol2BatchDifferenceCertificate lambda data data')
  (h_qd_disjoint : ∀ (x : { x // x ∈ Q_D }) (j : Fin m), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (h_qd_witness_eval :
    ∀ (i : Fin M) (x : { x // x ∈ Q_D }),
      Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (w_hat i) =
        Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x)
          (w_hat' i)) :
  ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data) =
    ZkStarks.paperMaskBatchTranscriptProbabilityMeasure Q_D (ZkStarks.protocol2DeepQuotientBatchPart lambda data')
```

Lean context:

```lean -show (name := lean_context_10_1)
#check ZkStarks.ExtensionMaskPolynomialSource
```

```leanOutput lean_context_10_1
ZkStarks.ExtensionMaskPolynomialSource (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (N : ℕ) : Type
```

```lean -show (name := lean_context_10_2)
#check ZkStarks.Protocol2BatchDifferenceCertificate
```

```leanOutput lean_context_10_2
ZkStarks.Protocol2BatchDifferenceCertificate {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg m M : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat') : Type
```

```lean -show (name := lean_context_10_3)
#check ZkStarks.paperMaskBatchTranscriptProbabilityMeasure
```

```leanOutput lean_context_10_3
ZkStarks.paperMaskBatchTranscriptProbabilityMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg : ℕ} (Q_D : Finset (ZMod p)) (batchPart : Polynomial (GaloisField p e)) :
  MeasureTheory.Measure (ZkStarks.MaskBatchTranscript p e Q_D)
```

# 11. Theorem 4 (Toy IOP HVZK)

Comparison note:

The public alias theorem4\_protocol1\_toy\_iop\_hvzk proves equality of the full Protocol 1 verifier view (witness queries, batching challenge, and the Protocol 2 FRI view). theorem4\_protocol1\_toy\_iop\_witness\_hvzk is the witness-query-layer component.

Paper statement:

The IOP from Protocol prot:toy is perfect honest-verifier zero-knowledge.

Lean statements:

```lean -show (name := lean_output_11_1)
#check ZkStarks.theorem4_protocol1_toy_iop_hvzk
```

```leanOutput lean_output_11_1
ZkStarks.theorem4_protocol1_toy_iop_hvzk {M p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {H : Finset (ZMod p)}
  {hdeg n_F n_D m : ℕ} {points : Fin m → GaloisField p e} {values : Fin M → Fin m → GaloisField p e}
  {w_hat w_hat' : Fin M → Polynomial (ZMod p)} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (h_bound : e * n_F + n_D ≤ hdeg) (w : Fin M → Polynomial (ZMod p)) (lambda : GaloisField p e)
  (data : ZkStarks.Protocol2DeepQuotientData points values w_hat)
  (data' : ZkStarks.Protocol2DeepQuotientData points values w_hat')
  (decomp : ZkStarks.Protocol2FRIDecomposition p e H.card hdeg)
  (h_w_deg : ∀ (i : Fin M), (w_hat i).natDegree < H.card + hdeg)
  (h_w_deg' : ∀ (i : Fin M), (w_hat' i).natDegree < H.card + hdeg) (h_budget_pos : 2 ≤ H.card + hdeg)
  (h_qd_disjoint : ∀ (x : { x // x ∈ qs.Q_D }) (j : Fin m), (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ points j)
  (h_qd_witness_eval :
    ∀ (i : Fin M) (x : { x // x ∈ qs.Q_D }),
      Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x) (w_hat i) =
        Polynomial.eval₂ (algebraMap (ZMod p) (GaloisField p e)) ((algebraMap (ZMod p) (GaloisField p e)) ↑x)
          (w_hat' i))
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace (ZkStarks.toyWitnessQuerySet qs))]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange (ZkStarks.toyWitnessQuerySet qs) hdeg)] :
  ZkStarks.protocol1FullSimulatorViewMeasure qs lambda (ZkStarks.protocol2DeepQuotientBatchPart lambda data') decomp =
    ZkStarks.protocol1FullHonestViewMeasure qs w lambda (ZkStarks.protocol2DeepQuotientBatchPart lambda data) decomp
```

```lean -show (name := lean_output_11_2)
#check ZkStarks.theorem4_protocol1_toy_iop_witness_hvzk
```

```leanOutput lean_output_11_2
ZkStarks.theorem4_protocol1_toy_iop_witness_hvzk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg M n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (h_bound : e * n_F + n_D ≤ hdeg) : ZkStarks.ToyFullWitnessProtocolZK H hdeg M n_F n_D qs
```

Lean context:

```lean -show (name := lean_context_11_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_11_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_11_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_11_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_11_3)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_11_3
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_11_4)
#check ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_11_4
ZkStarks.Prob.EvaluationRange {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (h : ℕ) : Type
```

# 12. Protocol 3 (IOP for AIR using DEEP-ALI)

Comparison note:

Constraint polynomials, AIR satisfaction, the paper's selector/constraint degree rules, and the derived quotient identity are formalized in ZkStarks.Lemmas.AIRSatisfaction.

Paper statement:

Let $`\mathbb F_p`, $`H`, $`D`, and $`F` as above and let $`\hat w_1(X), \cdots \hat w_M(X) \in \mathbb F_p[X]^{\lt |H| + h}` be the randomized witness polynomials, satisfying the AIR constraints specified by $`s_i` and $`P_i`, $`i=1,\ldots, C` over $`H`. The verifier is given oracle access to $`[\hat w_i]`, i.e. the values $`\hat w_i(X)` over $`D`, for each $`i=1, \ldots, M`.

* The verifier challenges the prover with a random value $`\lambda\leftarrow F`, for which the prover computes $`q(X)\in F[X]^{\lt  d\cdot |H| + \mathsf (d+1)\cdot h}` such that

$$`\begin{aligned} \sum_{i=1}^{C} \lambda^{i-1}\cdot P_i\left({s_i}(X), {\hat w_1}(X), \cdots , {\hat w_M}(X) , {\hat w_1}(g \cdot X), \cdots , {\hat w_M}(g \cdot X)\right) \\ = Z_H(X)\cdot q(X). \end{aligned}`

It splits it into the unique polynomials $`q_j(X)\in F[X]^{\lt  \hat k}`, $`j=1,\ldots, d`, with $`\hat k = |H| + \ceil{\frac{d+1}{d}\cdot h}`, subject to

$$`q(X) = \sum_{j=1}^{d} X^{(j-1)} \cdot q_{j}(X^d),`

and provides the verifier oracle access to their values over $`D`.

* The verifier sends the prover random DEEP queries $`z_\text{j} \leftarrow F \setminus \left( \bar D \cup H \right)`, $`j=1,\ldots, n_F`, where $`\bar D := \{y\in F : y^d \in D \}`, on which the prover responds with evaluation claims

$$`(v_{i,j,1}, v_{i,j,2}) = \left(\hat w_i(z_j), \hat w_i(g \cdot z_j) \right),`

$`i=1,\ldots, M` and $`v_i = q_i(z_j^d)`, $`i =1,\ldots, d`, for each $`j`. Both prover and verifier then run batch FRI on the DEEP quotients corresponding to the evaluation claims, i.e. Protocol prot:batchFRI, with $`h` replaced by $`\ceil{(d+1)/d\cdot h}`, and using $`n_D` query rounds. The verifier accepts if Protocol prot:batchFRI passes and if the evaluation claims satisfy the overall identity `e:air:overall:constraint` at each $`X= z_j`, $`j=1,\ldots, n_F`.

Lean statements:

```lean -show (name := lean_output_12_1)
#check ZkStarks.AIRQuotientWitness
```

```leanOutput lean_output_12_1
ZkStarks.AIRQuotientWitness.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (w : Fin M → Polynomial (ZMod p)) (challenges : ZkStarks.AIRChallenges K) : Type u_1
```

```lean -show (name := lean_output_12_2)
#check ZkStarks.AIRPaperProtocol3ProofInputs
```

```leanOutput lean_output_12_2
ZkStarks.AIRPaperProtocol3ProofInputs.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {Ksplit : Type u_1}
  [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {M C n_F n_D : ℕ}
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (Q_F_base : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Type u_1
```

```lean -show (name := lean_output_12_3)
#check ZkStarks.AIRPaperProtocol3ProofInputs.implementation
```

```leanOutput lean_output_12_3
ZkStarks.AIRPaperProtocol3ProofInputs.implementation.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)]
  {Ksplit : Type u_1} [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit] [Algebra.IsIntegral (ZMod p) Ksplit]
  [FiniteDimensional (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {M C n_F n_D : ℕ}
  {air : ZkStarks.AIRConstraintSystem p Ksplit M C} {H D : Finset (ZMod p)} {g : ZMod p}
  {Q_F_base : Finset (ZkStarks.AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
  (inputs : ZkStarks.AIRPaperProtocol3ProofInputs air H D g Q_F_base Q_D) :
  ZkStarks.AIRLayerTwoImplementationOver Ksplit M air.reducedDegree (ZkStarks.liftedProtocolQueries Ksplit Q_F_base) Q_D
```

```lean -show (name := lean_output_12_4)
#check ZkStarks.AIRConstraintVar
```

```leanOutput lean_output_12_4
ZkStarks.AIRConstraintVar (M : ℕ) : Type
```

```lean -show (name := lean_output_12_5)
#check ZkStarks.AIRConstraintPoly
```

```leanOutput lean_output_12_5
ZkStarks.AIRConstraintPoly.{u_2} (K : Type u_2) [Field K] (M : ℕ) : Type u_2
```

```lean -show (name := lean_output_12_6)
#check ZkStarks.AIRDerivedQuotient
```

```leanOutput lean_output_12_6
ZkStarks.AIRDerivedQuotient.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (challenges : ZkStarks.AIRChallenges K) (constraintPoly : Fin C → ZkStarks.AIRConstraintPoly K M)
  (w : Fin M → Polynomial (ZMod p)) : Type u_1
```

```lean -show (name := lean_output_12_7)
#check ZkStarks.AIRDerivedQuotient.quotient_degree_lt_paper_budget
```

```leanOutput lean_output_12_7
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

Lean context:

```lean -show (name := lean_context_12_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_12_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_12_2)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_12_2
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_12_3)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_12_3
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_12_4)
#check ZkStarks.AIRLayerTwoImplementationOver
```

```leanOutput lean_context_12_4
ZkStarks.AIRLayerTwoImplementationOver.{u_2} {p : ℕ} [Fact (Nat.Prime p)] (K : Type u_2) [Field K] (M d : ℕ)
  (Q_F : Finset K) (Q_D : Finset (ZMod p)) : Type u_2
```

# 13. Lemma 3 (Quotient components)

Comparison note:

The theorem path models Layer 2 through a paper-shaped quotient-measure interface rather than a production FRI implementation.

Paper statement:

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that inequality `e:air:randomness:degree` holds. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), q_1(z^d), \ldots, q_d(z^d))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), q_1(z), \ldots, q_d(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the (non-randomized) witness polynomials $`(w_1(X), \ldots, w_M(X))`.

Lean statements:

```lean -show (name := lean_output_13_1)
#check ZkStarks.airPaperLayerTwoJointMeasure_witness_independent
```

```leanOutput lean_output_13_1
ZkStarks.airPaperLayerTwoJointMeasure_witness_independent.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)}
  {g : ZMod p} {Q_F : Finset K} {Q_D : Finset (ZMod p)} (challenges : ZkStarks.AIRChallenges K)
  (data : ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D)
  [MeasurableSpace ({ x // x ∈ data.Qbar } → ZkStarks.WitnessValueVector K M)]
  (bar_interface : ZkStarks.AIRQbarWitnessMeasureInterface data) (w w' : Fin M → Polynomial (ZMod p)) :
  ZkStarks.airPaperLayerTwoJointMeasure challenges data bar_interface w =
    ZkStarks.airPaperLayerTwoJointMeasure challenges data bar_interface w'
```

```lean -show (name := lean_output_13_2)
#check ZkStarks.airPaperLayerTwoImplementationOverOfPaperSetupsExactBudget
```

```leanOutput lean_output_13_2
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

```lean -show (name := lean_output_13_3)
#check ZkStarks.quotient_components_lemma
```

```leanOutput lean_output_13_3
ZkStarks.quotient_components_lemma (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M d_air : ℕ) (_w _w_hat : Fin M → Polynomial (ZMod p)) (_q : Fin d_air → Polynomial (GaloisField p e))
  (n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (_lambda : GaloisField p e)
  (h_bound : e * n_F + n_D ≤ hdeg) (h_H_nonempty : H.Nonempty) (h_h_pos : hdeg > 0) :
  ZkStarks.QuotientComponentsIndependent H hdeg M d_air n_F n_D qs h_bound
```

Lean context:

```lean -show (name := lean_context_13_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_13_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_13_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_13_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_13_3)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_13_3
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_13_4)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_13_4
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

# 14. AIR query-root polynomial

Paper statement:

$$`\begin{aligned} p(X) &= \prod_{w\in Q_1} (X^d - w^d) \cdot \prod_{x\in Q_2} (X^d - x) \cdot \prod_{x\in Q_3} (X - x), \end{aligned}`

Lean statements:

```lean -show (name := lean_output_14_1)
#check ZkStarks.AIRLayerTwoCosetReconstructionData
```

```leanOutput lean_output_14_1
ZkStarks.AIRLayerTwoCosetReconstructionData.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (Q_F : Finset K) (Q_D : Finset (ZMod p)) : Type u_1
```

```lean -show (name := lean_output_14_2)
#check ZkStarks.AIRLayerTwoCosetReconstructionData.ofEnvironments
```

```leanOutput lean_output_14_2
ZkStarks.AIRLayerTwoCosetReconstructionData.ofEnvironments.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [DecidableEq K] [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p))
  (g : ZMod p) (Q_F : Finset K) (Q_D : Finset (ZMod p)) (fftEnv : ZkStarks.AIRPrimitiveRootFFTEnvironment air Q_F)
  (friRoots : ZkStarks.AIRFRIRootBaseEnvironment air Q_D)
  (qbarCompat : ZkStarks.AIRLayerTwoQbarCompatibility air H g Q_F Q_D fftEnv.toFFTInterface friRoots) :
  ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D
```

Lean context:

```lean -show (name := lean_context_14_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_14_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_14_2)
#check ZkStarks.AIRPrimitiveRootFFTEnvironment
```

```leanOutput lean_context_14_2
ZkStarks.AIRPrimitiveRootFFTEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_F : Finset K) : Type u_1
```

```lean -show (name := lean_context_14_3)
#check ZkStarks.AIRFRIRootBaseEnvironment
```

```leanOutput lean_context_14_3
ZkStarks.AIRFRIRootBaseEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (Q_D : Finset (ZMod p)) : Type u_1
```

```lean -show (name := lean_context_14_4)
#check ZkStarks.AIRLayerTwoQbarCompatibility
```

```leanOutput lean_context_14_4
ZkStarks.AIRLayerTwoQbarCompatibility.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} (air : ZkStarks.AIRConstraintSystem p K M C) (H : Finset (ZMod p)) (g : ZMod p)
  (Q_F : Finset K) (Q_D : Finset (ZMod p)) (fft : ZkStarks.PrimitiveRootFFTCosetRecoveryInterface air Q_F)
  (friRoots : ZkStarks.AIRFRIRootBaseEnvironment air Q_D) : Type u_1
```

# 15. AIR Qbar degree bound

Paper statement:

$$`\deg v(X) = |\bar Q| \leq 2\cdot d\cdot (e\cdot n_F + n_D) + n_D \leq h`

Lean statements:

```lean -show (name := lean_output_15_1)
#check ZkStarks.splittingFieldEnvironment_baseFieldEnvelope_natDegree_le
```

```leanOutput lean_output_15_1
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

```lean -show (name := lean_output_15_2)
#check ZkStarks.baseFieldEnvelopePolynomial_natDegree_le
```

```leanOutput lean_output_15_2
ZkStarks.baseFieldEnvelopePolynomial_natDegree_le {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p)
  {d_air : ℕ} (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) {n_F n_D : ℕ}
  (h_nF : Q_F.card ≤ n_F) (h_nD : Q_D.card ≤ n_D) :
  (ZkStarks.baseFieldEnvelopePolynomial g d_air h_d_pos Q_F Q_D).natDegree ≤ 2 * d_air * (e * n_F + n_D) + n_D
```

Lean context:

```lean -show (name := lean_context_15_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_15_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_15_2)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_15_2
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_15_3)
#check ZkStarks.AIRLayerTwoSplittingFieldEnvironment
```

```leanOutput lean_context_15_3
ZkStarks.AIRLayerTwoSplittingFieldEnvironment.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (M C : ℕ)
  (Ksplit : Type u_1) [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit]
  [Algebra (ZkStarks.AIRProtocolField p e) Ksplit] [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit]
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H : Finset (ZMod p)) (g : ZMod p)
  (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) (n_F n_D : ℕ)
  (h_d_pos : 0 < air.reducedDegree) : Type u_1
```

```lean -show (name := lean_context_15_4)
#check ZkStarks.baseFieldEnvelopePolynomial
```

```leanOutput lean_context_15_4
ZkStarks.baseFieldEnvelopePolynomial {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] (g : ZMod p) (d_air : ℕ)
  (h_d_pos : 0 < d_air) (Q_F : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Polynomial (ZMod p)
```

# 16. AIR Qbar randomizer kernel

Paper statement:

$$`v_H(X) \cdot \mathbb F_p[X]^{\lt  h} \:\cap\: \ker E = v_H(X)\cdot v(X) \cdot \mathbb F_p[X]^{\lt  h - |\bar Q|},`

Lean statements:

```lean -show (name := lean_output_16_1)
#check ZkStarks.qbarMinpolyProduct
```

```leanOutput lean_output_16_1
ZkStarks.qbarMinpolyProduct.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  (Qbar : Finset K) : Polynomial (ZMod p)
```

```lean -show (name := lean_output_16_2)
#check ZkStarks.qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero
```

```leanOutput lean_output_16_2
ZkStarks.qbarMinpolyProduct_isCoprime_vanishingPoly_of_eval₂_ne_zero.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1}
  [Field K] [Algebra (ZMod p) K] [Algebra.IsIntegral (ZMod p) K] {H : Finset (ZMod p)} {Qbar : Finset K}
  (h_nonzero :
    ∀ (z : { x // x ∈ Qbar }), Polynomial.eval₂ (algebraMap (ZMod p) K) (↑z) (ZkStarks.vanishingPoly H) ≠ 0) :
  IsCoprime (ZkStarks.qbarMinpolyProduct Qbar) (ZkStarks.vanishingPoly H)
```

```lean -show (name := lean_output_16_3)
#check ZkStarks.QbarVanishingInverseCertificate
```

```leanOutput lean_output_16_3
ZkStarks.QbarVanishingInverseCertificate.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K]
  [Algebra (ZMod p) K] (H : Finset (ZMod p)) (Qbar : Finset K) (h : ℕ) : Type
```

Lean context:

```lean -show (name := lean_context_16_1)
#check ZkStarks.vanishingPoly
```

```leanOutput lean_context_16_1
ZkStarks.vanishingPoly.{u_1} {F : Type u_1} [Field F] (S : Finset F) : Polynomial F
```

# 17. AIR Qbar evaluation image

Paper statement:

$$`E\left(v_H(X) \cdot \mathbb F_p[X]^{\lt  h}\right) = E\left(\mathbb F_p[X]^{\lt  |H| + h}\right) = E\left(\mathbb F_p[X]\right)`

Lean statements:

```lean -show (name := lean_output_17_1)
#check ZkStarks.QbarPointwiseDegreeReduction
```

```leanOutput lean_output_17_1
ZkStarks.QbarPointwiseDegreeReduction.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [Algebra (ZMod p) K]
  (Qbar : Finset K) (h : ℕ) : Prop
```

```lean -show (name := lean_output_17_2)
#check ZkStarks.airQbarWitnessMeasureInterfaceOfSplittingFieldFullQueryDomainsExactBudget
```

```leanOutput lean_output_17_2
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
  [MeasurableSpace ({ x // x ∈ env.toCosetReconstructionData.Qbar } → ZkStarks.WitnessValueVector Ksplit M)]
  (h_nF : Q_F_base.card ≤ n_F) (h_nD : Q_D.card ≤ n_D)
  (h_QF_subset : Q_F_base ⊆ ZkStarks.airDeepFullQueryDomain Ksplit air.reducedDegree H D g ζ)
  (h_QD_subset : Q_D ⊆ ZkStarks.airFRIFullQueryDomain Ksplit air.reducedDegree H D g ζ rootBase) :
  ZkStarks.AIRQbarWitnessMeasureInterface env.toCosetReconstructionData
```

Lean context:

```lean -show (name := lean_context_17_1)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_17_1
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_17_2)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_17_2
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_17_3)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_17_3
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_17_4)
#check ZkStarks.AIRQbarWitnessMeasureInterface
```

```leanOutput lean_context_17_4
ZkStarks.AIRQbarWitnessMeasureInterface.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {K : Type u_1} [Field K] [DecidableEq K]
  [Algebra (ZMod p) K] {M C : ℕ} {air : ZkStarks.AIRConstraintSystem p K M C} {H : Finset (ZMod p)} {g : ZMod p}
  {Q_F : Finset K} {Q_D : Finset (ZMod p)} (data : ZkStarks.AIRLayerTwoCosetReconstructionData air H g Q_F Q_D)
  [MeasurableSpace ({ x // x ∈ data.Qbar } → ZkStarks.WitnessValueVector K M)] : Type u_1
```

# 18. Theorem 6 (AIR DEEP-ALI HVZK)

Comparison note:

This is the full linked verifier-view theorem for Protocol 3 followed by Protocol 2.

Paper statement:

The IOP from Protocol prot:deep\_ali is perfect honest-verifier zero-knowledge.

Lean statement:

```lean -show (name := lean_output_18_1)
#check ZkStarks.theorem6_protocol3_hvzk
```

```leanOutput lean_output_18_1
ZkStarks.theorem6_protocol3_hvzk {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {M C n_F n_D : ℕ}
  {air : ZkStarks.AIRConstraintSystem p (ZkStarks.AIRProtocolField p e) M C} {H D : Finset (ZMod p)} {g : ZMod p}
  {Q_F : Finset (ZkStarks.AIRProtocolField p e)} {Q_D : Finset (ZMod p)}
  (setup : ZkStarks.AIRPaperProtocol3Setup air H D g Q_F Q_D)
  (airChallengeMeasure : MeasureTheory.Measure (ZkStarks.AIRChallenges (ZkStarks.AIRProtocolField p e)))
  (deepQueryMeasure : MeasureTheory.Measure (Fin n_F → { x // x ∈ Q_F }))
  (protocol2LambdaMeasure : MeasureTheory.Measure (GaloisField p e))
  (friQueryMeasure : MeasureTheory.Measure (Fin n_D → { x // x ∈ Q_D }))
  (commitmentInterface : ZkStarks.AIRProtocol3CommitmentInterface air g Q_F Q_D)
  (decomp : ZkStarks.Protocol2FRIDecomposition p e H.card (ZkStarks.AIRProtocol3Protocol2Budget air n_F n_D))
  (simulatorProvider : ZkStarks.AIRProtocol3SimulatorOracleProvider setup) (w : Fin M → Polynomial (ZMod p))
  (quotientProvider : ZkStarks.AIRProtocol3HonestQuotientProvider air H g w)
  (h_upper : ZkStarks.AIRProtocol3MaskingBudget air n_F n_D ≤ H.card)
  (h_honest_degree :
    ∀ (r : ZkStarks.AIRProtocol3RandomizerState M (ZkStarks.AIRProtocol3MaskingBudget air n_F n_D)) (i : Fin M),
      (ZkStarks.airProtocol3MaskedWitness H w r i).natDegree <
        H.card + ZkStarks.AIRProtocol3Protocol2Budget air n_F n_D)
  (h_simulator_degree :
    ∀ (r : ZkStarks.AIRProtocol3RandomizerState M (ZkStarks.AIRProtocol3MaskingBudget air n_F n_D)) (i : Fin M),
      (ZkStarks.airProtocol3MaskedWitness H (fun x => 0) r i).natDegree <
        H.card + ZkStarks.AIRProtocol3Protocol2Budget air n_F n_D)
  (h_budget_pos : 2 ≤ H.card + ZkStarks.AIRProtocol3Protocol2Budget air n_F n_D)
  (h_qd_disjoint :
    ∀ (deepQueries : Fin n_F → { x // x ∈ Q_F }) (x : { x // x ∈ Q_D }) (i : Fin (M + (M + air.reducedDegree)))
      (j : Fin n_F),
      (algebraMap (ZMod p) (GaloisField p e)) ↑x ≠ ZkStarks.airProtocol3Protocol2Points g deepQueries i j) :
  ZkStarks.airProtocol3FullSimulatorViewMeasure setup airChallengeMeasure deepQueryMeasure protocol2LambdaMeasure
      friQueryMeasure commitmentInterface decomp simulatorProvider =
    ZkStarks.airProtocol3FullHonestViewMeasure airChallengeMeasure deepQueryMeasure protocol2LambdaMeasure
      friQueryMeasure commitmentInterface decomp w quotientProvider
```

Lean context:

```lean -show (name := lean_context_18_1)
#check ZkStarks.AIRConstraintSystem
```

```leanOutput lean_context_18_1
ZkStarks.AIRConstraintSystem.{u_1} (p : ℕ) [Fact (Nat.Prime p)] (K : Type u_1) [Field K] [Algebra (ZMod p) K]
  (M C : ℕ) : Type u_1
```

```lean -show (name := lean_context_18_2)
#check ZkStarks.AIRChallenges
```

```leanOutput lean_context_18_2
ZkStarks.AIRChallenges.{u_1} (K : Type u_1) : Type u_1
```

```lean -show (name := lean_context_18_3)
#check ZkStarks.AIRProtocolField
```

```leanOutput lean_context_18_3
ZkStarks.AIRProtocolField (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] : Type
```

```lean -show (name := lean_context_18_4)
#check ZkStarks.AIRPaperProtocol3Setup
```

```leanOutput lean_context_18_4
ZkStarks.AIRPaperProtocol3Setup.{u_1} {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [he : Fact (e > 0)] {Ksplit : Type u_1}
  [Field Ksplit] [DecidableEq Ksplit] [Algebra (ZMod p) Ksplit] [Algebra (ZkStarks.AIRProtocolField p e) Ksplit]
  [IsScalarTower (ZMod p) (ZkStarks.AIRProtocolField p e) Ksplit] {M C n_F n_D : ℕ}
  (air : ZkStarks.AIRConstraintSystem p Ksplit M C) (H D : Finset (ZMod p)) (g : ZMod p)
  (Q_F_base : Finset (ZkStarks.AIRProtocolField p e)) (Q_D : Finset (ZMod p)) : Type u_1
```

# 19. Lemma 4 (Canonical decomposition evaluation)

Comparison note:

The canonical path is packaged through the normalized quotient-randomizer interface.

Paper statement:

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations `e:canonical:degfreedom:quotient` and `e:canonical:degfreedom:witness` hold. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the witness polynomials $`(w_1(X), \ldots, w_M(X))`.

Lean statements:

```lean -show (name := lean_output_19_1)
#check ZkStarks.canonical_decomposition_lemma
```

```leanOutput lean_output_19_1
ZkStarks.canonical_decomposition_lemma (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M d_air : ℕ) (_w _w_hat : Fin M → Polynomial (ZMod p)) (_q : Fin (d_air - 1) → Polynomial (GaloisField p e))
  (n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (h_bound : e * n_F + n_D ≤ hdeg)
  (h_H_nonempty : H.Nonempty) (h_h_pos : hdeg > 0) :
  ZkStarks.CanonicalJointDistributionIndependent H hdeg M d_air n_F n_D qs h_bound
```

```lean -show (name := lean_output_19_2)
#check ZkStarks.canonicalNormalizedRandomizerQuotientMeasureInterface
```

```leanOutput lean_output_19_2
ZkStarks.canonicalNormalizedRandomizerQuotientMeasureInterface {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (h_bound : e * n_F + n_D ≤ hdeg) [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [MeasurableSpace (ZkStarks.CanonicalQuotientSpace p e d_air qs.Q_D)]
  [MeasurableSpace (ZkStarks.JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
  ZkStarks.CanonicalQuotientMeasureInterface H hdeg M d_air n_F n_D qs h_bound
```

```lean -show (name := lean_output_19_3)
#check ZkStarks.canonicalNormalizedQuotientJointMeasure_witness_independent
```

```leanOutput lean_output_19_3
ZkStarks.canonicalNormalizedQuotientJointMeasure_witness_independent {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (h_bound : e * n_F + n_D ≤ hdeg) (w w' : Fin M → Polynomial (ZMod p))
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [MeasurableSpace (ZkStarks.JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
  [MeasurableSpace (ZkStarks.CanonicalQuotientSpace p e d_air qs.Q_D)] :
  ZkStarks.canonicalNormalizedQuotientJointMeasure qs w = ZkStarks.canonicalNormalizedQuotientJointMeasure qs w'
```

Lean context:

```lean -show (name := lean_context_19_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_19_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_19_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_19_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_19_3)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_19_3
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_19_4)
#check ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_19_4
ZkStarks.Prob.EvaluationRange {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (h : ℕ) : Type
```

# 20. Canonical randomized quotient components

Paper statement:

$$`\begin{aligned} \hat q_1(X) & = q_1(X) + X^{\hat k} \cdot t_1(X), \\ \hat q_2(X) & = q_2(X) + X^{\hat k} \cdot t_2(X) - t_1(X), \\\vdots&\\ \hat q_{d-1}(X) & = q_{d-1}(X) + X^{\hat k} \cdot t_{d-1}(X) - t_{d - 2}(X), \\\intertext{ and eventually } \hat q_{d}(X) & = q_{d}(X) - t_{d - 1}(X) \end{aligned}`

Lean statements:

```lean -show (name := lean_output_20_1)
#check ZkStarks.canonicalQuotientRandomizerEvaluationMap
```

```leanOutput lean_output_20_1
ZkStarks.canonicalQuotientRandomizerEvaluationMap {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] {d_air H_card : ℕ}
  {Q_D : Finset (ZMod p)} :
  ZkStarks.CanonicalQuotientRandomizerSpace p e d_air H_card → ZkStarks.CanonicalQuotientSpace p e d_air Q_D
```

```lean -show (name := lean_output_20_2)
#check ZkStarks.canonicalQuotientRandomizerEvaluationMeasure
```

```leanOutput lean_output_20_2
ZkStarks.canonicalQuotientRandomizerEvaluationMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  {d_air H_card : ℕ} {Q_D : Finset (ZMod p)} [MeasurableSpace (ZkStarks.CanonicalQuotientSpace p e d_air Q_D)] :
  MeasureTheory.Measure (ZkStarks.CanonicalQuotientSpace p e d_air Q_D)
```

```lean -show (name := lean_output_20_3)
#check ZkStarks.canonicalIndependentRandomizerJointMeasure
```

```leanOutput lean_output_20_3
ZkStarks.canonicalIndependentRandomizerJointMeasure {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (w : Fin M → Polynomial (ZMod p)) [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [MeasurableSpace (ZkStarks.JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
  [MeasurableSpace (ZkStarks.CanonicalQuotientSpace p e d_air qs.Q_D)] :
  MeasureTheory.Measure (ZkStarks.JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)
```

Lean context:

```lean -show (name := lean_context_20_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_20_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_20_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_20_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_20_3)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_20_3
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_20_4)
#check ZkStarks.CanonicalQuotientSpace
```

```leanOutput lean_context_20_4
ZkStarks.CanonicalQuotientSpace (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (d : ℕ) (Q_D : Finset (ZMod p)) :
  Type
```

# 21. Theorem 7 (Canonical decomposition HVZK)

Paper statement:

The IOP from Protocol prot:deep\_ali, with quotient decomposition e:zk:quotient:canonical instead of e:quotient:decomposition, is perfect honest-verifier zero-knowledge.

Lean statements:

```lean -show (name := lean_output_21_1)
#check ZkStarks.canonical_randomizer_layer_two_zk
```

```leanOutput lean_output_21_1
ZkStarks.canonical_randomizer_layer_two_zk (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)]
  (H : Finset (ZMod p)) (hdeg M d_air n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (h_bound : e * n_F + n_D ≤ hdeg) (h_H_nonempty : H.Nonempty) (h_h_pos : hdeg > 0)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [MeasurableSpace (ZkStarks.CanonicalQuotientSpace p e d_air qs.Q_D)]
  [MeasurableSpace (ZkStarks.JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)] :
  ZkStarks.CanonicalLayerTwoZK H hdeg M d_air n_F n_D qs h_bound
    (ZkStarks.canonicalRandomizerQuotientMeasureInterface qs h_bound)
```

```lean -show (name := lean_output_21_2)
#check ZkStarks.canonical_instantiate_normalized_randomizer_layer_two
```

```leanOutput lean_output_21_2
ZkStarks.canonical_instantiate_normalized_randomizer_layer_two {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)]
  {H : Finset (ZMod p)} {hdeg M d_air n_F n_D : ℕ} {qs : ZkStarks.QuerySet' p e H hdeg n_F n_D}
  {h_bound : e * n_F + n_D ≤ hdeg} {_h_H_nonempty : H.Nonempty} {_h_h_pos : hdeg > 0}
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [MeasurableSpace (ZkStarks.CanonicalQuotientSpace p e d_air qs.Q_D)]
  [MeasurableSpace (ZkStarks.JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
  [DiscreteMeasurableSpace (ZkStarks.JointCanonicalSpace p e M d_air qs.Q_F qs.Q_D)]
  [DiscreteMeasurableSpace
      (ZkStarks.JointEvaluationSpace p e qs.Q_F M × ZkStarks.CanonicalQuotientSpace p e d_air qs.Q_D)]
  [MeasureTheory.SFinite ZkStarks.canonicalQuotientRandomizerEvaluationProbabilityMeasure]
  (witness_only : ZkStarks.CanonicalProtocolZK H hdeg M d_air n_F n_D qs h_bound) :
  ZkStarks.CanonicalLayerTwoZKResults H hdeg M d_air n_F n_D qs h_bound witness_only
    ZkStarks.canonical_normalized_randomizer_layer_two_implementation
```

Lean context:

```lean -show (name := lean_context_21_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_21_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_21_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_21_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_21_3)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_21_3
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_21_4)
#check ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_21_4
ZkStarks.Prob.EvaluationRange {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (h : ℕ) : Type
```

# 22. Lemma 5 (Lagrange decomposition evaluation)

Paper statement:

Fix $`\lambda \in F` and query sets $`Q_F` and $`Q_D` of size $`|Q_F|\leq n_F` and $`|Q_D|\leq n_D` such that Equations `e:lagrange:degfreedom:quotient` and `e:lagrange:degfreedom:witness` hold. Then the joint distribution of

$$`\begin{aligned} (\hat w_1(z), \hat w_1(g\cdot z),\ldots, \hat w_M(z),\hat w_M(g\cdot z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_F}, \\ (\hat w_1(z), \ldots, \hat w_M(z), \hat q_1(z), \ldots, \hat q_{d}(z))&|_{z\in Q_D}, \end{aligned}`

is independent of the witness polynomials $`(w_1(X), \ldots, w_M(X))`.

Lean statements:

```lean -show (name := lean_output_22_1)
#check ZkStarks.lagrange_evaluation_independent
```

```leanOutput lean_output_22_1
ZkStarks.lagrange_evaluation_independent (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M d n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (h_bound : e * n_F + n_D ≤ hdeg)
  (h_H_nonempty : H.Nonempty) (h_h_pos : hdeg > 0) : ZkStarks.LagrangeEvaluationIndependent p e H hdeg M d n_F n_D qs
```

```lean -show (name := lean_output_22_2)
#check ZkStarks.lagrangeLayerTwoProbabilityMeasure_eq_of_randomized_components
```

```leanOutput lean_output_22_2
ZkStarks.lagrangeLayerTwoProbabilityMeasure_eq_of_randomized_components {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ}
  [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg M d n_F n_D : ℕ} (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (Q_quot : Finset (GaloisField p e)) (w : Fin M → Polynomial (ZMod p))
  (selectors : Fin d → Polynomial (GaloisField p e)) (components : ZkStarks.RandomizedLagrangeComponents p e H hdeg d)
  (h_bound : e * n_F + n_D ≤ hdeg) [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace qs.Q_F)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange qs.Q_F hdeg)]
  [MeasurableSpace (Fin (d - 1) → ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (Fin (d - 1) → ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.LagrangeQuotientEvaluationSpace p e d Q_quot)] (final : Fin d) (h_final : ¬↑final < d - 1)
  (identities :
    ZkStarks.LagrangePaperSelectorIdentities selectors components.vanishing_polys components.selector_constants) :
  ZkStarks.lagrangeLayerTwoProbabilityMeasure qs Q_quot (fun x => 0) components.randomized_components
      components.vanishing_polys components.selector_constants =
    ZkStarks.lagrangeLayerTwoProbabilityMeasure qs Q_quot w components.original_components components.vanishing_polys
      components.selector_constants
```

```lean -show (name := lean_output_22_3)
#check ZkStarks.lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct
```

```leanOutput lean_output_22_3
ZkStarks.lagrangeFullLayerTwoProjectedProbabilityMeasure_simulator_correct {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ}
  [Fact (e > 0)] {H : Finset (ZMod p)} {hdeg M d : ℕ} {g : GaloisField p e}
  {Q_F Q_all Q_quot : Finset (GaloisField p e)} {Q_D : Finset (ZMod p)}
  (witnessEmbed : ZkStarks.LagrangeFullWitnessQueryEmbedding p e g Q_F Q_all Q_D)
  (quotientEmbed : ZkStarks.LagrangeFullQuotientQueryEmbedding p e Q_F Q_quot Q_D) (w : Fin M → Polynomial (ZMod p))
  (selectors : Fin d → Polynomial (GaloisField p e)) (components : ZkStarks.RandomizedLagrangeComponents p e H hdeg d)
  [MeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationSpace Q_all)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationSpace Q_all)]
  [MeasurableSpace (ZkStarks.Prob.EvaluationRange Q_all hdeg)]
  [DiscreteMeasurableSpace (ZkStarks.Prob.EvaluationRange Q_all hdeg)]
  [MeasurableSpace (Fin (d - 1) → ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [DiscreteMeasurableSpace (Fin (d - 1) → ZkStarks.Prob.PolynomialsDegreeLt p hdeg)]
  [MeasurableSpace (ZkStarks.LagrangeQuotientEvaluationSpace p e d Q_quot)]
  [MeasurableSpace (ZkStarks.LagrangeFullLayerTwoTranscript p e M d Q_F Q_D)] (h_card : e * Q_all.card ≤ hdeg)
  (h_disjoint : ∀ q ∈ Q_all, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H) (final : Fin d)
  (h_final : ¬↑final < d - 1)
  (identities :
    ZkStarks.LagrangePaperSelectorIdentities selectors components.vanishing_polys components.selector_constants) :
  ZkStarks.lagrangeFullLayerTwoSimulatorProjectedProbabilityMeasure witnessEmbed quotientEmbed components =
    ZkStarks.lagrangeFullLayerTwoHonestProjectedProbabilityMeasure witnessEmbed quotientEmbed w components
```

Lean context:

```lean -show (name := lean_context_22_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_22_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_22_2)
#check ZkStarks.Prob.PolynomialsDegreeLt
```

```leanOutput lean_context_22_2
ZkStarks.Prob.PolynomialsDegreeLt (p : ℕ) [Fact (Nat.Prime p)] (h : ℕ) : Type
```

```lean -show (name := lean_context_22_3)
#check ZkStarks.Prob.EvaluationSpace
```

```leanOutput lean_context_22_3
ZkStarks.Prob.EvaluationSpace {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e)) : Type
```

```lean -show (name := lean_context_22_4)
#check ZkStarks.Prob.EvaluationRange
```

```leanOutput lean_context_22_4
ZkStarks.Prob.EvaluationRange {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} [Fact (e > 0)] (Q : Finset (GaloisField p e))
  (h : ℕ) : Type
```

# 23. Theorem 8 (Lagrange decomposition HVZK)

Paper statement:

The IOP from Protocol prot:deep\_ali, with quotient decomposition e:zk:quotient:lagrange instead of e:quotient:decomposition, is perfect honest-verifier zero-knowledge.

Lean statement:

```lean -show (name := lean_output_23_1)
#check ZkStarks.theorem8_lagrange_modeled_hvzk
```

```leanOutput lean_output_23_1
ZkStarks.theorem8_lagrange_modeled_hvzk (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [he : Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M d : ℕ) (_w : Fin M → Polynomial (ZMod p)) (n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D)
  (h_bound : e * n_F + n_D ≤ hdeg) (h_full_bound : e * (2 * n_F + n_D) ≤ hdeg) (h_H_nonempty : H.Nonempty)
  (h_h_pos : hdeg > 0) (g : GaloisField p e) (q : Polynomial (GaloisField p e))
  (components : Fin d → Polynomial (GaloisField p e)) (randomizers : Fin (d - 1) → Polynomial (ZMod p))
  (cosets : Fin d → Finset (ZMod p)) (selector_constants : Fin d → ZMod p)
  (facts : ZkStarks.LagrangePaperQuotientDecompositionFacts q components cosets selector_constants)
  (h_randomizer_degree : ∀ (i : Fin (d - 1)), (randomizers i).degree < ↑hdeg)
  (h_shifted_disjoint : ∀ q ∈ qs.Q_F, g * q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H)
  (h_d_pos : 0 < d) :
  ZkStarks.LagrangeFullProtocolZK p e H hdeg M d n_F n_D qs h_bound g
    (ZkStarks.lagrangeFullWitnessQuerySet g qs.Q_F qs.Q_D) (ZkStarks.lagrangeFullQuotientQuerySet qs.Q_F qs.Q_D) ⋯ ⋯
    (facts.toDecompositionData randomizers h_randomizer_degree).selectors
    (facts.toDecompositionData randomizers h_randomizer_degree).toRandomizedComponents ⋯ ⋯ h_d_pos ⋯
```

Lean context:

```lean -show (name := lean_context_23_1)
#check ZkStarks.QuerySet'
```

```leanOutput lean_context_23_1
ZkStarks.QuerySet' (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p)) (h n_F n_D : ℕ) : Type
```

```lean -show (name := lean_context_23_2)
#check ZkStarks.LagrangeFullProtocolZK
```

```leanOutput lean_context_23_2
ZkStarks.LagrangeFullProtocolZK (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) [Fact (e > 0)] (H : Finset (ZMod p))
  (hdeg M d n_F n_D : ℕ) (qs : ZkStarks.QuerySet' p e H hdeg n_F n_D) (h_bound : e * n_F + n_D ≤ hdeg)
  (g : GaloisField p e) (Q_all Q_quot : Finset (GaloisField p e))
  (witnessEmbed : ZkStarks.LagrangeFullWitnessQueryEmbedding p e g qs.Q_F Q_all qs.Q_D)
  (quotientEmbed : ZkStarks.LagrangeFullQuotientQueryEmbedding p e qs.Q_F Q_quot qs.Q_D)
  (selectors : Fin d → Polynomial (GaloisField p e)) (components : ZkStarks.RandomizedLagrangeComponents p e H hdeg d)
  (h_card : e * Q_all.card ≤ hdeg)
  (h_disjoint : ∀ q ∈ Q_all, q ∉ Finset.image (⇑(algebraMap (ZMod p) (GaloisField p e))) H) (h_d_pos : 0 < d)
  (identities :
    ZkStarks.LagrangePaperSelectorIdentities selectors components.vanishing_polys components.selector_constants) :
  Prop
```

```lean -show (name := lean_context_23_3)
#check ZkStarks.LagrangePaperQuotientDecompositionFacts
```

```leanOutput lean_context_23_3
ZkStarks.LagrangePaperQuotientDecompositionFacts {p : ℕ} [Fact (Nat.Prime p)] {e d : ℕ}
  (q : Polynomial (GaloisField p e)) (components : Fin d → Polynomial (GaloisField p e))
  (cosets : Fin d → Finset (ZMod p)) (selector_constants : Fin d → ZMod p) : Prop
```

```lean -show (name := lean_context_23_4)
#check ZkStarks.lagrangeFullWitnessQuerySet
```

```leanOutput lean_context_23_4
ZkStarks.lagrangeFullWitnessQuerySet {p : ℕ} [Fact (Nat.Prime p)] {e : ℕ} (g : GaloisField p e)
  (Q_F : Finset (GaloisField p e)) (Q_D : Finset (ZMod p)) : Finset (GaloisField p e)
```
