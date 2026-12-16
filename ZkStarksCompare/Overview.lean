module
public import VersoManual
public section
@[expose] section

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Overview" =>

The comparison follows V2 of *Adding Zero-Knowledge to Small-Field STARKs*
(revision `46ed3200b361eea9f964b80d44febc9551da71ad`). The original
[ePrint 2024/1037](https://eprint.iacr.org/2024/1037) remains the source of
the [Palomar Lemma 1 challenge](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000010).
The library starts at `ZkStarks.lean`. The comparison uses `span/main.lea`
and a local manuscript selected by `PAPER_TEX`.

The reader-facing paper and formalization view is generated in
`ZkStarksCompare/Literate.lean`. Its paper fragments, coverage status, source
locations, scope notes, and Lean declarations come from the paper source and
ledger. Live `#check` commands supply theorem signatures; `#print` shows the
fields of structures and the bodies of definitions returning `Type` or `Prop`.

Theorem numbers follow the paper. Its theorems and remarks share a counter,
so Theorems 4, 6, 7, and 8 are the four protocol results. Lemmas have their own
counter. Section numbers in this manual describe its navigation.

# Witness masking and Protocols 1 and 2

Start with `lemma1_extension_field_evaluation`. Here `p` is the base-field
characteristic, `e` is the extension degree, `H` is the trace domain, `h` is
the witness-mask degree budget, and `M` is the number of witness columns.
`Q_F` contains extension-field queries and `Q_D` contains base-field queries.
The bound `e * n_F + n_D ≤ h` pays for both. The conclusion combines
range-valued uniformity for each column with joint witness independence.
The range restriction follows the paper: base-field polynomials have dependent
values at Galois-conjugate points.

Protocol 1 samples actual polynomials `w_hat = w + v_H * r`. The openings and
Protocol 2 batch come from that same polynomial family. Read
`Protocol1Ideal.honestLaw` and `Protocol1Ideal.simulatorLaw` beside
`theorem4_protocol1_toy_iop_hvzk`. The simulator samples the opening law without
the witness and constructs interpolating surrogate polynomials.

For Lemma 2, `protocol2ClaimMaskLaw_eq` proves that changing full polynomials
without changing the permitted claims preserves the joint mask-opening and
batch law. `IdealOraclePMF.honestLaw_eq_simulatorLaw` then composes that result
with an opening simulator. Protocol 2's mask `R` is sampled before batching
randomness. The continuation receives the entire masked batch and permitted
openings, so it can use fresh randomness for later FRI observations.

In Theorem 4, `Coins` is the type of verifier choices, `coins` is their PMF,
`points` preserves every draw in order, including repeats, and `lambda` selects the
batching challenge. `hsafe` prevents zero DEEP denominators. `continuation`
returns a PMF on the final observation type `Next`.

The same distinction applies in Theorems 6, 7 and 8. A tuple of independent
uniform draws can be part of the coins. `IdealOraclePMF.ordered` maps it onto
its distinct support. Opening bounds count that support. The batch includes
each occurrence with the weight given by the public claim order.

For a common strict degree bound $`k`, `BatchSplit.masked` splits the batch
when $`k-1 \le 2|H|`. `BatchSplit.law` keeps the mask readings together
with both first-fold polynomials evaluated at any requested positions.
Writing $`N=|H|` and $`b=\lceil(d+1)h/d\rceil`, the four values of
$`k` are $`N+h`, $`N+b`, $`N+b+h_p` and
$`N+\max((d+1)h,h_p)`, respectively.

# AIR, residue reconstruction, and Theorem 6

Protocol 3 adds an AIR challenge and quotient components. Begin with
`AIRConstraintSystem`, `airTraceSatisfiesOnH`, and
`AIRQuotientWitness.ofSatisfaction`. Every constraint must vanish on the trace domain.
`AIRDerivedQuotient` derives divisibility and the degree bound from this
satisfaction condition. Residue-class decomposition constructs the FFT
components from that quotient.

Equation (6) identifies the coefficients of the remainder modulo
$`X^d-y` with the components evaluated at $`y`. For DEEP queries use
$`y=z^d`. For FRI queries use $`y=x`. `Residue.uniform` samples a joint
law in the quotient by a descended envelope. The envelope can have repeated
factors. `Residue.shift` supplies the second row from the factor at
$`g^d y`. The trace vanishing polynomial is invertible modulo the envelope,
so `Residue.recover_eq` recovers the honest component values by division.
`Residue.openings` assembles the joint law, including the direct trace reads.

In `theorem6_protocol3_hvzk`, `air` carries selectors and constraints, `P`
contains their multivariate polynomials, `htied` connects the two presentations,
and `hrules` and `hsel` state their degree bounds. `C` counts constraints,
`g` shifts trace points, and `dom` records the public domain properties.
The query conditions `qs` exclude $`z\in D` and $`z^d\in D\cup H^d`.
They give both denominator separation and coprimality. The proof allows
zero, coincident powers and characteristic dividing d. The witness `w`
must satisfy `hw` and `hwdegree`.
The mask bound is `2 * air.reducedDegree * (e * n_F + n_D) + n_D ≤ h`.

The honest law fixes the witness oracles before the AIR challenge `early`,
then computes the quotient oracles before later `coins`. Lemma 2 includes
witness claims at both `z` and `g*z`, and FFT component claims at `z^d`.
Theorem 6 compares the resulting batch laws before a PMF continuation.

# Canonical decomposition reading guide

The paper uses canonical decomposition to split one AIR quotient polynomial
into smaller component polynomials. Lemma 4 says that the verifier learns no
more from the opened components than it learns from their weighted sum. Theorem
7 uses this fact in the zero-knowledge proof.

The Lean proof uses the following terms. An *opening* is a polynomial value at
a point chosen by the verifier. The *aggregate quotient opening* is the
weighted sum of all component openings at that point. An *adjacent mask* adds a
random polynomial to one component and subtracts the matching weighted value
from the next component. The weighted sum stays fixed. The *joint opening
measure* is the probability measure of all witness and quotient openings that
the verifier sees in one run. `PerfectHVZKAt` equates the honest and simulator
PMFs for every valid witness. Measure adapters connect the opening proofs to
these finite laws. The simulator has no witness input.

For Theorem 7, `n + 1` is the number of quotient components and `hp` is the
quotient-mask degree budget. `hbudget` pays for witness queries at both
`z` and `g*z`; `hpbudget` pays for quotient queries. `constraintPoly`,
`h_tied`, `h_rules`, and `h_sel` connect AIR semantics to the computed quotient.

The proof can be read in this order:

1. `canonicalPolynomialMaskLaw_eq_of_sum_eq` proves that two component families
   with the same aggregate openings have the same masked opening measure.
2. `CanonicalAIRDecomposition.ofSatisfaction` connects the AIR relation to the
   aggregate quotient openings.
3. `canonicalAIR_transcript_simulator_correct` combines the witness masking and
   quotient masking results into one joint opening measure.
4. `theorem7_canonical_opening_hvzk` packages the opening law as a PMF
   equality using `PerfectHVZKAt`.
5. `CanonicalIdeal.polynomials_degree` derives the full oracle degree bound
   from the AIR rules and the ceiling-sized quotient blocks.
6. `IdealOraclePMF.honestLaw_eq_simulatorLaw` constructs surrogates and applies
   Lemma 2 to the coupled full batch law.
7. `theorem7_canonical_hvzk` includes the staged verifier coins and an abstract
   FRI continuation of that batch.

The ideal-oracle theorems fix the witness before the AIR challenge and the
quotient oracles before later verifier choices. Both source laws have total
probability one. A probability-valued continuation receives the entire masked
batch and the permitted openings. The Lagrange theorem uses the same
composition argument with a separate cross-family masking proof. Concrete
Merkle security and FRI soundness remain outside this model.

# Lagrange decomposition and Theorem 8

Lemma 5 replaces coefficient blocks with components selected on disjoint
cosets. `LagrangeCosetGeometry` records these public cosets and normalized
selectors. `lagrangePolynomialMaskLaw_eq_of_sum_eq` uses Mathlib interpolation
to compare different component families with the same weighted total.
At a coset hit only one vanishing factor can be zero. The weighted total
fixes that component. `lagrangeMaskValues_transitive` uses the other
components and the compensating mask to translate between equal totals.

`lagrangeAIRComponents` computes the quotient and its components from the
randomized satisfying witness using `AIRDerivedQuotient.ofSatisfaction`.
The final component is
allowed the larger degree required by witness masking.
`lagrangeAIR_openings_simulator_correct` proves the opening law; then
`LagrangeIdeal.fullHonestLaw_eq_simulatorLaw` applies Lemma 2 to the actual
full polynomial family. `theorem8_lagrange_hvzk` adds the FRI continuation.

In Theorem 8, `G` is the geometry, `hcard` gives each coset size, and
`h_reduced` sets the number of components to `n + 1`. The bounds are
`2 * (e * n_F + n_D) ≤ h` and `n_F + n_D ≤ hp`.
`hdeep` excludes zero DEEP denominators for every witness and component claim.
Both budgets enter the opening proof before batching.

# Challenge-dependent columns and coordinates

For Corollary 1, `Auxiliary.expand` substitutes basis coordinates for the
auxiliary variables in both rows. `Auxiliary.expand_degree` bounds the
total degree of each resulting constraint. `Auxiliary.satisfies_iff` proves
that the original and expanded constraints agree on which traces satisfy them.

`Auxiliary.fixed_challenge` uses Theorem 6 on a satisfying
augmented trace. `Auxiliary.twoRounds_eq` combines laws over the support
of the public challenge. `Auxiliary.twoRounds_protocol3_hvzk` applies both
results to Protocol 3. It assumes a satisfying augmented trace for every
value of the challenge type. The number of columns and the masking budget
are fixed beforehand.

Corollary 2 distinguishes interpolation on the conjugate closure from witness
reduction on its union with the shifted closure. For shifted coordinate
claims the latter can include a second shift. `Coordinates.row_counts` counts
those rows. `LagrangeCosetGeometry.extra_identity` represents Equation (18)
by an empty last interpolation set. Here the degree bound is
$`\max(N+h,N+h_p,(d+1)h)`.

Each component supplies one oracle per basis coordinate. The simulator
interpolates on the conjugate closure and returns only the requested values.
`Coordinates.canonical_hvzk`, `Coordinates.lagrange_hvzk` and
`Coordinates.extra_hvzk` prove equality of the verifier views for both query
patterns, including the masked batch and a common randomized continuation.
`Coordinates.fft_hvzk` uses the same witness budget as Protocol 3. It opens
the component coordinates at $`z^d` for DEEP and at $`x` for FRI.

# Appendix A and scope

Appendix A explains failures of running products at critical points.
`originalRunningProduct_unsatisfiable_at_first_backward_critical_point` and
its last-point counterpart prove local contradictions. The muted constraint
agrees with the original equation at regular points and accepts the two
critical boundary cases. `mutedRunningProduct_complete` interpolates a
global cyclic witness from product equality on distinct nodes.
`visibleAbort_distance` gives the exact probability of the bad set as
the distance for a visible abort under a uniform challenge, assuming
identical completed views on success.

Section 6 describes the earlier ePrint formalization. Its account of root
recovery, distinct nonzero samples, coset avoidance and local boundary
facts predates these proofs. The model still leaves simulator running
time, concrete FRI soundness and Fiat-Shamir security outside its scope.

For concrete FRI and DEEP-ALI, CSLib-frontier provides a separate
[FRI development](https://github.com/cslib-community/cslib-frontier/tree/ba4d50f6c314b5b164cb63b47586627954b3dfa1/CslibFrontier/Crypto/Protocols/FRI)
and [DEEP-ALI module](https://github.com/cslib-community/cslib-frontier/blob/ba4d50f6c314b5b164cb63b47586627954b3dfa1/CslibFrontier/Crypto/Protocols/FRI/DeepALI.lean).
They prove folding, completeness, and soundness results under their stated
hypotheses. Their protocol interfaces differ from ours; no correspondence or
composition with the HVZK theorems is proved here.

The ledger tracks 69 items. Lean checks all 56 rows in the formal coverage
fraction within the scope stated beside each row. Ten documented and three
excluded rows sit outside that fraction.

# Terminology and verification

An *opening* is a polynomial value at a queried point. A *pushforward* applies
a deterministic observation function to a probability law. A *projection*
forgets part of a transcript. `PMF` is Mathlib's discrete probability law;
normalization is part of its type. `PerfectHVZKAt` equates one honest PMF per
valid witness with a single simulator PMF that has no witness input.

`Layer 1` refers to witness openings and `Layer 2` to witness-plus-quotient
openings. These names identify intermediate proofs. A *continuation* maps the
current full batch and permitted observations to a PMF for later observations.
Measure adapters connect the finite laws to algebraic counting proofs and
the unchanged Comparator boundary.

Local Span regeneration writes its alignment table and reading order under
`build/span/`, along with coverage statistics and the paper-facing dependency
graph. The graph directory also contains the rendered PDF and edge-provenance data.

Run the strict gate before committing a ledger, Lean, or documentation change.
When the local paper source exists, the gate validates the inventory and detects
stale generated text. It always compiles all targets without warnings, renders
the complete site, and checks its links and layout.

```
scripts/check.sh
```

To keep a rendered site after the check, provide an empty output directory.

```
scripts/check.sh --site-output build/verso-comparison
```
