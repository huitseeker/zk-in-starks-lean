module
public import VersoManual
public section
@[expose] section

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Overview" =>

The comparison covers IACR ePrint 2024/1037 using the Lean sources rooted at
`ZkStarks.lean` and the coverage ledger at `span/main.lea`. Regeneration uses
a local LaTeX source selected by `PAPER_TEX`.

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
`points` enumerates every DEEP point exactly once, and `lambda` selects the
batching challenge. `hsafe` prevents zero DEEP denominators. `continuation`
returns a PMF on the final observation type `Next`.

# AIR, FFT reconstruction, and Theorem 6

Protocol 3 adds an AIR challenge and quotient components. Begin with
`AIRConstraintSystem`, `airTraceSatisfiesOnH`, and
`AIRQuotientWitness.ofSatisfaction`. Every constraint must vanish on the trace domain.
`AIRDerivedQuotient` derives divisibility and the degree bound from this
satisfaction condition. Residue-class decomposition constructs the FFT
components from that quotient.

Lemma 3 reconstructs the component openings from witness values on an enlarged
set `Qbar`. This set includes Galois conjugates and the roots needed by the
FFT decomposition. Follow `baseFieldEnvelopePolynomial`, the Qbar correction
law, and `airPaperLayerTwoJointMeasure_witness_independent`. Then
`FFTIdeal.observe_law` identifies that reconstruction with actual honest
quotient openings. The separate exact bounded-kernel equation remains a
ledger gap; the envelope proof supplies the correction used by the protocol.

In `theorem6_protocol3_hvzk`, `air` carries selectors and constraints, `P`
contains their multivariate polynomials, `htied` connects the two presentations,
and `hrules` and `hsel` state their degree bounds. `C` counts constraints,
`g` shifts trace points, and `K` is the analysis field. Public field and query
data are in `fs` and `qs`. The witness `w` must satisfy `hw` and `hwdegree`.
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
The query points must avoid every coset, so the vanishing-polynomial factors
used to transfer masks are nonzero.

`lagrangeAIRComponents` computes the quotient and its components from the
randomized satisfying witness using `AIRDerivedQuotient.ofSatisfaction`.
The final component is
allowed the larger degree required by witness masking.
`lagrangeAIR_openings_simulator_correct` proves the opening law; then
`LagrangeIdeal.fullHonestLaw_eq_simulatorLaw` applies Lemma 2 to the actual
full polynomial family. `theorem8_lagrange_hvzk` adds the FRI continuation.

In Theorem 8, `G` is the geometry, `hcard` gives each coset size, and
`h_reduced` sets the number of components to `n + 1`. The bounds are
`2 * (e * n_F + n_D) ≤ h` and `n_F + n_D ≤ hp`. `hsafe` excludes the cosets;
`hdeep` excludes zero DEEP denominators for every witness and component claim.
Both budgets enter the opening proof before batching.

# Appendix A and scope

Appendix A explains failures of running products at critical points.
`originalRunningProduct_unsatisfiable_at_first_backward_critical_point` and
its last-point counterpart prove local contradictions. The muted constraint
agrees with the original equation at regular points and accepts the two
critical boundary cases. These scalar facts do not construct a globally
satisfying cyclic witness or prove statistical zero knowledge. The practical
cost discussion and root-construction runtime remark are documented.

The protocol model uses ideal oracles and normalized randomized
continuations. It does not prove concrete hash security, FRI soundness, or
simulator running time. The separate two-component FRI split and its
individual degree bounds are documented without a proof.

For concrete FRI and DEEP-ALI, CSLib-frontier provides a separate
[FRI development](https://github.com/cslib-community/cslib-frontier/tree/ba4d50f6c314b5b164cb63b47586627954b3dfa1/CslibFrontier/Crypto/Protocols/FRI)
and [DEEP-ALI module](https://github.com/cslib-community/cslib-frontier/blob/ba4d50f6c314b5b164cb63b47586627954b3dfa1/CslibFrontier/Crypto/Protocols/FRI/DeepALI.lean).
They prove folding, completeness, and soundness results under their stated
hypotheses. Their protocol interfaces differ from ours; no correspondence or
composition with the HVZK theorems is proved here.

The ledger tracks 56 items, with 45 checked entries and 10 documented entries.
The remaining entry, `align:eq-air-qbar-randomizer-kernel`, is the bounded-kernel
gap. Formal coverage is 45/46, counting checked rows among checked or gap rows.
The fraction does not measure how much of each mathematical claim is proved.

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
