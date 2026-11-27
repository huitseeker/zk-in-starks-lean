module
public import VersoManual
public section
@[expose] section

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Overview" =>

The comparison reads the paper source at `paper/zk-in-starks/main.tex`, the
Lean sources rooted at `ZkStarks.lean`, and the coverage ledger at
`span/main.lea`.

The reader-facing paper and formalization view is generated in
`ZkStarksCompare/Literate.lean`. Its paper fragments, coverage status, source
locations, scope notes, and Lean declaration signatures all come from the
paper source and ledger. Live `#check` commands supply the declaration
signatures.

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
the verifier sees in one run. `PerfectHVZKAt` states that this measure equals
one simulator measure for every valid witness. The simulator has no witness
input.

The proof can be read in this order:

1. `canonicalPolynomialMaskLaw_eq_of_sum_eq` proves that two component families
   with the same aggregate openings have the same masked opening measure.
2. `CanonicalAIRDecomposition.ofSatisfaction` connects the AIR relation to the
   aggregate quotient openings.
3. `canonicalAIR_transcript_simulator_correct` combines the witness masking and
   quotient masking results into one joint opening measure.
4. `theorem7_canonical_opening_hvzk` states that measure equality with
   `PerfectHVZKAt`.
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

Span writes its alignment table, reading order, coverage statistics, and
paper-facing dependency graph under `build/span/`. The graph directory also
contains the rendered PDF and edge-provenance data.

Run the strict gate before committing a ledger, Lean, or documentation change.
It validates the inventory, detects stale generated text, compiles all targets
without warnings, renders the complete site, and checks its links and layout.

```
scripts/check.sh
```

To keep a rendered site after the check, provide an empty output directory.

```
scripts/check.sh --site-output build/verso-comparison
```
