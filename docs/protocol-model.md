# Protocol model

This specification describes the intended formalization of the paper's perfect
honest-verifier zero-knowledge arguments. The model covers the full ideal-oracle
protocol, including Protocol 2 batching and its FRI continuation.

## Honest prover and verifier view

The honest prover samples witness randomizers and computes the actual
polynomials `w_hat = w + v_H * r`. Quotient polynomials come from an
AIR-satisfying witness and the corresponding randomized constraints. Their
components satisfy the relevant decomposition identity. A quotient component
must not be assumed to depend only on the opened witness values.

Oracle polynomials are fixed before the verifier samples the challenges and
queries that follow their publication. The verifier's view contains its coins
and the permitted oracle answers. It does not reveal the full witness oracles.
An oracle must not be represented as a commitment computed from later openings.
Concrete hash functions and Merkle commitments are outside this model.

The same sampled witness polynomials supply the opening values and the DEEP
quotient batch. Theorem 4 must establish this coupling. Protocol 3 must connect
its honest quotient computation to the reconstructed opening law. For the
Lagrange decomposition, both the witness masking budget and the quotient masking
budget must be used. Its number of components is positive by construction.

## Simulator and batching

The honest-verifier simulator may presample the verifier's future queries, as
in the paper. It constructs surrogate polynomials from the required evaluation
values without receiving the original witness or a witness-matching surrogate
as a hypothesis.

The batching proof must apply Lemma 2 to the full honest and surrogate
polynomials. Conditional on the opened values, the joint law of the mask
openings and the entire batch polynomial must agree. The FRI continuation can
then act on that batch polynomial with independent randomness. A common
continuation that receives only an opening transcript does not establish this
composition on its own.

For AIR, the batch includes witness claims at both `z` and `g*z` for each DEEP
point. FFT quotient components have claims at `z^d`; canonical and Lagrange
components have claims at `z`. The simulator interpolates each oracle on its
own required points. The denominator safety condition covers every batch claim.

## Probability and library boundary

Finite protocol laws use Mathlib `PMF`. This makes total probability one part of
their type and permits composition without extra measurable-space instances.
Existing algebraic measure proofs may be connected through proved `Measure`
adapters. Any retained measure-level composition must have the measurability
and probability hypotheses needed for its intended semantics.

`Challenge` and `Solution` remain self-contained over Mathlib. Preserve their
Comparator statements and keep the challenge's intentional proof holes. Changes
to their underlying definitions require a new Comparator check. No additional
library dependency is part of this design.

## Coverage and repository scope

The ledger and Palomar metadata must describe the statements actually proved.
Opening-level lemmas remain useful intermediate results, but they do not count
as full protocol composition. Complexity remarks and partial Appendix A
identities must be classified according to their proved scope.

Remove obsolete Lean implementations only after checking their surviving
consumers and metadata anchors. Removal of the obsolete walkthrough and
Aristotle tooling is approved, including `ARISTOTLE_SUBMISSIONS.md`,
`scripts/aristotle-fetch-complete.sh`, `pyproject.toml`, `uv.lock`, and the
Aristotle ignore entries. The completed `literate-lean-expansion-plan.md` and
contradictory `span/span_notes.json` may also be removed after checking references.
Pre-existing untracked files remain outside this cleanup authorization.

Soundness bounds and Fiat-Shamir security remain outside the formalization.
The unused on-domain randomization and lookup drafts are also outside its scope.

## Supporting identities

The Qbar proof uses a descended base-field envelope and its inverse modulo the
trace vanishing polynomial. This proves the masking correction and the three
evaluation-image equalities needed for simulation. The separate bounded-kernel
identity with the squarefree Qbar vanishing polynomial is not proved. Its ledger
entry is a gap. The protocol theorems use the envelope proof instead.

The model permits any normalized continuation of the full masked batch. It
does not separately construct the paper's two FRI components or prove their
individual degree bounds. The root-construction runtime remark is documented
without a complexity proof. Appendix A covers scalar equations and local
critical-point cases, with global completeness and statistical zero knowledge
outside those results.
