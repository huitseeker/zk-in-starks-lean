# ZK in STARKs: Lean 4 Formalization

The Lean library formalizes the proofs of perfect honest-verifier zero
knowledge in V2 of *Adding Zero-Knowledge to Small-Field STARKs*
(revision `46ed3200b361eea9f964b80d44febc9551da71ad`). The original source for the
Lemma 1 challenge is Haböck and Kindi's [*A note on adding zero-knowledge to
STARK*](https://eprint.iacr.org/2024/1037). [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000010)
records the earlier Lean revision `a666083cc52d36728239731444465d870b023c97`.

The V2 [Comparator challenge](ChallengeV2.lean) states Theorem 6 and
Lemmas 1–3 directly over Mathlib. [Lean's Comparator][comparator] checks
these statements against the proofs exported by `ZkStarks`. It also checks
seven supporting lemmas used to define the prover and simulator. Only
the two challenge files contain intentional `sorry` placeholders.

[comparator]: https://lean-lang.org/doc/reference/latest/ValidatingProofs/#gold-standard-comparator-and-external-checkers

The [deployed comparison](https://www.garillot.net/zk-in-starks-lean/)
follows the published branch. Build the branch locally for the V2
comparison. Its ledger in `span/main.lea` pairs each live LaTeX label and
significant unlabelled claim with a scope note and coverage status.

## Audit entry points

The following declarations connect the protocol statements to the library.

| Paper item | Primary Lean entry point | Notes |
|---|---|---|
| Lemma 1 (Extension field evaluation) | `ZkStarks.Lemmas.Evaluation` | Range-valued uniformity and joint witness independence on both query sets under the mixed query budget. |
| Lemma 2 (Decoupling Lemma) / Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) | `ZkStarks.Lemmas.Protocol2Claims`, `ZkStarks.Framework.IdealOraclePMF` | Claim-specific quotient batching, bounded mask translation, simulator interpolation, and normalized randomized continuation. |
| Protocol 1 (Toy IOP using FRI) / Theorem 4 | `theorem4_protocol1_toy_iop_hvzk` in `ZkStarks.Theorems.ToyIdealOracle` | Coupled witness and batch laws with oracles fixed before independent verifier coins. The simulator constructs surrogates and applies Lemma 2 before an abstract FRI continuation. |
| Protocol 3 / Lemma 3 | `Residue.openings` in `ZkStarks.Theorems.ResidueAIR` | Uniform trace residues determine direct openings and the actual derived quotient components by Equation (6). |
| Protocol 3 (IOP for AIR using DEEP-ALI) / Theorem 6 | `theorem6_protocol3_hvzk` in `ZkStarks.Theorems.AIRZK` | Staged ideal-oracle view, full claim-specific batch, and normalized randomized FRI continuation. |
| Lemma 4 / Theorem 7 | `theorem7_canonical_opening_hvzk` in `ZkStarks.Theorems.CanonicalAIRIntegration` and `theorem7_canonical_hvzk` in `ZkStarks.Theorems.CanonicalIdealOracle` | Actual AIR quotient blocks and their masks supply the joint opening law and full batch. The staged ideal-oracle theorem applies Lemma 2 before an abstract FRI continuation. |
| Lemma 5 / Theorem 8 | `lagrangeAIR_openings_simulator_correct` and `theorem8_lagrange_hvzk` in `ZkStarks.Theorems.LagrangeAIRIntegration` and `ZkStarks.Theorems.LagrangeIdealOracle` | Actual AIR quotient construction, cross-family Lagrange masking, and coupled full-batch simulation. Oracle families precede their relevant verifier choices. |
| Corollary 1 | `Auxiliary.fixed_challenge`, `Auxiliary.twoRounds_eq` and `Auxiliary.twoRounds_protocol3_hvzk` | Theorem 6 extends to two rounds of masking when the augmented trace satisfies the constraints for every value of the challenge type. |
| Corollary 2 and FFT coordinates | `Coordinates.canonical_hvzk`, `Coordinates.lagrange_hvzk`, `Coordinates.extra_hvzk` and `Coordinates.fft_hvzk` | The simulator matches the requested coordinate openings and the full batch for each decomposition. |
| Appendix A | `mutedRunningProduct_complete` and `visibleAbort_distance` | Cyclic interpolation under equal products and the probability of a distinguishable abort under a common coupling. |

## Paper-level hypotheses

For Protocol 3, `Residue.Domain` records shift stability of H and D,
closure of H under d-th powers and disjointness. The generator is nonzero
and d is positive. `Residue.Queries` requires `z ∉ D`, `z^d ∉ D ∪ H^d` and
FRI points in D. These facts imply batch separation and coprimality of the
trace vanishing polynomial with the descended envelope. Its degree fits
`2d(e n_F + n_D) + n_D ≤ h` even if factors repeat. Zero and coincident
powers cause no ambiguity in a remainder, including when p divides d.

Theorem 4 allows independent draws with replacement. The verifier can
keep all draws in its coins. Equation (2) batches each distinct point
once per polynomial. `IdealOraclePMF.firstOccurrence` enumerates the
points in order of first appearance. `Protocol1Ideal.batch_eq_sum`
proves the formula for any public enumeration of the query set.

The AIR protocols in Theorems 6, 7 and 8 still allow repeated claims.
`IdealOraclePMF.ordered` retains each draw for batching while the opening
bounds count distinct points.

For `N = |H|` and `b = ceil((d+1)h/d)`, the common strict degree bounds k
are `N+h` for Protocol 1, `N+b` for FFT, `N+b+hp` for canonical blocks
and `N+max((d+1)h,hp)` for Lagrange. `BatchSplit.masked` needs
`k-1 ≤ 2N` for both parts to have degree below N. `BatchSplit.law` retains
the mask openings alongside the two first-fold reads.

Disjoint Lagrange cosets allow at most one vanishing factor at a point.
The corresponding selector then fixes that component. The remaining
mask translations preserve the joint law even on a coset. Section 6 of V2
describes the older ePrint proofs, including distinct nonzero samples,
root recovery, coset avoidance and scalar running-product facts. The
historical splitting-field lemmas remain available separately.

The protocol theorems prove perfect honest-verifier zero knowledge in an
ideal-oracle model. The full honest polynomials supply both openings and
batching, and are fixed before their relevant verifier coins. Lemma 2 compares
the batch with interpolating surrogates constructed by the simulator. The model
permits an arbitrary normalized randomized FRI continuation of that full batch.
Concrete FRI folding and soundness, hash security, Fiat-Shamir analysis,
VM-specific AIRs, and deployment parameters remain outside the scope.

For a separate formalization of concrete FRI and DEEP-ALI, see
CSLib-frontier's [FRI development][cslib-fri] and [DEEP-ALI module][cslib-deep-ali].
These cover folding, completeness, and soundness under their stated hypotheses.
They use separate protocol interfaces. This repository does not prove a
correspondence or compose its HVZK theorems with those results.

[cslib-fri]: https://github.com/cslib-community/cslib-frontier/tree/ba4d50f6c314b5b164cb63b47586627954b3dfa1/CslibFrontier/Crypto/Protocols/FRI
[cslib-deep-ali]: https://github.com/cslib-community/cslib-frontier/blob/ba4d50f6c314b5b164cb63b47586627954b3dfa1/CslibFrontier/Crypto/Protocols/FRI/DeepALI.lean

## Coverage

The ledger covers 52 labels and 17 unlabelled claims. Of its 69 rows, 56
are checked within their stated scope, ten are documented and three are
excluded.

For Corollary 1, `Auxiliary.expand_degree` proves that expanding the
constraints in a fixed basis cannot increase their total degree.
`Auxiliary.satisfies_iff` proves that the expanded trace satisfies the
base-field constraints exactly when the original constraints vanish on H.

For Corollary 2 the verifier can request component coordinates at each
DEEP point alone or at both the point and its shift. The simulator uses
conjugates internally. It returns only the requested values and the batch
along with the verifier coins. The FFT variant opens coordinates at powered
DEEP points and keeps the witness budget from Protocol 3.

The visible-abort calculation assumes the same completed view on success.
It concerns a single execution with a uniform challenge. Simulator runtime,
the logarithmic derivative variant and permutation soundness remain outside
the checked claims. Native Span diagnostics use a separate inventory.

## Project layout

```text
ZkStarks/
├── ExtensionField.lean
├── Framework/
│   ├── AIRBatchClaims.lean
│   ├── FFTBatchClaims.lean
│   ├── ObservationZK.lean
│   └── IdealOraclePMF.lean
├── Polynomials.lean
├── Prob.lean
├── Prob/
│   ├── Finite.lean
│   ├── Residues.lean
│   └── Uniform.lean
├── Lemmas/
│   ├── AIRSatisfaction.lean
│   ├── AIRSemantics.lean
│   ├── AIRSemantics/
│   │   ├── AmbientField.lean
│   │   └── QueryEnvironment.lean
│   ├── BatchSplit.lean
│   ├── Canonical.lean
│   ├── CanonicalMasking.lean
│   ├── CoordinateOpenings.lean
│   ├── Decoupling.lean
│   ├── ExtraQuotient.lean
│   ├── EnvelopeDescent.lean
│   ├── Evaluation.lean
│   ├── LagrangeMasking.lean
│   ├── LagrangeDecomposition.lean
│   ├── Permutation.lean
│   ├── Protocol2Claims.lean
│   ├── ResidueDecomposition.lean
│   ├── ResidueOpenings.lean
│   └── ResidueQueries.lean
└── Theorems/
    ├── AIRZK.lean
    ├── Auxiliary.lean
    ├── AuxiliaryExpansion.lean
    ├── CanonicalAIRIntegration.lean
    ├── CanonicalIdealOracle.lean
    ├── CoordinateBatch.lean
    ├── CoordinateComponents.lean
    ├── CoordinateFFT.lean
    ├── CoordinateProtocol.lean
    ├── FFTAIRIntegration.lean
    ├── FFTIdealOracle.lean
    ├── LagrangeAIRIntegration.lean
    ├── LagrangeIdealOracle.lean
    ├── ResidueAIR.lean
    ├── RunningProduct.lean
    └── ToyIdealOracle.lean
ZkStarksCompare/              # Verso crosswalk source
span/main.lea                 # Paper coverage ledger
scripts/check.sh              # Strict project and site gate
```

## Build and verification

You need Lean 4.36.0 and the matching Mathlib and Verso releases. To compile
every module reachable from the root import, run the strict build.

```bash
lake --wfail build ZkStarks
```

The complete check builds the proofs and site generator with warnings treated
as errors. It builds the challenges separately to allow their placeholders,
then renders the multi-page Verso site and checks its contents and layout.
Node.js is needed to validate the site's bundled KaTeX. CI builds the
checked-in comparison chapter without the paper source.

Follow the [Span instructions](span/README.md) to populate the ignored
`paper/v2/` directory and set `PAPER_TEX`. Without the source the gate
skips validation and regeneration. Local regeneration needs Graphviz, a TeX
installation with `latex` and `dvipng`, and the vendored Span tool.

```bash
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install ./vendor/span-lea
scripts/check.sh
```

Span must be on `PATH`, or set `SPAN=/path/to/span` when running the scripts.
The generator does not search a home-directory virtual environment.

By default, the check removes the rendered site when it finishes. To keep a
copy for local review, pass an absent or empty output directory.

```bash
scripts/check.sh --site-output build/verso-comparison
```

Span writes its coverage reports and paper-facing dependency graph under
`build/span/`. GitHub Actions runs the same strict check and publishes the
crosswalk after changes reach `main`.

## Comparator

To compare the V2 statements and replay the proofs on Linux with Bubblewrap,
run the following command. The manual Palomar preflight uses the same
[configuration](comparator-v2.json).

```bash
lake comparator --config comparator-v2.json
```

For the original Lemma 1 witness-independence pair, run `lake comparator`.
That command uses [comparator.json](comparator.json), [Challenge.lean](Challenge.lean)
and [Solution.lean](Solution.lean).
