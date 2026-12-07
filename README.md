# ZK in STARKs: Lean 4 Formalization

This repository formalizes the perfect honest-verifier zero-knowledge arguments
from Haböck and Kindi, [**"A note on adding zero-knowledge to
STARK"**](https://eprint.iacr.org/2024/1037).

The scope is deliberately narrow. The project tracks the paper's ZK
distributional claims and the algebraic/probabilistic lemmas needed for those
claims. It is not a production STARK implementation, a Fiat-Shamir proof, a
soundness analysis, or a concrete parameter-selection project.

The proved formalization contains no explicit `sorry`s. `Challenge.lean` has two
deliberate placeholders for [Lean's Comparator][comparator], and `Solution.lean`
supplies their checked proofs.

The Comparator challenge states the witness-independence part of Lemma 1
directly over Mathlib, within Palomar's challenge size limit. `Solution.lean`
proves those statements through the full `ZkStarks` library. The library also
formalizes the protocol results in Theorems 4, 6, 7, and 8.

[comparator]: https://lean-lang.org/doc/reference/latest/ValidatingProofs/#gold-standard-comparator-and-external-checkers

In the [paper and Lean crosswalk](https://www.garillot.net/zk-in-starks-lean/),
readers can compare each paper item with its coverage status and checked Lean
declarations. `span/main.lea` contains the data for that comparison. Every live
LaTeX label and each important unlabelled claim has a status in the ledger.

## Audit entry points

The main paper-facing declarations are:

| Paper item | Primary Lean entry point | Notes |
|---|---|---|
| Lemma 1 (Extension field evaluation) | `ZkStarks.Lemmas.Evaluation` | Range-valued uniformity and joint witness independence on both query sets under the mixed query budget. |
| Lemma 2 (Decoupling Lemma) / Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) | `ZkStarks.Lemmas.Protocol2Claims`, `ZkStarks.Framework.IdealOraclePMF` | Claim-specific quotient batching, bounded mask translation, simulator interpolation, and normalized randomized continuation. |
| Protocol 1 (Toy IOP using FRI) / Theorem 4 | `theorem4_protocol1_toy_iop_hvzk` in `ZkStarks.Theorems.ToyIdealOracle` | Coupled witness and batch laws with oracles fixed before independent verifier coins. The simulator constructs surrogates and applies Lemma 2 before an abstract FRI continuation. |
| Protocol 3 (IOP for AIR using DEEP-ALI) / Lemma 3 (Quotient components) | `ZkStarks.Lemmas.AIRSemantics`, `ZkStarks.Theorems.FFTAIRIntegration` | `Qbar` reconstruction equals honest openings of the quotient and residue components computed from an AIR-satisfying randomized witness. |
| Protocol 3 (IOP for AIR using DEEP-ALI) / Theorem 6 | `theorem6_protocol3_hvzk` in `ZkStarks.Theorems.AIRZK` | Staged ideal-oracle view, full claim-specific batch, and normalized randomized FRI continuation. |
| Lemma 4 / Theorem 7 | `theorem7_canonical_opening_hvzk` in `ZkStarks.Theorems.CanonicalAIRIntegration` and `theorem7_canonical_hvzk` in `ZkStarks.Theorems.CanonicalIdealOracle` | Actual AIR quotient blocks and their masks supply the joint opening law and full batch. The staged ideal-oracle theorem applies Lemma 2 before an abstract FRI continuation. |
| Lemma 5 / Theorem 8 | `lagrangeAIR_openings_simulator_correct` and `theorem8_lagrange_hvzk` in `ZkStarks.Theorems.LagrangeAIRIntegration` and `ZkStarks.Theorems.LagrangeIdealOracle` | Actual AIR quotient construction, cross-family Lagrange masking, and coupled full-batch simulation. Oracle families precede their relevant verifier choices. |

## Paper-level hypotheses

Some assumptions remain as quantified theorem inputs because the paper also
states them abstractly.

- Protocol 3 uses `AIRPaperFieldSetup` for the paper's finite field `K`, the
  splitting of `v_D(X^d)`, and the primitive root data.
- Protocol 3 uses `AIRPaperQuerySetSetup` for paper-safe query-set cardinality
  and domain assumptions.
- The Lagrange path uses `LagrangeCosetGeometry` for public disjoint domains
  and normalized product-form selectors. It computes the quotient components
  by interpolation and division, including the enlarged final component.

These packages mirror the paper. They do not instantiate a specific field,
sampler, VM, or deployment.

## Terminology bridge

The Lean development uses some implementation terms that are not paper
terminology. They are proof-engineering devices for stating the paper's
distribution-equality arguments precisely.

| Lean term | Paper meaning |
|---|---|
| `Layer 1` | Witness-evaluation part of the queried transcript, proved using Lemma 1 (Extension field evaluation). |
| `Layer 2` | Witness-plus-quotient queried transcript for Protocol 3 (IOP for AIR using DEEP-ALI), including Lemma 3 (Quotient components). |
| `Qbar` | The query set enlarged by Galois conjugates and roots needed to reconstruct the FFT quotient components. |
| `pushforward` | The measure-theoretic form of the paper's statement that applying the same deterministic transcript map to equal input distributions gives equal transcript distributions. |
| `projection` | A Lean lemma showing how a witness-plus-quotient transcript recovers its witness-query marginal. |
| `PMF` | Mathlib's discrete probability law, with total mass one built into its type. Measure adapters connect it to the existing algebraic proofs and Comparator boundary. |
| `PerfectHVZKAt` | The honest PMF for every valid witness equals one simulator PMF. The simulator has no witness input. No running-time bound is proved. |
| `continuation` | A function from the full batch and permitted openings to a PMF for later verifier observations. Both experiments use the same function, allowing independent FRI randomness. |
| `typed interface` / `paper setup` | A bundle of public hypotheses, such as splitting of `v_D(X^d)`, primitive root data, and query-set safety. Quotients and their components are computed from the honest witness. |

Thus a Lean theorem named with `Layer 2` is not asserting a new paper theorem.
It is a formal component of Protocol 3 (IOP for AIR using DEEP-ALI) used to
prove Theorem 6. A Lean theorem named with `pushforward` is the formal version
of transporting the paper's distribution equality through a deterministic
transcript construction.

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

The curated ledger has 56 entries, with 45 checked and 10 documented.
The remaining entry is a gap, tracked as `align:eq-air-qbar-randomizer-kernel`.
The gap is the exact bounded-kernel identity for `Qbar`; the protocol proof
uses a descended envelope instead. Root-construction complexity is documented
without a runtime proof. Appendix A proves scalar equations and local critical
cases, without global completeness or statistical zero knowledge. The site
reports native Span diagnostics separately because its environment inventory
and the curated support rows have different denominators.

The model permits a normalized continuation of the full masked batch. It does
not separately construct the paper's two FRI components or prove their
individual degree bounds.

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
│   ├── AIRPaper.lean
│   ├── Finite.lean
│   └── Uniform.lean
├── Lemmas/
│   ├── AIRFieldMap.lean
│   ├── AIRSatisfaction.lean
│   ├── AIRSemantics.lean
│   ├── AIRSemantics/
│   │   ├── AmbientField.lean
│   │   └── QueryEnvironment.lean
│   ├── Canonical.lean
│   ├── CanonicalMasking.lean
│   ├── Decoupling.lean
│   ├── EnvelopeDescent.lean
│   ├── Evaluation.lean
│   ├── LagrangeMasking.lean
│   ├── LagrangeDecomposition.lean
│   ├── Permutation.lean
│   ├── Protocol2Claims.lean
│   └── ResidueDecomposition.lean
└── Theorems/
    ├── AIRZK.lean
    ├── CanonicalAIRIntegration.lean
    ├── CanonicalIdealOracle.lean
    ├── FFTAIRIntegration.lean
    ├── FFTIdealOracle.lean
    ├── LagrangeAIRIntegration.lean
    ├── LagrangeIdealOracle.lean
    └── ToyIdealOracle.lean
ZkStarksCompare/              # Verso crosswalk source
span/main.lea                 # Paper coverage ledger
scripts/check.sh              # Strict project and site gate
```

## Build and verification

You need Lean 4.36.0 and the matching Mathlib and Verso releases. To compile
every module reachable from the root import, run:

```bash
lake --wfail build ZkStarks
```

The complete check builds every Lean target with warnings treated as errors,
renders the multi-page Verso site, and checks its contents and layout.
Node.js is needed to validate the site's bundled KaTeX. CI builds the
checked-in comparison chapter without the paper source.

Paper validation and chapter regeneration are optional local steps. Set
`PAPER_TEX=/path/to/main.tex` to a local LaTeX source for IACR ePrint 2024/1037,
or keep it at the default untracked path `paper/zk-in-starks/main.tex`.
When the source exists, the check validates the ledger and verifies that the
generated chapter is current. Local regeneration also needs Graphviz, a TeX
installation with `latex` and `dvipng`, and the vendored Span tool:

```bash
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install ./vendor/span-lea
scripts/check.sh
```

Span must be on `PATH`, or set `SPAN=/path/to/span` when running the scripts.
The generator does not search a home-directory virtual environment.

By default, the check removes the rendered site when it finishes. To keep a
copy for local review, pass an absent or empty output directory:

```bash
scripts/check.sh --site-output build/verso-comparison
```

Span writes its coverage reports and paper-facing dependency graph under
`build/span/`. GitHub Actions runs the same strict check and publishes the
crosswalk after changes reach `main`.
