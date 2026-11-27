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

[comparator]: https://lean-lang.org/doc/reference/latest/ValidatingProofs/#gold-standard-comparator-and-external-checkers

In the [paper and Lean crosswalk](https://www.garillot.net/zk-in-starks-lean/),
readers can compare each paper item with its coverage status and checked Lean
declarations. `span/main.lea` contains the data for that comparison. Every live
LaTeX label and each important unlabelled claim has a status in the ledger.

## Audit entry points

The main paper-facing declarations are:

| Paper item | Primary Lean entry point | Notes |
|---|---|---|
| Lemma 1 (Extension field evaluation) | `ZkStarks.Lemmas.Evaluation` | Corrected range-valued witness-evaluation law, uniformity, witness independence, joint measures, and probability versions. |
| Lemma 2 (Decoupling Lemma) / Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) | `ZkStarks.Lemmas.Decoupling` | Mask source law, batch transcript pushforward, bounded-difference source translation, and deterministic transcript pushforward. |
| Protocol 1 (Toy IOP using FRI) / Theorem 4 | `theorem4_protocol1_toy_iop_hvzk` in `ZkStarks.Theorems.ToyIdealOracle` | Coupled witness and batch laws with oracles fixed before independent verifier coins. The simulator constructs surrogates and applies Lemma 2 before an abstract FRI continuation. |
| Protocol 3 (IOP for AIR using DEEP-ALI) / Lemma 3 (Quotient components) | `ZkStarks.Lemmas.AIRSemantics`, `ZkStarks.Prob.AIRPaper` | `Qbar` reconstruction and joint opening independence from the concrete envelope source. The reconstruction theorem takes a semantic quotient witness. |
| Protocol 3 (IOP for AIR using DEEP-ALI) / Theorem 6 | `theorem6_protocol3_hvzk` in `ZkStarks.Theorems.AIRZK` | Full linked verifier view with commitments, sampled challenges and queries, witness and quotient openings, and the Protocol 2 transcript. |
| Lemma 4 / Theorem 7 | `theorem7_canonical_opening_hvzk`, `theorem7_canonical_phase3_hvzk`, and `theorem7_canonical_phase3_hvzk_continue` in `ZkStarks.Theorems.CanonicalAIRIntegration` | The first theorem proves that the joint opening view has the same measure as the simulator view for every valid AIR witness. The second adds verifier coins and commitment encodings computed from the openings. The third allows later steps that use only the resulting Protocol 3 view. |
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
| `Layer 3` | Deterministic FRI/batching transcript maps associated with Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]). |
| `pushforward` | The measure-theoretic form of the paper's statement that applying the same deterministic transcript map to equal input distributions gives equal transcript distributions. |
| `projection` | A Lean lemma showing how a witness-plus-quotient transcript recovers its witness-query marginal. |
| `PerfectHVZKAt` | The honest measure for every valid witness equals one simulator measure. The simulator has no witness input. The definition does not require total mass one or place a bound on simulator running time. |
| `continuation` | A function from the current verifier view to the measure for the next protocol step. The honest and simulator measures use the same function. |
| `typed interface` / `paper setup` | A bundle of hypotheses that the paper quantifies over abstractly, such as the finite field `K`, splitting of `v_D(X^d)`, primitive root data, query-set safety, and quotient decomposition facts. |

Thus a Lean theorem named with `Layer 2` is not asserting a new paper theorem.
It is a formal component of Protocol 3 (IOP for AIR using DEEP-ALI) used to
prove Theorem 6. A Lean theorem named with `pushforward` is the formal version
of transporting the paper's distribution equality through a deterministic
transcript construction.

The repository deliberately stops at the paper's perfect honest-verifier
zero-knowledge claims. Separately randomized FRI laws, production hash
functions, Fiat-Shamir analysis, soundness bounds, VM-specific AIRs, and
concrete deployment parameters are outside this repository's paper-ZK scope
unless a paper theorem explicitly depends on them.

## Project layout

```text
ZkStarks/
├── ExtensionField.lean
├── Framework/
│   ├── ObservationZK.lean
│   └── Protocol3Coins.lean
├── Polynomials.lean
├── Prob.lean
├── Prob/
│   ├── AIRPaper.lean
│   └── Uniform.lean
├── Lemmas/
│   ├── AIRSatisfaction.lean
│   ├── AIRSemantics.lean
│   ├── Canonical.lean
│   ├── CanonicalMasking.lean
│   ├── Decoupling.lean
│   ├── EnvelopeDescent.lean
│   ├── Evaluation.lean
│   ├── LagrangeMasking.lean
│   ├── LagrangeDecomposition.lean
│   ├── Permutation.lean
│   ├── Protocol2Coupling.lean
│   └── ResidueDecomposition.lean
└── Theorems/
    ├── AIRZK.lean
    ├── CanonicalAIRIntegration.lean
    ├── LagrangeAIRIntegration.lean
    ├── LagrangeIdealOracle.lean
    ├── ToyIdealOracle.lean
    └── ToyZK.lean
ZkStarksCompare/              # Verso crosswalk source
paper/zk-in-starks/main.tex   # Vendored paper source
span/main.lea                 # Paper coverage ledger
scripts/check.sh              # Strict project and site gate
```

## Build and verification

You need Lean 4.36.0 and the matching Mathlib and Verso releases. To compile
every module reachable from the root import, run:

```bash
lake --wfail build ZkStarks
```

The complete check also validates the paper ledger, checks that the generated
Verso chapter is current, builds every Lean target with warnings treated as
errors, renders the multi-page site, and checks its contents and layout.

Install the vendored Span tool in a virtual environment before running this
check. The check also needs Graphviz and a TeX installation that provides
`latex` and `dvipng`. The CI workflow lists the Ubuntu packages it installs.

```bash
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install ./vendor/span-lea
scripts/check.sh
```

By default, the check removes the rendered site when it finishes. To keep a
copy for local review, pass an absent or empty output directory:

```bash
scripts/check.sh --site-output build/verso-comparison
```

Span writes its coverage reports and paper-facing dependency graph under
`build/span/`. GitHub Actions runs the same strict check and publishes the
crosswalk after changes reach `main`.
