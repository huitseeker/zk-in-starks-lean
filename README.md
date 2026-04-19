# ZK in STARKs: Lean 4 Formalization

This repository formalizes the perfect honest-verifier zero-knowledge arguments
from Haböck and Kindi, **"A note on adding zero-knowledge to STARK"**.

The scope is deliberately narrow. The project tracks the paper's ZK
distributional claims and the algebraic/probabilistic lemmas needed for those
claims. It is not a production STARK implementation, a Fiat-Shamir proof, a
soundness analysis, or a concrete parameter-selection project.

There are no explicit `sorry`s in the Lean sources.

## Audit Entry Points

The main paper-facing declarations are:

| Paper item | Primary Lean entry point | Notes |
|---|---|---|
| Lemma 1 (Extension field evaluation) | `ZkStarks.Lemmas.Evaluation` | Corrected range-valued witness-evaluation law, uniformity, witness independence, joint measures, and probability versions. |
| Lemma 2 (Decoupling Lemma) / Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) | `ZkStarks.Lemmas.Decoupling` | Mask source law, batch transcript pushforward, bounded-difference source translation, and deterministic transcript pushforward. |
| Protocol 1 (Toy IOP using FRI) / Theorem 4 | `theorem4_protocol1_toy_iop_hvzk` in `ZkStarks.Theorems.ToyZK` | Perfect HVZK for the modeled Protocol 1 witness-query transcript. |
| Protocol 3 (IOP for AIR using DEEP-ALI) / Lemma 3 (Quotient components) | `ZkStarks.Lemmas.AIR`, `ZkStarks.Lemmas.AIRSemantics`, `ZkStarks.Prob.AIRPaper` | Paper-shaped AIR semantics, `Qbar` reconstruction, quotient transcript maps, and Layer 2 measure pushforwards over the paper's abstract field setup. |
| Protocol 3 (IOP for AIR using DEEP-ALI) / Theorem 6 | `theorem6_protocol3_modeled_layer_two_hvzk` in `ZkStarks.Theorems.AIRZK` | Paper-facing modeled Layer 2 theorem through `AIRPaperProtocol3ProofInputs`. |
| Canonical decomposition theorem path | `ZkStarks.Lemmas.Canonical`, `ZkStarks.Prob.Canonical`, `ZkStarks.Theorems.CanonicalZK` | Concrete normalized canonical quotient-randomizer law and wrapper theorem. |
| Lemma 5 / Theorem 8 | `theorem8_lagrange_modeled_hvzk` in `ZkStarks.Lemmas.Lagrange` | Paper-facing Lagrange path for the modeled DEEP, shifted-DEEP, and base-domain FRI query fields. |

## Paper-Level Hypotheses

Some assumptions remain as quantified theorem inputs because the paper also
states them abstractly.

- Protocol 3 uses `AIRPaperFieldSetup` for the paper's finite field `K`, the
  splitting of `v_D(X^d)`, and the primitive root data.
- Protocol 3 uses `AIRPaperQuerySetSetup` for paper-safe query-set cardinality
  and domain assumptions.
- The Lagrange path uses `LagrangePaperQuotientDecompositionFacts` for disjoint
  cosets, normalized product-form selectors, the decomposition identity
  `q = Σ_i L_i q_i`, the nonempty final coset, and the quotient degree bound.

These packages are intended to mirror the paper rather than instantiate a
specific field, sampler, VM, or deployment.

## Modeled Boundary

The formalization proves equality of the modeled transcript distributions.
Deterministic maps from a modeled pre-FRI transcript preserve equality by
pushforward. Separately randomized FRI laws, production hash functions,
Fiat-Shamir analysis, soundness bounds, VM-specific AIRs, and concrete
deployment parameters are outside this repository's paper-ZK scope unless a
paper theorem explicitly depends on them.

## Project Layout

```text
ZkStarks/
├── Basics.lean
├── ExtensionField.lean
├── LagrangeCode.lean
├── Polynomials.lean
├── Prob.lean
├── Prob/
│   ├── AIRPaper.lean
│   ├── AIRQuotient.lean
│   ├── Canonical.lean
│   ├── ProductMeasure.lean
│   └── Uniform.lean
├── Lemmas/
│   ├── AIR.lean
│   ├── AIRSemantics.lean
│   ├── Canonical.lean
│   ├── Decoupling.lean
│   ├── Evaluation.lean
│   └── Lagrange.lean
└── Theorems/
    ├── AIRZK.lean
    ├── CanonicalZK.lean
    └── ToyZK.lean
```

## Dependency Auditing

The root import module is `ZkStarks.lean`. A source-level reachability check from
that file is useful for finding orphan modules before a paper audit.

The Lean community `importGraph` tool is also useful for visualizing the import
structure:

```bash
lake exe graph --to ZkStarks zkstarks-imports.html
```

Do not add `importGraph` as a project dependency unless we need generated graph
artifacts in this repository. A local source-level import scan is enough for
routine cleanup.
