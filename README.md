# ZK in STARKs: Lean 4 Formalization

This repository formalizes the perfect honest-verifier zero-knowledge arguments
from Haböck and Kindi, **"A note on adding zero-knowledge to STARK"** (2024).

The scope is intentionally narrow: prove the paper's ZK distributional claims
and the algebraic/probabilistic lemmas they depend on. This is not a production
STARK implementation, a Fiat-Shamir proof, or a concrete soundness-parameter
analysis.

## Current State

There are no explicit proof `sorry`s in the Lean sources. Remaining gaps are
represented as theorem hypotheses, interfaces, or protocol-side side conditions.

- **Lemma 1 (Extension field evaluation):** proved on the corrected evaluation-range
  codomain, including constant-fiber uniformity, degree reduction by
  minpoly-product arguments, witness independence, joint transcript measures,
  and normalized probability versions.
- **Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge):** proved for the modeled witness transcript, with
  normalized probability equality. The strengthened witness-query surface for
  `Q_F` plus embedded `Q_D` is proved from the paper degree bound.
- **Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge):**
  witness transcript ZK is proved. The primary paper-shaped Layer 2 quotient
  transcript is modeled in `Prob/AIRPaper.lean` over an arbitrary splitting
  field `Ksplit` as a deterministic pushforward from the `Qbar` witness-value
  law, and `Theorems/AIRZK.lean` packages the corresponding generic Layer 2
  simulator-correctness theorem. The theorem layer now also exposes a
  paper-field route through `AIRPaperFieldSetup`, which packages the paper's
  abstract finite field `K`, splitting of `v_D(X^d)`, and primitive root `ζ`.
  From that package, `AIRSemantics.lean` derives the FRI root-base function and
  the `Qbar` query environment. Executable rejection samplers remain as optional
  adapters below this paper-facing path. The older `GaloisField p e`
  theorem-wrapper quotient interface is now a compatibility adapter, not the
  paper proof object. The remaining AIR work is protocol-side query-set
  membership in the paper-safe domains.
- **Theorem 7 / canonical protocol:** witness transcript ZK is proved. The
  canonical quotient-randomizer law is implemented with normalized mass-one and
  exact marginal compatibility, giving a concrete Layer 1+2 wrapper theorem.
- **Theorem 8 / Lagrange path:** witness-transcript simulator correctness,
  selector-randomized quotient laws, and a modeled Layer 1+2 product transcript
  theorem are present. The full selector interpolation/bijection remains the
  paper-specific algebraic obligation.
- **Lemma 2 (Decoupling Lemma) / Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]):**
  the paper-correct extension-field mask source law, mask+batch transcript
  pushforward, concrete DEEP quotient batching formula, explicit bounded-difference
  source translation, and deterministic transcript pushforward theorem are present.

## Paper Coverage

| Paper item | Lean location | Status |
|---|---|---|
| Lemma 1 (Extension field evaluation) | `ZkStarks/Lemmas/Evaluation.lean`, `ZkStarks/Prob/Uniform.lean` | Proved for witness evaluations via corrected range uniformity |
| Lemma 2 (Decoupling Lemma) | `ZkStarks/Lemmas/Decoupling.lean` | Paper-correct extension-field mask law, concrete Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) DEEP quotient batching formula, explicit bounded-vanishing-difference source translation, and deterministic transcript pushforward theorem present |
| Lemma 3 (Quotient components) | `ZkStarks/Lemmas/AIR.lean`, `ZkStarks/Lemmas/AIRSemantics.lean`, `ZkStarks/Prob/AIRPaper.lean` | Primary paper-shaped AIR Layer 2 measure path and theorem package present over arbitrary finite-dimensional `Ksplit`; `AIRPaperFieldSetup` packages the paper's `K`, `v_D(X^d)` splitting, and primitive root `ζ`; this derives FRI root bases and feeds the `Qbar` query-environment constructor; rejection samplers are optional adapters; legacy `GaloisField p e` adapter available |
| Lemma 4 | `ZkStarks/Lemmas/Canonical.lean`, `ZkStarks/Prob/Canonical.lean` | Canonical quotient-randomizer measure path implemented for the modeled Layer 1+2 transcript |
| Lemma 5 / Theorem 8 | `ZkStarks/Lemmas/Lagrange.lean` | Partial: witness law, selector quotient law, source-translation criterion, and conditional Layer 1+2 transcript theorem present; selector interpolation/bijection remains |
| Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge) | `ZkStarks/Theorems/ToyZK.lean` | Proved for the modeled transcript |
| Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge) | `ZkStarks/Theorems/AIRZK.lean` | Proved for witness transcript; generic and sampler-facing paper-shaped Layer 2 theorem packages present |
| Theorem 7 | `ZkStarks/Theorems/CanonicalZK.lean` | Proved for witness transcript and concrete modeled Layer 1+2 canonical law |

## Main Remaining Obligations

1. **Protocol 3 (IOP for AIR using DEEP-ALI) query-environment instantiation.**
   Work from the paper package `AIRPaperFieldSetup`, not from concrete
   production parameters. The theorem layer now derives FRI root bases, sampled
   query-set cardinality, exact masking budget, protocol side conditions,
   recovery-coset avoidance, envelope trace avoidance, and the `Qbar` measure
   law from that package plus query-set membership in the paper-safe domains.
   What remains is the protocol-side proof that the chosen abstract query sets
   satisfy those paper-safe domain conditions.
2. **Lagrange selector theorem.** Construct the selector interpolation/bijection
   needed to instantiate the Layer 1+2 source-translation criterion.
3. **Optional legacy cleanup.** Some old ambient full-space helper lemmas remain
   for compatibility and take direct ambient measure-equality hypotheses. The
   main theorem path uses the corrected range-valued formulation.

## Project Layout

```text
ZkStarks/
├── Basics.lean
├── ExtensionField.lean
├── Polynomials.lean
├── Assumptions.lean
├── Prob/
│   ├── Uniform.lean
│   ├── ProductMeasure.lean
│   ├── AIRPaper.lean
│   └── Canonical.lean
├── Lemmas/
│   ├── Evaluation.lean
│   ├── Decoupling.lean
│   ├── AIR.lean
│   ├── AIRSemantics.lean
│   ├── Canonical.lean
│   └── Lagrange.lean
└── Theorems/
    ├── ToyZK.lean
    ├── AIRZK.lean
    └── CanonicalZK.lean
```

## Building

This is a Lean 4 project managed by `lake`.

```bash
lake build
```

## Notes

- `Assumptions.lean` still contains centralized higher-level measure
  infrastructure. In particular, `distributionEqualityOnFunctionSpace` remains
  an admitted assumption; several earlier assumptions in that file have since
  been proved.
- `Prob/AIRQuotient.lean` contains auxiliary quotient/joint randomizer
  pushforwards. The paper-faithful AIR semantics path is `Prob/AIRPaper.lean`.

## Reference

- Haböck and Kindi, [A note on adding zero-knowledge to STARK](https://eprint.iacr.org/2024/1037), 2024.
