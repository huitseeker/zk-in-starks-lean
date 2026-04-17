# ZK in STARKs: Lean 4 Formalization

This repository contains a Lean 4 formalization of the zero-knowledge properties of STARK (Scalable Transparent Arguments of Knowledge) protocols, based on the paper:

> **"A note on adding zero-knowledge to STARK"**
> by Ulrich Haböck and Al Kindi (2024)

## Overview

STARKs are cryptographic proof systems that allow one to prove knowledge of a computation trace satisfying certain constraints, without revealing the trace itself (zero-knowledge). This formalization partially models the zero-knowledge proofs from the paper.

The objective of this repository is narrow: formalize the paper's perfect honest-verifier zero-knowledge statements and the distributional lemmas they depend on. It is not a production STARK implementation and it is not a soundness/security-parameter formalization.

**IMPORTANT:** This formalization is still incomplete, but the repo is much stronger than a “mostly admitted” skeleton.
The current state is:
- Lemma 1 has a proved corrected-range probability layer, including constant-fiber uniformity and minpoly-product degree reduction under the paper-shaped bound `e * |Q_F| ≤ h`
- Witness independence and simulator-correctness components for the modeled witness-evaluation transcripts can use this bridge-free range path
- Ambient full-space uniformity statements still use the explicit `EvaluationMeasureUniformBridge`
- Theorems 4, 6, and 7 are proved for the current modeled transcripts; their uniformity fields still depend on that ambient bridge
- Theorems 6 and 7 still model only the witness-evaluation component, not the full quotient/FRI transcript from the paper
- Theorem 8 remains partial
- There are no explicit proof `sorry`s in the Lean sources; the remaining gap is represented as explicit theorem hypotheses/interfaces

## Mathematical Background

The core idea is that a witness polynomial $f(X)$ encoding a computation trace can be randomized by adding a masking polynomial: $f'(X) = f(X) + Z(X) \cdot r(X)$, where:

- $Z(X)$ is the vanishing polynomial (zero on the trace domain)
- $r(X)$ is a random polynomial
- The randomization hides the witness while preserving the proof of correct computation

## Formalization Status

### What is Proved
- **Lemma 1 witness-evaluation layer, conditional on `EvaluationMeasureUniformBridge`**
  - cardinality bounds for `Q̄`
  - uniformity of randomized witness evaluations
  - witness independence
  - joint witness-evaluation distribution results
  - normalized probability versions of the joint results
- **Wrapper-level simulator correctness on the current modeled transcript**
  - Theorem 4 (`ToyZK`)
  - Theorem 6 (`AIRZK`)
  - Theorem 7 (`CanonicalZK`)
- **Finite product-measure helper lemmas** used to prove transcript-measure equalities

The ambient uniformity results depend on `EvaluationMeasureUniformBridge` in
`ZkStarks/Prob/Uniform.lean`. That bridge is necessary because the current
`EvaluationSpace` is the ambient function space on the Galois closure, while the
paper proves uniformity over the Frobenius-compatible evaluation-map range.

`Prob/Uniform.lean` now also exposes the corrected range codomain
`EvaluationRange Q h`, proves range-valued normalized uniformity by constant
fibers, and proves `EvaluationRangeDegreeReduction` from the concrete
minpoly-product argument when `e * Q.card ≤ h`. The bridge remains only for
statements that insist on uniformity over the full ambient function space.

### What is Still Missing or Partial
- **Full paper transcript modeling**
  - `Q_D` integration in the toy protocol
  - concrete quotient-evaluation transcript measures for AIR and Canonical
  - concrete full-transcript / FRI-batching measures
  - AIR Protocol 3 semantics are encoded in `Lemmas/AIRSemantics.lean`
  - `Lemmas/Decoupling.lean` now contains the generic deterministic-pushforward step needed for modeled FRI/batching transcript maps
  - theorem-layer handoff surfaces for AIR and Canonical now exist, but the measure implementations are still missing
- **Uniformity layer below the wrappers**
  - constant-fiber uniformity on `EvaluationRange Q h` is proved
  - degree reduction for base-field polynomial evaluations is proved from the minpoly-product construction under `e * Q.card ≤ h`
  - remaining work is to migrate or restate ambient full-space uniformity fields so they use the corrected range codomain instead of `EvaluationMeasureUniformBridge`
- **Lagrange path**
  - Theorem 8 remains partial
- **Some assumptions remain centralized in `Assumptions.lean`**

### Paper-to-Lean Coverage Matrix

| Paper Reference | File | Status | Notes |
|-----------------|------|--------|-------|
| Lemma 1 | `Lemmas/Evaluation.lean` | **Partly bridge-free** | Corrected-range uniformity and witness independence are proved under `e * |Q_F| ≤ h`; ambient full-space uniformity still uses `EvaluationMeasureUniformBridge` |
| Lemma 2 | `Lemmas/Decoupling.lean` | **Partial** | Decoupling/mask layer exists, plus deterministic pushforward lemmas for modeled FRI transcript maps |
| Lemma 3 | `Lemmas/AIR.lean` | **Partial** | Witness side repaired; full paper joint tuple still not represented |
| Lemma 4 | `Lemmas/Canonical.lean` | **Partial** | Witness side repaired; full paper quotient/FRI statement still not represented |
| Lemma 5 | `Lemmas/Lagrange.lean` | **Partial** | Witness-uniformity side present; selector-randomization/full claim still partial |
| Theorem 4 | `Theorems/ToyZK.lean` | **Conditional on explicit Uniform bridge** | Honest/simulator measure equality on the current witness-evaluation transcript |
| Theorem 6 | `Theorems/AIRZK.lean` | **Conditional on explicit Uniform bridge** | Witness-only theorem proved under the bridge; typed Layer 2 and Layer 3 handoff surfaces now exist for future quotient/FRI implementations |
| Theorem 7 | `Theorems/CanonicalZK.lean` | **Conditional on explicit Uniform bridge** | Witness-only theorem proved under the bridge; typed Layer 2 and Layer 3 handoff surfaces now exist for future quotient/FRI implementations |
| Theorem 8 | `Lemmas/Lagrange.lean` | **Partial** | Witness uniformity is present; full HVZK theorem is not proved |

**Legend:**
- **Proved**: Formalized and proved for the current stated model
- **Partial**: Some components formalized, key claims are represented by explicit interfaces/hypotheses
- **Admitted**: Main claim stated but not proved with `sorry` (currently not used in Lean sources)
- **Missing**: Not represented in the formalization

## Project Structure

```
ZkStarks/
├── Basics.lean           # Finite fields, vector spaces
├── Polynomials.lean      # Polynomial spaces, vanishing polynomials
├── ExtensionField.lean   # Extension fields, Galois theory
├── Assumptions.lean      # Remaining admitted measure/probability infrastructure
├── Prob/                 # Probabilistic framework
│   ├── Uniform.lean      # Uniform distributions and explicit ambient-space bridge
│   ├── ProductMeasure.lean # Finite product-measure helper lemmas
│   └── Implication.lean  # Probabilistic implication helpers
├── Lemmas/
│   ├── Evaluation.lean   # Lemma 1 witness-evaluation layer, joint/product results
│   ├── Decoupling.lean   # Lemma 2 / decoupling layer and deterministic transcript pushforward
│   ├── AIR.lean          # Lemma 3 partial AIR quotient/witness layer
│   ├── AIRSemantics.lean # Protocol 3 semantic layer: overall constraint, quotient witness, Layer 2 transcript map
│   ├── Canonical.lean    # Lemma 4 partial canonical layer
│   └── Lagrange.lean     # Lemma 5 / Theorem 8 partial Lagrange layer
└── Theorems/
    ├── ToyZK.lean        # Theorem 4 on the current modeled transcript
    ├── AIRZK.lean        # Theorem 6 on the current modeled transcript
    └── CanonicalZK.lean  # Theorem 7 on the current modeled transcript
```

## Building

This is a Lean 4 project managed by `lake`. To build:

```bash
lake build
```

## Aristotle Workflow

This repo now mirrors the lightweight Aristotle CLI setup used in `~/tmp/splat`.

1. Install `uv`.
2. Run `uv sync` from the repo root.
3. Check the CLI entry point with:

```bash
uv run aristotle --help
```

The CLI expects an Aristotle API key either via `--api-key` or the
`ARISTOTLE_API_KEY` environment variable.

Proof requests for this repo live under `ZkStarks/Aristotle/`. They are intended
to be small, self-contained targets that can be submitted independently of the
main development flow.

With the current Aristotle CLI, the most reliable workflow for this repo is:

```bash
uv run aristotle submit \
  --project-dir . \
  "Prove the theorems in ZkStarks/Aristotle/SomeTarget.lean and return only the necessary Lean changes."
```

This keeps the full Lean project available to Aristotle while still targeting
small, isolated proof files.

## Technical Details

### Admitted Infrastructure (`Assumptions.lean`)

The `Assumptions.lean` module still contains some admitted infrastructure, but not all of it is admitted anymore.

Still admitted:
- `distributionEqualityOnFunctionSpace`

Now proved there:
- `measuresEqualFromSingletons`
- `independenceCharacterization`
- `distributionEqualityOnFunctionSpaceOfProduct`

The remaining admitted item is a genuine mathematical gap. The proved items above are no longer assumptions.

### What Each File Proves vs Admits

| File | Proved | Admitted |
|------|--------|----------|
| `Basics.lean` | Finite field operations, vector space basics | — |
| `Polynomials.lean` | Vanishing polynomial definition, degree bounds | — |
| `ExtensionField.lean` | Galois closure cardinality bound | — |
| `Assumptions.lean` | Singleton extensionality, product function-space equality | Some higher-level measure assumptions |
| `Prob/Uniform.lean` | Corrected `EvaluationRange` probability uniformity, constant-fiber theorem, minpoly-product degree reduction, affine transport, bridge-free witness independence under `e * |Q| ≤ h`, plus explicit `EvaluationMeasureUniformBridge` for ambient full-space uniformity | Retire or restate remaining ambient full-space theorem fields so they no longer need the bridge |
| `Lemmas/Evaluation.lean` | Lemma 1 witness-evaluation theorem, joint and normalized product forms under `EvaluationMeasureUniformBridge` | Full paper transcript beyond witness evaluations |
| `Lemmas/Decoupling.lean` | Decoupling/mask and batch-polynomial layer; deterministic pushforward theorem for modeled FRI/batching transcript maps | Full transcript-level paper claim remains broader |
| `Lemmas/AIR.lean` | Witness-side AIR lemma layer | Full paper joint tuple still not modeled |
| `Lemmas/AIRSemantics.lean` | Protocol 3 semantic layer for the overall AIR constraint and quotient decomposition | Existence / witness-independence of quotient data and transcript measures |
| `Lemmas/Canonical.lean` | Witness-side canonical lemma layer | Full paper quotient/FRI distribution claim still not modeled |
| `Lemmas/Lagrange.lean` | Witness uniformity side of Lemma 5 / Theorem 8 | Full Lagrange HVZK theorem |
| `Theorems/ToyZK.lean` | Theorem 4 on current modeled transcript under `EvaluationMeasureUniformBridge` | Paper transcript with `Q_D` / FRI still not modeled |
| `Theorems/AIRZK.lean` | Theorem 6 on current modeled transcript under `EvaluationMeasureUniformBridge`; conditional Layer 2 theorem; deterministic FRI-map pushforward theorem | Protocol-faithful DEEP-ALI quotient/FRI transcript measures |
| `Prob/AIRQuotient.lean` | Honest auxiliary AIR quotient/joint randomizer pushforwards; projection identities back to witness-only maps | Concrete constraint-system-driven Layer 2 interface instance |
| `Theorems/CanonicalZK.lean` | Theorem 7 on current modeled transcript under `EvaluationMeasureUniformBridge`; conditional Layer 2 theorem; deterministic FRI-map pushforward theorem | Concrete canonical quotient/FRI transcript measures |

**Build Status**: Compiles successfully with warnings; no explicit proof `sorry`s remain in Lean sources

## References

- Paper: [A note on adding zero-knowledge to STARKs](https://eprint.iacr.org/2024/1037) (Haböck & Kindi, 2024)
- [Original splat repo](https://github.com/bkase/splat): Succinct proofs preliminaries
