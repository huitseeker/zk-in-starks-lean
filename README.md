# ZK in STARKs: Lean 4 Formalization

This repository contains a Lean 4 formalization of the zero-knowledge properties of STARK (Scalable Transparent Arguments of Knowledge) protocols, based on the paper:

> **"A note on adding zero-knowledge to STARK"**
> by Ulrich Haböck and Al Kindi (2024)

## Overview

STARKs are cryptographic proof systems that allow one to prove knowledge of a computation trace satisfying certain constraints, without revealing the trace itself (zero-knowledge). This formalization partially models the zero-knowledge proofs from the paper.

**IMPORTANT:** This formalization is still incomplete, but the repo is much stronger than a “mostly admitted” skeleton.
The current state is:
- Lemma 1 is proved for the modeled witness-evaluation setting, modulo the two remaining `Prob/Uniform.lean` bridge `sorry`s
- Theorems 4, 6, and 7 are proved for the current modeled transcripts on top of that witness-evaluation layer
- Theorems 6 and 7 still model only the witness-evaluation component, not the full quotient/FRI transcript from the paper
- Theorem 8 remains partial
- The remaining explicit `sorry`s are in `ZkStarks/Prob/Uniform.lean`

## Mathematical Background

The core idea is that a witness polynomial $f(X)$ encoding a computation trace can be randomized by adding a masking polynomial: $f'(X) = f(X) + Z(X) \cdot r(X)$, where:

- $Z(X)$ is the vanishing polynomial (zero on the trace domain)
- $r(X)$ is a random polynomial
- The randomization hides the witness while preserving the proof of correct computation

## Formalization Status

### What is Proved
- **Lemma 1 witness-evaluation layer**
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

These results still depend on the remaining direct-evaluation bridge `sorry`s in
`ZkStarks/Prob/Uniform.lean`, so “proved” here means “proved on the current modeled
layer above those unresolved bridge lemmas,” not “every lower-level dependency is closed.”

### What is Still Missing or Partial
- **Full paper transcript modeling**
  - `Q_D` integration in the toy protocol
  - concrete quotient-evaluation transcript measures for AIR and Canonical
  - concrete full-transcript / FRI-batching measures
  - AIR Protocol 3 semantics are encoded in `Lemmas/AIRSemantics.lean`, with executable query sampling in `Lemmas/AIRSampling.lean`, explicit FRI/Fiat-Shamir soundness surfaces in `Lemmas/AIRSoundness.lean`, extraction/parameter-selection surfaces in `Lemmas/AIRExtraction.lean`, and Reed-Solomon/FRI/random-oracle/Goldilocks profile constructors in `Lemmas/AIRInstantiation.lean`
  - theorem-layer handoff surfaces for AIR and Canonical now exist, but the measure implementations are still missing
- **Uniformity layer below the wrappers**
  - the remaining `sorry`s in `ZkStarks/Prob/Uniform.lean`
- **Lagrange path**
  - Theorem 8 remains partial
- **Some assumptions remain centralized in `Assumptions.lean`**

### Paper-to-Lean Coverage Matrix

| Paper Reference | File | Status | Notes |
|-----------------|------|--------|-------|
| Lemma 1 | `Lemmas/Evaluation.lean` | **Proved (modeled setting, modulo Uniform bridge lemmas)** | Witness-evaluation uniformity, independence, joint measure, normalized probability results |
| Lemma 2 | `Lemmas/Decoupling.lean` | **Partial** | Decoupling/mask layer exists, but not the full final transcript-level paper claim |
| Lemma 3 | `Lemmas/AIR.lean` | **Partial** | Witness side repaired; full paper joint tuple still not represented |
| Lemma 4 | `Lemmas/Canonical.lean` | **Partial** | Witness side repaired; full paper quotient/FRI statement still not represented |
| Lemma 5 | `Lemmas/Lagrange.lean` | **Partial** | Witness-uniformity side present; selector-randomization/full claim still partial |
| Theorem 4 | `Theorems/ToyZK.lean` | **Proved (modeled transcript, modulo Uniform bridge lemmas)** | Honest/simulator measure equality on the current witness-evaluation transcript |
| Theorem 6 | `Theorems/AIRZK.lean` | **Proved (modeled transcript, modulo Uniform bridge lemmas)** | Witness-only theorem proved; typed Layer 2 and Layer 3 handoff surfaces now exist for future quotient/FRI implementations |
| Theorem 7 | `Theorems/CanonicalZK.lean` | **Proved (modeled transcript, modulo Uniform bridge lemmas)** | Witness-only theorem proved; typed Layer 2 and Layer 3 handoff surfaces now exist for future quotient/FRI implementations |
| Theorem 8 | `Lemmas/Lagrange.lean` | **Partial** | Witness uniformity is present; full HVZK theorem is not proved |

**Legend:**
- **Proved**: Formalized and proved for the current stated model
- **Partial**: Some components formalized, key claims admitted
- **Admitted**: Main claim stated but not proved (uses `sorry`)
- **Missing**: Not represented in the formalization

## Project Structure

```
ZkStarks/
├── Basics.lean           # Finite fields, vector spaces
├── Polynomials.lean      # Polynomial spaces, vanishing polynomials
├── ExtensionField.lean   # Extension fields, Galois theory
├── Assumptions.lean      # Remaining admitted measure/probability infrastructure
├── Prob/                 # Probabilistic framework
│   ├── Uniform.lean      # Uniform distributions (mostly proved; 2 remaining `sorry`s)
│   ├── ProductMeasure.lean # Finite product-measure helper lemmas
│   └── Implication.lean  # Probabilistic implication helpers
├── Lemmas/
│   ├── Evaluation.lean   # Lemma 1 witness-evaluation layer, joint/product results
│   ├── Decoupling.lean   # Lemma 2 / decoupling layer
│   ├── AIR.lean          # Lemma 3 partial AIR quotient/witness layer
│   ├── AIRSemantics.lean # Protocol 3 semantic layer: overall constraint, quotient witness, Layer 2 transcript map
│   ├── AIRSampling.lean  # Protocol 3 candidate-stream sampling and soundness-budget composition
│   ├── AIRSoundness.lean # FRI / Fiat-Shamir soundness error surfaces and composition
│   ├── AIRExtraction.lean # Knowledge-extraction composition and concrete `2^{-λ}` parameter checks
│   ├── AIRInstantiation.lean # Reed-Solomon, FRI, random-oracle, and Goldilocks 80/128/256-bit targets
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
| `Prob/Uniform.lean` | Witness-evaluation uniformity/independence layer, affine transport | Remaining direct evaluation-measure theorems (`sorry`) |
| `Lemmas/Evaluation.lean` | Lemma 1 witness-evaluation theorem, joint and normalized product forms | Full paper transcript beyond witness evaluations |
| `Lemmas/Decoupling.lean` | Decoupling/mask and batch-polynomial layer | Full transcript-level paper claim remains broader |
| `Lemmas/AIR.lean` | Witness-side AIR lemma layer | Full paper joint tuple still not modeled |
| `Lemmas/AIRSemantics.lean` | Protocol 3 semantic layer for the overall AIR constraint and quotient decomposition | Existence / witness-independence of quotient data and transcript measures |
| `Lemmas/AIRSampling.lean` | Executable candidate-stream interfaces, rejection-sampler integration, query-sampling budgets, and union-bound composition with FRI/Fiat-Shamir errors | Concrete hash/random-oracle security proofs and FRI soundness bounds |
| `Lemmas/AIRSoundness.lean` | Explicit `ε_fri` and `ε_fiatShamir` theorem surfaces, random-oracle error formulas, interactive IOP specialization with `ε_fiatShamir = 0`, and end-to-end soundness composition | Low-level FRI proximity theorem and random-oracle programmability proof |
| `Lemmas/AIRExtraction.lean` | FRI-to-witness extractor composition, transcript-determination uniqueness lemmas, low-degree quotient extraction handoff, and concrete parameter selections checked against `2^{-λ}` | Concrete low-level FRI extractor and concrete numerical parameter proof |
| `Lemmas/AIRInstantiation.lean` | Reed-Solomon distance bridge, FRI proximity profile conversion, concrete FRI extractor implementation wrapper, Blake3/SHA3 random-oracle profiles, Goldilocks-style deployment profiles, and 80/128/256-bit parameter targets | Cryptographic proof converting Reed-Solomon distance to the FRI proximity fraction, hash/random-oracle assumptions, and concrete numeric `h_secure` proofs |
| `Lemmas/Canonical.lean` | Witness-side canonical lemma layer | Full paper quotient/FRI distribution claim still not modeled |
| `Lemmas/Lagrange.lean` | Witness uniformity side of Lemma 5 / Theorem 8 | Full Lagrange HVZK theorem |
| `Theorems/ToyZK.lean` | Theorem 4 on current modeled transcript | Paper transcript with `Q_D` / FRI still not modeled |
| `Theorems/AIRZK.lean` | Theorem 6 on current modeled transcript; typed Layer 2/3 handoff surfaces | Protocol-faithful DEEP-ALI quotient/FRI transcript measures |
| `Prob/AIRQuotient.lean` | Honest auxiliary AIR quotient/joint randomizer pushforwards; projection identities back to witness-only maps | Concrete constraint-system-driven Layer 2 interface instance |
| `Theorems/CanonicalZK.lean` | Theorem 7 on current modeled transcript; typed Layer 2/3 handoff surfaces | Concrete canonical quotient/FRI transcript measures |

**Build Status**: Compiles successfully with warnings; remaining explicit `sorry`s are in `ZkStarks/Prob/Uniform.lean`

## References

- Paper: [A note on adding zero-knowledge to STARKs](https://eprint.iacr.org/2024/1037) (Haböck & Kindi, 2024)
- [Original splat repo](https://github.com/bkase/splat): Succinct proofs preliminaries
