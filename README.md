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
- Witness independence and simulator-correctness components for the modeled witness-evaluation transcripts use this bridge-free range path
- Theorem-level witness uniformity is stated over the corrected evaluation range; legacy ambient full-space helper statements still use the explicit `EvaluationMeasureUniformBridge`
- Theorems 4, 6, and 7 are proved for the current modeled witness-evaluation transcripts without requiring `EvaluationMeasureUniformBridge`
- Theorem 4 also has a strengthened witness-query surface including embedded `Q_D`; the mixed `Q_F ∪ Q_D` degree-reduction obligation is proved from the paper bound `e * n_F + n_D ≤ h`
- Theorems 6 and 7 have unconditional witness-evaluation results; they also expose conditional
  Layer 1+2 quotient handoff surfaces and deterministic Layer 3 pushforward constructors once
  a quotient-measure implementation is supplied
- Theorem 8 remains partial
- There are no explicit proof `sorry`s in the Lean sources; the remaining gap is represented as explicit theorem hypotheses/interfaces

## Mathematical Background

The core idea is that a witness polynomial $f(X)$ encoding a computation trace can be randomized by adding a masking polynomial: $f'(X) = f(X) + Z(X) \cdot r(X)$, where:

- $Z(X)$ is the vanishing polynomial (zero on the trace domain)
- $r(X)$ is a random polynomial
- The randomization hides the witness while preserving the proof of correct computation

## Three-Layer Model

The paper's ZK proofs are organized in three layers, from innermost to outermost:

| Layer | Component | What it contains | Status |
|-------|-----------|------------------|--------|
| **Layer 1** | Witness evaluations | Randomized witness polynomials ŵ_i(z) evaluated at out-of-domain points z ∈ Q_F | Proved via Lemma 1 |
| **Layer 2** | Quotient evaluations | Quotient polynomial evaluations q_i(z) at in-domain points z ∈ Q_D (derived from AIR constraint system or decomposition randomizers) | AIR paper path conditional on final `Qbar` obligations; Canonical has a concrete normalized quotient-randomizer law; Lagrange has a source-translation criterion |
| **Layer 3** | FRI/batching transcript | Batched polynomial h(X), FRI commitments, folded polynomials, query responses | Deterministic pushforward constructors provided; separately randomized FRI laws are not modeled |

**Layer 1+2** together form the "pre-FRI transcript" — everything before FRI folding begins. Layer 3 is what gets sent to the verifier after batching and FRI.

```mermaid
flowchart TB
    subgraph L1["Layer 1: Witness Q_F"]
        W["ŵ_i(z) for z ∈ Q_F"]
    end

    subgraph L2["Layer 2: Quotient Q_D"]
        Q["q_i(z) for z ∈ Q_D"]
    end

    subgraph L3["Layer 3: FRI/Batching"]
        FRI["h(X) = Σ λ^i·ŵ_i + λ^{M+1}·R(X)"]
        Commit["FRI commitments"]
        Queries["FRI query responses"]
    end

    W -->|deterministic| FRI
    Q -->|deterministic| FRI
```

**Theorem mapping:**
- **Theorem 4** (Toy): Proves Layer 1; strengthened version includes Layer 1+2 for Q_F ∪ embedded Q_D
- **Theorem 6** (AIR): Layer 1 proved; paper-shaped Layer 2 pushforward exists, with wrapper theorems from explicit minpoly bounds, splitting-field environments, factorwise envelope trace avoidance, finite envelope-value trace exclusions, envelope-safe query-domain membership, full paper-safe query-domain membership, and the exact paper masking-budget choice; Layer 3 deterministic constructors provided
- **Theorem 7** (Canonical): Layer 1 proved; concrete normalized canonical Layer 1+2 randomizer law and exact marginal compatibility are present; Layer 3 deterministic constructors provided

## Formalization Status

### What is Proved
- **Lemma 1 witness-evaluation layer, using the corrected evaluation-range codomain**
  - cardinality bounds for `Q̄`
  - range-valued uniformity of randomized witness evaluations
  - witness independence
  - joint witness-evaluation distribution results
  - normalized probability versions of the joint results
- **Wrapper-level simulator correctness on the current modeled transcript**
  - Theorem 4 (`ToyZK`)
  - Theorem 6 (`AIRZK`)
  - Theorem 7 (`CanonicalZK`)
  - includes normalized probability-measure equalities for the modeled witness transcript
- **Toy `Q_D` witness-query transcript surface**
  - `toyWitnessQuerySet` models `Q_F ∪ algebraMap(Q_D)`
  - `toyWitnessQuerySet_degreeReduction` proves the mixed degree-reduction step using minimal polynomials for `Q_F` and linear factors for embedded `Q_D`
  - `ToyFullWitnessProtocolZK` proves finite and normalized simulator correctness for that set from the paper bound `e * n_F + n_D ≤ h`
- **Finite product-measure helper lemmas** used to prove transcript-measure equalities

`Prob/Uniform.lean` exposes the corrected range codomain
`EvaluationRange Q h`, proves range-valued normalized uniformity by constant
fibers, and proves `EvaluationRangeDegreeReduction` from the concrete
minpoly-product argument when `e * Q.card ≤ h`. `EvaluationMeasureUniformBridge`
remains only for legacy helper statements that insist on uniformity over the
full ambient function space `EvaluationSpace Q`; it is not used by the current
Theorem 4/6/7 wrapper path.

### What is Still Missing or Partial
- **Full paper transcript modeling**
  - AIR quotient transcript measures should now be derived via the paper-shaped
    `Qbar` pushforward in `Prob/AIRPaper.lean`; the remaining AIR input is now
    the paper-specific proof that the `Qbar` masking-degree budget and
    trace-domain avoidance obligations hold for the concrete query environment.
    The measure layer proves the envelope degree/coprime certificate from either
    an explicit minpoly-degree sum, or from a finite-dimensional
    cardinality/finrank budget plus global trace-domain avoidance for `Qbar`.
    The semantic layer also reduces global `Qbar` trace avoidance to factorwise
    nonvanishing of the paper envelope on the trace domain, and reduces that
    factorwise obligation to finite disjointness of envelope values from
    trace-domain values. The repo now also defines finite full paper-safe query
    domains combining quotient-recovery safety with envelope safety; rejection
    samplers over those domains produce semantic sampling conditions, and
    subset proofs into those domains produce the `Qbar` envelope exclusions.
    The measure layer also exposes the exact paper masking-budget choice
    `airLayerTwoMaskingBudget`.
  - Canonical quotient transcript measures have a concrete independent
    quotient-randomizer pushforward law in `Prob/Canonical.lean`, and the
    theorem wrappers expose concrete Layer 1+2 simulator-correctness theorems
    for that law. The normalized quotient-randomizer law has explicit total-mass
    one lemmas and exact conservative-extension marginal compatibility.
  - separately randomized FRI/batching laws, if a future model needs randomness beyond a
    deterministic map out of the pre-FRI transcript
  - AIR Protocol 3 semantics are encoded in `Lemmas/AIRSemantics.lean`
  - `Prob/AIRPaper.lean` derives AIR Layer 2 joint and quotient transcript measures
    by deterministic pushforward from the `Qbar` witness-value law
  - `Lemmas/Decoupling.lean` now contains the generic deterministic-pushforward step needed for modeled FRI/batching transcript maps
  - theorem-layer deterministic Layer 3 constructors for AIR and Canonical now instantiate
    full-transcript interfaces from any deterministic FRI/batching map, conditional on the
    Layer 2 quotient implementation
- **Legacy ambient helper cleanup**
  - constant-fiber uniformity on `EvaluationRange Q h` is proved
  - degree reduction for base-field polynomial evaluations is proved from the minpoly-product construction under `e * Q.card ≤ h`
  - some old ambient full-space helper lemmas remain bridge-dependent; they are no longer on the main theorem-wrapper path
- **Lagrange path**
  - Theorem 8 has modeled witness-transcript finite and normalized probability
    simulator correctness
  - Selector-randomized quotient evaluation measures are defined in finite and
    normalized probability form over the paper's `d - 1` selector-randomizer
    source; the probability law has total mass one
  - A measure-level source-translation criterion proves selector quotient law
    equality once the paper-specific selector interpolation/bijection is supplied
  - The full selector-uniformity/joint-distribution theorem remains partial
- **Some assumptions remain centralized in `Assumptions.lean`**

### Paper-to-Lean Coverage Matrix

| Paper Reference | File | Status | Notes |
|-----------------|------|--------|-------|
| Lemma 1 | `Lemmas/Evaluation.lean` | **Proved for witness evaluations** | Corrected-range uniformity and witness independence are proved under `e * |Q_F| ≤ h`; legacy ambient full-space helpers still use `EvaluationMeasureUniformBridge` |
| Lemma 2 | `Lemmas/Decoupling.lean` | **Partial** | Decoupling/mask certificates exist, plus deterministic pushforward lemmas for modeled FRI transcript maps; certificate structures are not standalone measure-equality theorems |
| Lemma 3 | `Lemmas/AIR.lean` / `Prob/AIRPaper.lean` | **Partial** | Witness side repaired; paper-shaped Layer 2 measures are pushforwards from `Qbar`; minpoly-product envelope and inverse-certificate constructors are present; degree/coprime are proved from explicit minpoly-degree-sum or finite-dimensional cardinality/finrank plus `Qbar` trace-avoidance obligations; global `Qbar` trace avoidance is reduced to factorwise envelope nonvanishing, finite envelope-value trace exclusions, envelope-safe query-domain subset proofs, or full paper-safe query-domain subset proofs; exact paper masking-budget constructors are present |
| Lemma 4 | `Lemmas/Canonical.lean` / `Prob/Canonical.lean` | **Partial** | Witness side repaired; independent canonical quotient-randomizer law, normalized quotient mass-one lemmas, normalized exact-marginal implementation, and wrapper-level concrete Layer 1+2 theorem are present |
| Lemma 5 | `Lemmas/Lagrange.lean` | **Partial** | Witness-transcript simulator correctness is proved; selector-randomized quotient evaluation measures are defined in finite and normalized probability form using `d - 1` randomizers; measure equality follows from a randomizer-source translation criterion; selector interpolation/joint theorem remains partial |
| Theorem 4 | `Theorems/ToyZK.lean` | **Proved for modeled transcript** | Honest/simulator finite-measure and normalized probability-measure equality on `Q_F`; strengthened `Q_F ∪ Q_D` witness-query theorem proved from the paper degree bound |
| Theorem 6 | `Theorems/AIRZK.lean` | **Proved for modeled transcript** | Witness-only finite/probability theorem proved without the ambient bridge; paper-shaped Layer 2 simulator-correctness wrappers from minpoly bounds, splitting-field environments, factorwise envelope trace avoidance, finite envelope-value trace exclusions, envelope-safe query-domain membership, full paper-safe query-domain membership, and the exact paper masking-budget choice; deterministic Layer 3 pushforward constructors |
| Theorem 7 | `Theorems/CanonicalZK.lean` | **Proved for modeled transcript** | Witness-only finite/probability theorem proved without the ambient bridge; conditional Layer 2 quotient surface plus deterministic Layer 3 pushforward constructors |
| Theorem 8 | `Lemmas/Lagrange.lean` | **Partial** | Witness-transcript finite/probability simulator correctness is proved; full selector-quotient/FRI transcript theorem remains partial |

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
│   ├── Uniform.lean      # Corrected evaluation-range uniformity and legacy ambient-space bridge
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
| `Prob/Uniform.lean` | Corrected `EvaluationRange` probability uniformity, constant-fiber theorem, minpoly-product degree reduction, affine transport, bridge-free witness uniformity and independence under `e * |Q| ≤ h`, plus explicit `EvaluationMeasureUniformBridge` for legacy ambient full-space uniformity | Optional cleanup of old ambient helper lemmas |
| `Lemmas/Evaluation.lean` | Lemma 1 witness-evaluation theorem via corrected range uniformity; legacy ambient joint/product helpers | Full paper transcript beyond witness evaluations |
| `Lemmas/Decoupling.lean` | Decoupling/mask and batch-polynomial certificates; deterministic pushforward theorem for modeled FRI/batching transcript maps | Full measure-level Lemma 2 remains broader |
| `Lemmas/AIR.lean` | Witness-side AIR lemma layer and adapter interfaces | Wrapper adapter from paper-shaped Layer 2 measures to legacy quotient interfaces |
| `Lemmas/AIRSemantics.lean` | Protocol 3 semantic layer for the overall AIR constraint, quotient decomposition, and `Qbar` reconstruction; factorwise envelope trace-avoidance certificate implies global `Qbar` trace avoidance; finite envelope-value exclusions, envelope-safe query-domain subset proofs, and full paper-safe query-domain subset proofs imply factorwise trace avoidance; full-domain rejection samplers feed `AIRPaperQueryEnvironment`; `AIRGlobalRootProvider` gives sampler-facing APIs without root-choice equality bridges | Concrete protocol must still supply valid root providers, query candidates, and paper side conditions |
| `Prob/AIRPaper.lean` | Paper-shaped AIR Layer 2 joint and quotient transcript measures as deterministic pushforwards from `Qbar` witness values; generalized Lemma 1 over `Qbar`; minpoly-product envelope and inverse-certificate constructors; degree/coprime reduction from explicit minpoly-degree-sum or finite-dimensional cardinality/finrank plus global, factorwise, finite-exclusion, envelope-domain, or full-domain trace avoidance; exact paper masking-budget constructor | Concrete protocol-side instantiation of the side conditions |
| `Lemmas/Canonical.lean` | Witness-side canonical lemma layer and typed interface | Full FRI distribution claim still partial |
| `Prob/Canonical.lean` | Independent canonical quotient-randomizer law, normalized quotient-randomizer law with total-mass-one lemmas, joint witness+quotient randomizer laws, quotient interfaces, scaled and exact witness-marginal theorems | Separately randomized FRI laws if needed |
| `Lemmas/Lagrange.lean` | Witness uniformity and simulator correctness side of Lemma 5 / Theorem 8; finite and normalized selector-randomized quotient evaluation measures over `d - 1` randomizers with probability mass one; source-translation criterion for selector quotient law equality | Selector interpolation/bijection construction and full Lagrange HVZK theorem |
| `Theorems/ToyZK.lean` | Theorem 4 on current modeled witness-evaluation transcript, bridge-free, with normalized probability equality; strengthened `Q_F ∪ Q_D` witness-query surface with mixed degree reduction | FRI transcript remains outside the toy witness-query surface |
| `Theorems/AIRZK.lean` | Theorem 6 on current modeled witness-evaluation transcript, bridge-free, with normalized probability equality; paper-shaped Layer 2 simulator-correctness wrappers including the finite-exclusion, envelope-domain, full-domain, and exact-budget forms; deterministic FRI-map pushforward theorem and full-transcript constructor | Concrete protocol-side instantiation; separately randomized FRI laws if needed |
| `Prob/AIRQuotient.lean` | Auxiliary AIR quotient/joint randomizer pushforwards; projection identities back to witness-only maps | Superseded for paper AIR semantics by `Prob/AIRPaper.lean`; not a protocol-faithful interface instance |
| `Theorems/CanonicalZK.lean` | Theorem 7 on current modeled witness-evaluation transcript, bridge-free, with normalized probability equality; conditional Layer 2 theorem; concrete canonical randomizer Layer 1+2 theorem; normalized exact-marginal Layer 2 implementation; deterministic FRI-map pushforward theorem and full-transcript constructor | Separately randomized FRI laws if needed |

**Build Status**: Compiles successfully with warnings; no explicit proof `sorry`s remain in Lean sources

## References

- Paper: [A note on adding zero-knowledge to STARKs](https://eprint.iacr.org/2024/1037) (Haböck & Kindi, 2024)
- [Original splat repo](https://github.com/bkase/splat): Succinct proofs preliminaries
