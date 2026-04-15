# ZK in STARKs: Lean 4 Formalization

This repository contains a Lean 4 formalization of the zero-knowledge properties of STARK (Scalable Transparent Arguments of Knowledge) protocols, based on the paper:

> **"A note on adding zero-knowledge to STARK"**
> by Ulrich Haböck and Al Kindi (2024)

## Overview

STARKs are cryptographic proof systems that allow one to prove knowledge of a computation trace satisfying certain constraints, without revealing the trace itself (zero-knowledge). This formalization **partially models** the zero-knowledge property proofs from the paper.

**IMPORTANT:** This formalization is **incomplete**. The main theorems (4, 6, 7, 8) are admitted (not proved) and many lemma statements do not fully capture the paper's claims.

## Mathematical Background

The core idea is that a witness polynomial $f(X)$ encoding a computation trace can be randomized by adding a masking polynomial: $f'(X) = f(X) + Z(X) \cdot r(X)$, where:

- $Z(X)$ is the vanishing polynomial (zero on the trace domain)
- $r(X)$ is a random polynomial
- The randomization hides the witness while preserving the proof of correct computation

## Formalization Status

### What is Proved
- **Cardinality bounds**: $|\\bar{Q}| \leq e \cdot n_F + n_D$ for query sets
- **Structural definitions**: Protocol transcripts, challenges, evaluation responses
- **Tautological facts**: Zero polynomial evaluates to zero

### What is Admitted (Not Proved)
- **Measure equality**: No proofs that distributions are equal
- **Uniformity**: No proofs that evaluations are uniformly distributed
- **Independence**: No proofs of probabilistic independence
- **Simulator construction**: No algorithmic simulator definitions
- **Transcript equality**: No proofs that simulator and honest execution produce same distribution

### Paper-to-Lean Coverage Matrix

| Paper Reference | File | Status | Notes |
|-----------------|------|--------|-------|
| Lemma 1 | `Lemmas/Evaluation.lean` | **Partial** | Cardinality bound proved; uniformity admitted |
| Lemma 2 | `Lemmas/Decoupling.lean` | **Partial** | Structure only; independence not proved |
| Lemma 3 | `Lemmas/AIR.lean` | **Partial** | Structure only; joint distribution not represented |
| Lemma 4 | `Lemmas/Canonical.lean` | **Partial** | Structure only; canonical decomposition not linked to ZK |
| Lemma 5 | `Lemmas/Lagrange.lean` | **Partial** | Structure only; selector randomization not proved |
| Theorem 4 | `Theorems/ToyZK.lean` | **Admitted** | Uses `sorry` for simulator existence |
| Theorem 6 | `Theorems/AIRZK.lean` | **Admitted** | Uses trivial bounds (0) for complexity |
| Theorem 7 | `Theorems/CanonicalZK.lean` | **Admitted** | Uses `sorry` for distribution equality |
| Theorem 8 | `Lemmas/Lagrange.lean` | **Admitted** | Uses cardinality bound only |

**Legend:**
- **Proved**: Mathematical claim is fully formalized and proved
- **Partial**: Some components formalized, key claims admitted
- **Admitted**: Main claim stated but not proved (uses `sorry`)
- **Missing**: Not represented in the formalization

## Project Structure

```
ZkStarks/
├── Basics.lean           # Finite fields, vector spaces
├── Polynomials.lean      # Polynomial spaces, vanishing polynomials
├── ExtensionField.lean   # Extension fields, Galois theory
├── Assumptions.lean      # **ADMITTED** measure theory infrastructure
├── Prob/                 # Probabilistic framework
│   ├── Uniform.lean      # Uniform distributions (partial - cardinality bounds only)
│   ├── Implication.lean   # Probabilistic implication
│   └── Decoupling.lean   # Decoupling structures (independence not proved)
├── Lemmas/
│   ├── Evaluation.lean   # Lemma 1: Cardinality bounds (uniformity admitted)
│   ├── Decoupling.lean   # (re-exports from Prob.Decoupling)
│   ├── AIR.lean          # Lemma 3: Structures only
│   ├── Canonical.lean    # Lemma 4: Structures only
│   └── Lagrange.lean     # Lemma 5, Theorem 8: Structures only
└── Theorems/
    ├── ToyZK.lean        # Theorem 4: **ADMITTED** (uses sorry)
    ├── AIRZK.lean        # Theorem 6: **ADMITTED** (trivial bounds)
    └── CanonicalZK.lean  # Theorem 7: **ADMITTED** (uses sorry)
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

The `Assumptions.lean` module contains axioms for measure theory results that are not proved:

- `measuresEqualFromSingletons`: Measure equality on finite spaces follows from singleton equality
- `independenceCharacterization`: Joint distributions factor as product of marginals
- `distributionEqualityOnFunctionSpace`: Equality of distributions on function spaces

These are genuine mathematical gaps. They represent standard measure theory results that would require significant additional formalization work.

### What Each File Proves vs Admits

| File | Proved | Admitted |
|------|--------|----------|
| `Basics.lean` | Finite field operations, vector space basics | — |
| `Polynomials.lean` | Vanishing polynomial definition, degree bounds | — |
| `ExtensionField.lean` | Galois closure cardinality bound | — |
| `Assumptions.lean` | — | All measure theory axioms |
| `Prob/Uniform.lean` | Cardinality condition, zero polynomial evaluation | Uniformity, independence |
| `Lemmas/Evaluation.lean` | Lemma 1 cardinality bound | Uniformity of evaluations |
| `Lemmas/Decoupling.lean` | Structure definitions | Independence claims |
| `Lemmas/AIR.lean` | Structure definitions | Joint distribution |
| `Lemmas/Canonical.lean` | Structure definitions | ZK proof |
| `Lemmas/Lagrange.lean` | Structure definitions, cardinality | Theorem 8 proof |
| `Theorems/ToyZK.lean` | Cardinality bound | Simulator existence (sorry) |
| `Theorems/AIRZK.lean` | Cardinality bound | Simulator correctness, complexity |
| `Theorems/CanonicalZK.lean` | Structure definitions | Distribution equality (sorry) |

**Build Status**: Compiles with warnings (uses `sorry` for admitted claims)

## References

- Paper: [A note on adding zero-knowledge to STARKs](https://eprint.iacr.org/2024/1037) (Haböck & Kindi, 2024)
- [Original splat repo](https://github.com/bkase/splat): Succinct proofs preliminaries
