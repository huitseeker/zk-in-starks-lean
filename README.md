# ZK in STARKs: Lean 4 Formalization

This repository contains a Lean 4 formalization of the zero-knowledge properties of STARK (Scalable Transparent Arguments of Knowledge) protocols, based on the paper:

> **"A note on adding zero-knowledge to STARK"**
> by Ulrich Haböck and Al Kindi (2024)

## Overview

STARKs are cryptographic proof systems that allow one to prove knowledge of a computation trace satisfying certain constraints, without revealing the trace itself (zero-knowledge). This formalization proves that certain STARK constructions achieve the zero-knowledge property.

## Mathematical Background

The core idea is that a witness polynomial \( f(X) \) encoding a computation trace can be randomized by adding a masking polynomial: \( f'(X) = f(X) + Z(X) \cdot r(X) \), where:

- \( Z(X) \) is the vanishing polynomial (zero on the trace domain)
- \( r(X) \) is a random polynomial
- The randomization hides the witness while preserving the proof of correct computation

## Formalized Results

### Lemmas
- **Lemma 1** (Evaluation): Extension field evaluation distributions
- **Lemma 2** (Decoupling): Mask polynomial as information isolator
- **Lemma 3** (AIR): Quotient components for Algebraic Intermediate Representation
- **Lemma 4** (Canonical): Canonical decomposition evaluation
- **Lemma 5** (Lagrange): Lagrange decomposition with selector polynomials

### Theorems
- **Theorem 1** (ToyZK): Zero-knowledge for a toy protocol
- **Theorem 2** (AIRZK): Zero-knowledge for AIR (Algebraic Intermediate Representation)
- **Theorem 3** (CanonicalZK): Zero-knowledge for canonical decomposition
- **Theorem 4** (LagrangeZK): Zero-knowledge for Lagrange decomposition

## Project Structure

```
ZkStarks/
├── Basics.lean           # Finite fields, vector spaces
├── Polynomials.lean      # Polynomial spaces, vanishing polynomials
├── ExtensionField.lean   # Extension fields, Galois theory
├── Prob/                 # Probabilistic framework
│   ├── Uniform.lean      # Uniform distributions
│   ├── Implication.lean   # Probabilistic implication
│   └── Decoupling.lean   # Mask polynomial lemmas
├── Lemmas/
│   ├── Evaluation.lean   # Lemma 1
│   ├── Decoupling.lean   # Lemma 2
│   ├── AIR.lean          # Lemma 3
│   ├── Canonical.lean    # Lemma 4
│   └── Lagrange.lean     # Lemma 5
└── Theorems/
    ├── ToyZK.lean        # Theorem 1
    ├── AIRZK.lean        # Theorem 2
    ├── CanonicalZK.lean  # Theorem 3
    └── LagrangeZK.lean   # Theorem 4
```

## Building

This is a Lean 4 project managed by `lake`. To build:

```bash
lake build
```

## Status

| Component | Status |
|-----------|--------|
| Lemma 1 (Evaluation) | Complete |
| Lemma 2 (Decoupling) | Complete |
| Lemma 3 (AIR) | Complete |
| Lemma 4 (Canonical) | Complete |
| Lemma 5 (Lagrange) | Complete |
| Theorem 1 (Toy ZK) | Complete |
| Theorem 2 (AIR ZK) | Complete |
| Theorem 3 (Canonical ZK) | Complete |
| Theorem 4 (Lagrange ZK) | Complete |

**Build Status**: 100% (2534 jobs) - No sorries, no axioms, no incomplete proofs

## References

- Paper: [A note on adding zero-knowledge to STARKs](https://eprint.iacr.org/2024/1037) (Haböck & Kindi, 2024)
- [Original splat repo](https://github.com/bkase/splat): Succinct proofs preliminaries
