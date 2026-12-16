module
public import ZkStarks.Polynomials
public import ZkStarks.ExtensionField
public import ZkStarks.Prob
public import ZkStarks.Framework.ObservationZK
public import ZkStarks.Framework.IdealOraclePMF
public import ZkStarks.Lemmas.Evaluation
public import ZkStarks.Lemmas.Decoupling
public import ZkStarks.Lemmas.Protocol2Claims
public import ZkStarks.Lemmas.BatchSplit
public import ZkStarks.Lemmas.AIRSemantics
public import ZkStarks.Lemmas.AIRSatisfaction
public import ZkStarks.Lemmas.EnvelopeDescent
public import ZkStarks.Prob.Residues
public import ZkStarks.Lemmas.Canonical
public import ZkStarks.Lemmas.LagrangeMasking
public import ZkStarks.Lemmas.LagrangeDecomposition
public import ZkStarks.Lemmas.Permutation
public import ZkStarks.Theorems.RunningProduct
public import ZkStarks.Theorems.AIRZK
public import ZkStarks.Theorems.Auxiliary
public import ZkStarks.Theorems.AuxiliaryExpansion
public import ZkStarks.Theorems.CoordinateBatch
public import ZkStarks.Theorems.CoordinateComponents
public import ZkStarks.Theorems.CoordinateFFT
public import ZkStarks.Theorems.CanonicalAIRIntegration
public import ZkStarks.Theorems.ToyIdealOracle
public import ZkStarks.Theorems.CanonicalIdealOracle
public import ZkStarks.Theorems.FFTAIRIntegration
public import ZkStarks.Theorems.LagrangeAIRIntegration
public import ZkStarks.Theorems.LagrangeIdealOracle
public section
@[expose] section

/-! # ZK in STARKs: Formalization

The library follows V2 of "Adding Zero-Knowledge to Small-Field STARKs" (revision
46ed3200). The Lemma 1 challenge retains the original ePrint 2024/1037 attribution.

## Paper Reference Mapping

- `ZkStarks.Lemmas.Evaluation`: Lemma 1 (Extension field evaluation)
- `ZkStarks.Lemmas.Decoupling`: Lemma 2 (Decoupling Lemma) and
  Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
- `ZkStarks.Theorems.ToyIdealOracle`: Protocol 1 (Toy IOP using FRI) and
  Theorem 4 (perfect honest-verifier zero-knowledge)
- `ZkStarks.Prob.Residues`,
  `ZkStarks.Theorems.ResidueAIR`, and `ZkStarks.Theorems.AIRZK`:
  Protocol 3 (IOP for AIR using DEEP-ALI), Lemma 3 (Quotient components),
  and Theorem 6 (perfect honest-verifier zero-knowledge)
- `ZkStarks.Lemmas.CanonicalMasking` and
  `ZkStarks.Theorems.CanonicalAIRIntegration`, with
  `ZkStarks.Theorems.CanonicalIdealOracle`: Lemma 4 and Theorem 7 for the
  canonical decomposition
- `ZkStarks.Lemmas.LagrangeMasking`, `ZkStarks.Theorems.LagrangeAIRIntegration`,
  and `ZkStarks.Theorems.LagrangeIdealOracle`: Lemma 5 and Theorem 8 for
  the Lagrange decomposition
- `ZkStarks.Lemmas.BatchSplit` covers the coefficient split and first-fold reads.
- `ZkStarks.Theorems.AuxiliaryExpansion` reduces extension constraints to base
  coordinates for the simulation in `ZkStarks.Theorems.Auxiliary` (Corollary 1).
- `ZkStarks.Theorems.CoordinateComponents` covers Corollary 2 for canonical
  and Lagrange components. `ZkStarks.Theorems.CoordinateFFT` covers the FFT variant.
- `ZkStarks.Theorems.RunningProduct` covers cyclic completeness and abort distance.

## Terminology

Some declaration names use Lean proof-engineering terminology. `Layer 1` means
the witness-evaluation part proved from Lemma 1 (Extension field evaluation).
`Layer 2` means the witness-plus-quotient queried transcript in Protocol 3
(IOP for AIR using DEEP-ALI), including Lemma 3 (Quotient components).
A `pushforward` applies a deterministic observation to a law. Protocol laws
use Mathlib `PMF`, whose type includes normalization. The shared ideal-oracle
framework compares the full honest batch with simulator surrogates before a
normalized randomized continuation.

## Architecture

- `ZkStarks.Polynomials` - Polynomial spaces and vanishing polynomials
- `ZkStarks.ExtensionField` - Extension fields and Galois theory basics
- `ZkStarks.Prob` - Uniform and AIR measure helpers
- `ZkStarks.Prob.Finite` - Finite PMFs and measure adapters
- `ZkStarks.Framework.AIRBatchClaims` and `ZkStarks.Framework.FFTBatchClaims` -
  Batch claims for AIR witnesses and quotient components
- `ZkStarks.Lemmas.AIRSemantics.AmbientField` - Ambient-field AIR definitions
- `ZkStarks.Lemmas.ResidueQueries` - Protocol 3 separation and coprimality
- `ZkStarks.Lemmas.ResidueDecomposition` - Polynomial decomposition by
  exponent residue classes
- `ZkStarks.Theorems.FFTIdealOracle` - Full ideal-oracle laws for FFT
  quotient components

## References

- Paper: "A note on adding zero-knowledge to STARK" (2024)
-/
