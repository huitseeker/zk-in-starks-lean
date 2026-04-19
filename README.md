# ZK in STARKs: Lean 4 Formalization

This repository formalizes the perfect honest-verifier zero-knowledge arguments
from Haböck and Kindi, **"A note on adding zero-knowledge to STARK"** (2024).

The scope is intentionally narrow: prove the paper's ZK distributional claims
and the algebraic/probabilistic lemmas they depend on. This is not a production
STARK implementation, a Fiat-Shamir proof, or a concrete soundness-parameter
analysis.

## Current State

There are no explicit proof `sorry`s in the Lean sources. The paper-level
theorems are stated with the same quantified setup hypotheses used by the paper;
lower-level adapters may expose those hypotheses as structures or interfaces.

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
  abstract finite field `K`, splitting of `v_D(X^d)`, and primitive root `ζ`,
  and `AIRPaperQuerySetSetup`, which packages the paper-safe query-set
  assumptions. From those packages, `AIRSemantics.lean` derives the FRI
  root-base function and the `Qbar` query environment, while
  `Theorems/AIRZK.lean` exposes the preferred one-call package-level Layer 2
  theorem `theorem6_protocol3_modeled_layer_two_hvzk`.
  Lower-level splitting-setup, full-domain, and executable rejection-sampler
  theorems remain documented adapters below this paper-facing path. The older
  `GaloisField p e` theorem-wrapper quotient interface is a compatibility
  adapter, not the paper proof object.
- **Theorem 7 / canonical protocol:** witness transcript ZK is proved. The
  canonical quotient-randomizer law is implemented with normalized mass-one and
  exact marginal compatibility, giving a concrete Layer 1+2 wrapper theorem.
- **Theorem 8 (Protocol 3 (IOP for AIR using DEEP-ALI) with Lagrange decomposition):**
  witness-transcript simulator correctness,
  selector-randomized quotient laws, source-translation/component-absorption
  criteria, bounded first-correction extraction from the paper randomization
  formula, preservation of the selector decomposition polynomial, polynomial-
  correction criteria, a modeled Layer 1+2 product transcript theorem, and the
  full queried transcript shape/source pushforward law are present. The current
  full-transcript theorem projects one enlarged witness query law and one
  enlarged quotient query law to the DEEP, shifted-DEEP, and base-domain FRI
  fields of Lemma 5 / Theorem 8, using Lemma 1 (Extension field evaluation) for
  witness independence and selector randomization for quotient independence.
  The Lagrange selector product identity
  `L_i = c_i · ∏_{j≠i} v_{H_j}` is now packaged directly, and the full wrapper
  chooses the paper's absorbing component `d - 1` internally from `0 < d`.
  Selector nonzeroness is reduced to selector normalization, and the paper
  randomization formula now constructs the randomized quotient components
  directly from original components and the first `d - 1` randomizers.
  The preferred public wrapper is now `theorem8_lagrange_modeled_hvzk` over
  `LagrangePaperQuotientDecompositionFacts`. The lower-level wrapper
  `lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_base_lagrange_decomposition`
  remains available when a `LagrangeDecomposition` record is available: it
  consumes the base-field decomposition plus the paper product-selector equality
  `L_i = c_i · ∏_{j≠i} v_{H_j}` and lifts the selector data internally. The
  direct constructor `LagrangePaperDecompositionData.ofBaseProductSelectors`
  accepts the paper-form decomposition identity without first building a
  `LagrangeDecomposition` record. Product-form selector vanishing on other
  cosets, pointwise component recovery on each coset, and nonzero inverse
  normalization at a chosen representative are proved as reusable algebra
  lemmas. The constructor
  `LagrangePaperDecompositionData.ofBaseProductSelectorsOfDegrees` derives the
  global decomposition equality from degree bounds and coset-wise component
  agreement. `LagrangePaperQuotientDecompositionFacts` is now the closest
  paper-facing route: it consumes disjoint cosets, normalized selectors, the
  decomposition identity `q = Σ_i L_i q_i`, and the quotient degree bound, then
  derives coset-wise component agreement and the right-hand degree bound before
  applying
  `theorem8_lagrange_modeled_hvzk`.
  `LagrangePaperCosetSelectorData` and `LagrangePaperCosetDecompositionFacts`
  remain available for lower-level routes from coset-wise agreement and degree
  bounds to
  `lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_coset_selector_data`.
  `LagrangePaperCosetSelectorData` and
  `LagrangePaperCosetDecompositionFacts` do not require a more concrete coset
  model than the paper states; `LagrangePaperSelectorNormalizationData` is only
  an optional sufficient construction of normalized selectors. The lower-level
  wrapper
  `lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_decomposition`
  consumes one `LagrangePaperDecompositionData` package, and
  `lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_formula_normalized`
  exposes the same result without packaging the decomposition data.
  `lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace_of_cosets`
  still accepts a prepackaged `RandomizedLagrangeComponents` object.
  `lagrange_full_protocol_zk_of_query_count_budget_and_shifted_trace` uses
  the paper-shaped enlarged sets `Q_F ∪ g·Q_F ∪ embedded(Q_D)` and
  `Q_F ∪ embedded(Q_D)`, derives the masking budget from
  `e * (2*n_F + n_D) ≤ hdeg`, and derives the embedded `Q_D` trace-avoidance
  obligation from `Q_D ∩ H = ∅`. The lower-level wrappers
  `lagrange_full_protocol_zk`, `lagrange_full_protocol_zk_of_query_sets`,
  `lagrange_full_protocol_zk_of_query_count_budget`, and
  `lagrange_full_protocol_zk_of_query_count_budget_and_trace_parts` remain as
  intermediate adapters for custom query environments.
- **Lemma 2 (Decoupling Lemma) / Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]):**
  the paper-correct extension-field mask source law, mask+batch transcript
  pushforward, concrete DEEP quotient batching formula, explicit bounded-difference
  source translation, and deterministic transcript pushforward theorem are present.

## Paper Coverage

| Paper item | Lean location | Status |
|---|---|---|
| Lemma 1 (Extension field evaluation) | `ZkStarks/Lemmas/Evaluation.lean`, `ZkStarks/Prob/Uniform.lean` | Proved for witness evaluations via corrected range uniformity |
| Lemma 2 (Decoupling Lemma) | `ZkStarks/Lemmas/Decoupling.lean` | Paper-correct extension-field mask law, concrete Protocol 2 (FRI batch evaluation proof with zk [BSCR+19]) DEEP quotient batching formula, explicit bounded-vanishing-difference source translation, and deterministic transcript pushforward theorem present |
| Lemma 3 (Quotient components) | `ZkStarks/Lemmas/AIR.lean`, `ZkStarks/Lemmas/AIRSemantics.lean`, `ZkStarks/Prob/AIRPaper.lean` | Primary paper-shaped AIR Layer 2 measure path and theorem package present over arbitrary finite-dimensional `Ksplit`; `AIRPaperFieldSetup` packages the paper's `K`, `v_D(X^d)` splitting, and primitive root `ζ`; `AIRPaperQuerySetSetup` packages the paper-safe query-set assumptions; together they derive FRI root bases and feed the `Qbar` query-environment constructor; rejection samplers are optional adapters; legacy `GaloisField p e` adapter available |
| Lemma 4 | `ZkStarks/Lemmas/Canonical.lean`, `ZkStarks/Prob/Canonical.lean` | Canonical quotient-randomizer measure path implemented for the modeled Layer 1+2 transcript |
| Lemma 5 / Theorem 8 | `ZkStarks/Lemmas/Lagrange.lean` | Paper-level quantified theorem surface present for the modeled transcript: witness law, selector quotient law, source-translation criterion, component-absorption criterion, product-form selector identities from `L_i = c_i · ∏_{j≠i} v_{H_j}`, factorwise selector-nonzero reduction, product-selector vanishing on other cosets, pointwise component recovery on each coset, finite-set degree criterion for the global decomposition equality, selector-normalization-to-nonzero bridge, inverse normalization constants at chosen representatives, direct paper-formula construction of randomized components, `LagrangePaperQuotientDecompositionFacts`, and public alias `theorem8_lagrange_modeled_hvzk`; lower-level adapter wrappers remain for custom query environments |
| Theorem 4 (The IOP from Protocol 1 (Toy IOP using FRI) is perfect honest-verifier zero-knowledge) | `ZkStarks/Theorems/ToyZK.lean` | Proved for the modeled transcript |
| Theorem 6 (The IOP from Protocol 3 (IOP for AIR using DEEP-ALI) is perfect honest-verifier zero-knowledge) | `ZkStarks/Theorems/AIRZK.lean` | Proved for witness transcript; modeled Layer 2 theorem is quantified over the paper's abstract field and query hypotheses through `AIRPaperProtocol3ProofInputs` and public alias `theorem6_protocol3_modeled_layer_two_hvzk`; generic, full-domain, and sampler-facing routes retained as adapters |
| Theorem 7 | `ZkStarks/Theorems/CanonicalZK.lean` | Proved for witness transcript and concrete modeled Layer 1+2 canonical law |

## Paper-Level Hypotheses

1. **Lemma 5 / Theorem 8 selector algebra.** The preferred paper-facing wrapper
   is quantified over `LagrangePaperQuotientDecompositionFacts`: disjoint
   cosets, normalized product-form selectors, the paper decomposition identity
   `q = Σ_i L_i q_i`, nonempty final coset, and the quotient degree bound below
   the embedded coset-union size. This is intentional: the paper does not
   instantiate a more concrete Lagrange coset family. Denominator constancy is
   available only as an optional sufficient route. Product-form selector
   vanishing, pointwise recovery, coset-wise component agreement, the
   right-hand degree bound, inverse normalization at representatives, and the
   finite-set promotion to a global decomposition equality are derived from
   the paper-level package.
2. **Protocol 3 (IOP for AIR using DEEP-ALI) proof inputs.** The preferred
   package-level API is quantified over `AIRPaperProtocol3ProofInputs`, which
   bundles `AIRPaperFieldSetup` and `AIRPaperQuerySetSetup`. This matches the
   paper: it assumes an abstract finite field `K` with the required splitting
   and root data, and query sets satisfying the paper-safe cardinality/domain
   hypotheses. Concrete fields, samplers, or production parameters are optional
   adapter-level choices, not part of the paper theorem.
3. **Optional documentation/API polish.** The old ambient full-space helper
   lemmas that took direct measure-equality hypotheses have been removed. The
   remaining cleanup is ordinary API polish around compatibility adapters and
   theorem names.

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

- `Assumptions.lean` contains centralized higher-level measure infrastructure.
  All results in this file are now proved; paper-level setup requirements are
  represented as explicit theorem hypotheses or protocol-side side-condition
  packages.
- `Prob/AIRQuotient.lean` contains auxiliary quotient/joint randomizer
  pushforwards. The paper-faithful AIR semantics path is `Prob/AIRPaper.lean`.

## Reference

- Haböck and Kindi, [A note on adding zero-knowledge to STARK](https://eprint.iacr.org/2024/1037), 2024.
