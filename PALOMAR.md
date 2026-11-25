# Palomar submission preparation

This branch prepares the repository for a submission to the
[Palomar Registry](https://palomar-registry.org/) following its
[how-to-submit](https://palomar-registry.org/how-to-submit) guidance.
Every preparation step short of the actual submission is on this branch.

## State of the preparation

| Requirement | State |
|---|---|
| Public GitHub repository | already satisfied |
| `lean-toolchain` at a supported release (v4.36.0, floor v4.35.0-rc2) | already satisfied |
| `lakefile.lean` with committed `lake-manifest.json` | already satisfied |
| Every regular `.lean` file uses `module`, at most 10,000 lines | done (largest file is 6,309 lines) |
| Git dependencies pinned to full SHAs over public `https://github.com/...` URLs | already satisfied |
| One licence file at the root, SPDX-detectable, matching metadata | done (Apache-2.0) |
| `Challenge.lean` (at most 1,000 lines and 100 KiB, Mathlib-only imports) | done (352 lines) |
| `Solution.lean` with proved counterparts | done |
| `comparator.json` | done |
| `formalization.yaml` (v0.4) | done (passes the template validator) |
| Palomar preflight workflow | done (`.github/workflows/palomar-preflight.yml`, pinned) |
| Mechanical preflight (`status: pass`) | blocked, see below |

The selected Comparator declarations are the paper's Lemma 1
witness-independence laws, which the coverage ledger records as the checked
declarations for the `lem:evaluation` item:

- `ZkStarksPaper.witness_independence_of_card_mul_le`
- `ZkStarksPaper.jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le`

The Challenge states them over definitions restated directly from Mathlib,
with deliberate `sorry` holes. The Solution restates the same definitions
identically and delegates to the development's checked theorems
`ZkStarks.Prob.witness_independence_of_card_mul_le` and
`ZkStarks.jointRandomizedWitnessEvaluationProbabilityMeasure_witness_independent_of_card_mul_le`.
Both depend only on the three permitted axioms.

## Remaining engineering item

The local mechanical check, run as `lake comparator` with the
`comparator.json` configuration and the no-sandbox option (bubblewrap is
unavailable on macOS), still fails one deep recursive constant comparison:

```
error: Const does not match between challenge and target
'ZkStarksPaper.PolynomialsDegreeLt.fromCoeffs._proof_2'
```

Everything above that constant passes. The two theorem statements
elaborate identically: dumping both types with `pp.explicit` and
`pp.universes` from the two modules and diffing them token by token shows
zero differences. The `fromCoeffs._proof_2` constants also print
identically from both modules under the same settings, universes included,
so the mismatch sits below what the printer shows, inside the LeanExport
serialization that the comparator compares.

The next step for a submission is to restructure
`PolynomialsDegreeLt.fromCoeffs` so that its inline property proof does not
enter the compared constant chain. Naming the property lemma and giving it
a term-mode proof is one option. Rebuilding the Fintype instance through
Mathlib's `Polynomial.degreeLTEquiv` machinery is another. After that
change, rerun the preflight workflow and submit only once it reports
`status: pass`.

## Root causes found while preparing the pair

These are recorded so the next session does not rediscover them.

1. Comparator compares structure, not definitional equality. The
   comparator's `Lake.Check.Compare` requires the Challenge and Solution
   declarations to be structurally identical exports, and it recursively
   compares every constant used in the statements, including definition
   bodies. A Solution that states the theorems over the development's own
   constants fails even when the two statements are definitionally equal,
   because the constant names differ.
2. Instance auto-names carry module-derived disambiguators. When a
   restated instance has the same base name as an imported one, Lean
   appends a suffix that depends on the module (`..._challenge`,
   `..._solution`), and the two modules then bake differently named
   constants into their statements. Every restated instance needs an
   explicit identical name. This repository names its restated instances
   `instGaloisFieldFintype` and `instGaloisFieldLinearOrder`.
3. Instance synthesis is context-sensitive. `Finset.biUnion` and
   `Finset.image` bake the synthesized `DecidableEq` into the elaborated
   body of `galoisOrbit`. A Mathlib-only Challenge picks
   `Classical.propDecidable`, while the same text in a module that imports
   the development picks the development's `LinearOrder`. The Challenge and
   Solution therefore pin the decidable arguments explicitly in the body
   of `galoisOrbit`, which makes both modules elaborate identically.
4. Proof delegation crosses unexposed Mathlib definitions. The delegation
   in the Solution unfolds the restated measure definitions down to
   `Measure.map` and `Measure.count` applications. This works because every
   restated definition is exposed and the baked instances unfold to the
   same top structures. The elaborator accepted the delegation only after
   the decidable arguments were pinned (item 3).
5. The module-system port required its own fixes, already committed on
   this branch as part of the Lean 4.36 work: `meta` directive expanders in
   the Verso layout, the `html%{}` syntax, and `@[expose]` sections in
   every source file.

## Files added on this branch

`Challenge.lean` is the audited statement file. `Solution.lean` is the
proved counterpart. `comparator.json` configures the comparison.
`formalization.yaml` holds the v0.4 provenance metadata. `LICENSE` carries
the Apache-2.0 text. `.github/workflows/palomar-preflight.yml` is the
pinned reusable preflight to run manually after pushing the final
snapshot. `scripts/check.sh` now builds `Solution` under the strict gate,
while `Challenge` stays outside it because its deliberate `sorry` is
expected to trip a warnings-as-errors build.
