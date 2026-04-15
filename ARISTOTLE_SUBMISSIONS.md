# Aristotle Submissions

Date: 2026-04-14

Environment:
- CLI run from `~/.venv`
- Aristotle client: `aristotlelib 1.0.1`

Notes:
- Aristotle accepted the jobs but warned that this repo is pinned to Lean
  `leanprover/lean4:v4.24.0`, while the service prefers `leanprover/lean4:v4.28.0`.
- The requests were intentionally scoped away from `ZkStarks/Prob/Uniform.lean`.

## Submitted Jobs

| Target file | Goal | Project ID | Initial status |
|-------------|------|------------|----------------|
| `ZkStarks/Aristotle/VanishingPolyFactor.lean` | Prove `X_sub_C_dvd_vanishingPoly_of_mem` | `dc75766f-baa0-4557-940b-65385d77b7af` | `QUEUED` |
| `ZkStarks/Aristotle/VanishingPolyRootsIff.lean` | Prove `vanishingPoly_eval_eq_zero_iff_mem` | `16755ce7-4ea2-4180-a024-78a47f13bfa5` | `QUEUED` |
| `ZkStarks/Aristotle/FrobeniusPeriodic.lean` | Prove `frobenius_periodic` and `frobenius_pow_mod` | `d355e1cb-8242-451a-b447-aaa8a59819a2` | `QUEUED` |

## Retrieval

Example:

```bash
source ~/.venv/bin/activate
export ARISTOTLE_API_KEY=...
aristotle result dc75766f-baa0-4557-940b-65385d77b7af
```
