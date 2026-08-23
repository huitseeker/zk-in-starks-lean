import ZkStarks.Basics
import ZkStarks.LagrangeCode
import ZkStarks.Polynomials
import ZkStarks.ExtensionField
import ZkStarks.Prob
import ZkStarks.Lemmas.Evaluation
import ZkStarks.Lemmas.Decoupling
import ZkStarks.Lemmas.AIR
import ZkStarks.Lemmas.AIRSemantics
import ZkStarks.Lemmas.AIRSatisfaction
import ZkStarks.Lemmas.EnvelopeDescent
import ZkStarks.Prob.AIRPaper
import ZkStarks.Prob.AIRQuotient
import ZkStarks.Prob.Canonical
import ZkStarks.Lemmas.Canonical
import ZkStarks.Lemmas.Lagrange
import ZkStarks.Lemmas.Permutation
import ZkStarks.Theorems.ToyZK
import ZkStarks.Theorems.AIRZK
import ZkStarks.Theorems.CanonicalZK

/-! # ZK in STARKs: Formalization

This project formalizes the lemmas and theorems from "A note on adding zero-knowledge to STARK"
by Ulrich Haböck and Al Kindi.

## Paper Reference Mapping

- `ZkStarks.Lemmas.Evaluation`: Lemma 1 (Extension field evaluation)
- `ZkStarks.Lemmas.Decoupling`: Lemma 2 (Decoupling Lemma) and
  Protocol 2 (FRI batch evaluation proof with zk [BSCR+19])
- `ZkStarks.Theorems.ToyZK`: Protocol 1 (Toy IOP using FRI) and
  Theorem 4 (perfect honest-verifier zero-knowledge)
- `ZkStarks.Lemmas.AIR`, `ZkStarks.Lemmas.AIRSemantics`,
  `ZkStarks.Prob.AIRPaper`, and `ZkStarks.Theorems.AIRZK`:
  Protocol 3 (IOP for AIR using DEEP-ALI), Lemma 3 (Quotient components),
  and Theorem 6 (perfect honest-verifier zero-knowledge)
- `ZkStarks.Lemmas.Canonical`, `ZkStarks.Prob.Canonical`, and
  `ZkStarks.Theorems.CanonicalZK`: the canonical decomposition theorem path
- `ZkStarks.Lemmas.Lagrange`: Lemma 5 and Theorem 8 for the Lagrange
  decomposition path

## Terminology

Some declaration names use Lean proof-engineering terminology. `Layer 1` means
the witness-evaluation part proved from Lemma 1 (Extension field evaluation).
`Layer 2` means the witness-plus-quotient queried transcript in Protocol 3
(IOP for AIR using DEEP-ALI), including Lemma 3 (Quotient components). `Layer 3`
means deterministic FRI/batching transcript maps associated with Protocol 2
(FRI batch evaluation proof with zk [BSCR+19]). A `pushforward` theorem is the
measure-theoretic form of the paper's distribution-equality step through a
deterministic transcript map. A `conservative extension` theorem is an internal
packaging lemma showing that a richer transcript still recovers the
witness-query distribution equality used for perfect honest-verifier
zero-knowledge.

## Architecture

- `ZkStarks.Basics` - Basic linear algebra over finite fields
- `ZkStarks.Polynomials` - Polynomial spaces and vanishing polynomials
- `ZkStarks.ExtensionField` - Extension fields and Galois theory basics
- `ZkStarks.Prob` - Uniform, product, AIR, and canonical measure helpers

## References

- Paper: "A note on adding zero-knowledge to STARK" (2024)
-/

namespace ZkStarks

/-- Primary paper-facing theorem aliases for audit navigation. -/
def paperFacingEntryPoints : List String :=
  [ "ZkStarks.theorem4_protocol1_toy_iop_hvzk",
    "ZkStarks.theorem6_protocol3_hvzk",
    "ZkStarks.theorem8_lagrange_modeled_hvzk" ]

end ZkStarks
