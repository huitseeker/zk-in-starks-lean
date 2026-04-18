import ZkStarks.Prob.Uniform

/-! ## Aristotle Target: Randomized Evaluation Uniformity

This file previously contained target lemmas for ambient randomized-evaluation
uniformity. The ambient direct-equality helpers have been removed; the completed
main path now lives in `ZkStarks.Prob.Uniform` as range-valued theorems such as
`randomizedWitnessEvaluationProbabilityMeasure_eq_uniformRangeAmbient`.

The proof uses the affine change-of-variables approach:
1. Randomized witness evaluation restricts to an affine bijection on the
   corrected evaluation range
2. Counting/probability measure is invariant under bijections
3. Therefore the randomized witness law is the ambient pushforward of the
   uniform range measure

These results enable the main `witness_independence_of_card_mul_le` theorem.
-/

namespace ZkStarks.Prob

-- All definitions and lemmas from this file have been integrated into
-- ZkStarks.Prob.Uniform and are available by importing that module.

end ZkStarks.Prob
