import ZkStarks.Prob.Uniform

/-! ## Aristotle Target: Randomized Evaluation Uniformity

This file previously contained the target lemma `randomizedEval_eq_uniform_of_nonzero`.
This has been **completed and integrated** into the main `ZkStarks.Prob.Uniform`
module as `randomizedEval_eq_uniform_of_nonzero` and `randomizedEval_eq_uniform`.

The proof uses the affine change-of-variables approach:
1. Randomized witness evaluation is an affine bijection on the evaluation space
2. Counting measure is invariant under bijections
3. Therefore the randomized witness measure equals the uniform measure

These results enable the main `witness_independence` theorem.
-/

namespace ZkStarks.Prob

-- All definitions and lemmas from this file have been integrated into
-- ZkStarks.Prob.Uniform and are available by importing that module.

end ZkStarks.Prob
