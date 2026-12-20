import Lake

open Lake DSL

package ZkStarksPaper

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

require verso from git
  "https://github.com/leanprover/verso.git" @ "v4.36.0"

@[default_target]
lean_lib ZkStarks

lean_lib ZkStarksCompare

@[default_target]
lean_lib Challenge

lean_lib ChallengeV2

@[default_target]
lean_lib Solution

lean_exe generateZkStarksComparison where
  root := `ZkStarksCompare.Main
