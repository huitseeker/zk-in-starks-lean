import Lake

open Lake DSL

package ZkStarksPaper where
  allowNonModules := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

require verso from git
  "https://github.com/leanprover/verso.git" @ "v4.36.0"

@[default_target]
lean_lib ZkStarks

lean_lib ZkStarksCompare

lean_exe generateZkStarksComparison where
  root := `ZkStarksCompare.Main
