import Lake
open Lake DSL

package «prosto» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0-rc2"

@[default_target]
lean_lib ProSto
