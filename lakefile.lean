import Lake
open Lake DSL

package «prosto» where
  version := v!"0.1.0"
  -- The course files are not `module` files; without this, Lake logs one warning per Mathlib
  -- import and copies these logs transitively into every .trace (1.7 GB each, lake crashes).
  allowNonModules := true

-- Mathlib pinned by commit (master, December 2026); `lake exe cache get` fetches its cache.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

@[default_target]
lean_lib ProSto
