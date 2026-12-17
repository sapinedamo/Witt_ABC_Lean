import Lake
open Lake DSL

package wittABC where
  version := v!"0.3.0"
  fixedToolchain := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  srcDir := "Vendor/OpenAI"
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib WittABC
