import Lake
open Lake DSL

package aks701 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "294b7c26a7cac74c34b43ddace82c85ebff331b1"

lean_lib AKS

@[default_target]
lean_lib AKS701
