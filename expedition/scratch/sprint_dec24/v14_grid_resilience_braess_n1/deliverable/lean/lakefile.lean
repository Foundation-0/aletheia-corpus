import Lake
open Lake DSL

package gridResilience where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Lean core only, no external packages. The root file imports every module. -/
@[default_target]
lean_lib GridResilience
