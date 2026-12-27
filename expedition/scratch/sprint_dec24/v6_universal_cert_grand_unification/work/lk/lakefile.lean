import Lake
open Lake DSL

package universalCertUnification where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- One file, Lean core only, no external packages. -/
@[default_target]
lean_lib UniversalCertUnification
