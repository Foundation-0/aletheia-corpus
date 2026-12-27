import Lake
open Lake DSL

package axiomDeletionPhysics where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- A self-contained ring normaliser and ordered-field toolkit. No external packages. -/
lean_lib ExactRing

@[default_target]
lean_lib AxiomDeletionPhysics
