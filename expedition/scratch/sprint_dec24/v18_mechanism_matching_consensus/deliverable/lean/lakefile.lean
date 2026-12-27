import Lake
open Lake DSL

package mechanismConsensus where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Core library only, no external packages. -/
@[default_target]
lean_lib MechanismConsensus
