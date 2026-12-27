import Lake
open Lake DSL

package rigidityCollapse where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Core library only, no external packages. -/
@[default_target]
lean_lib RigidityCollapse
