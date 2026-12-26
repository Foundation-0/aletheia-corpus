/-
Rung 1 (EM / 2D) — the BKT critical coupling `K_BKT = 2/π`.

**IMPORTED, not derived — this is the single most load-bearing honesty label in the program.**
`2/π` is the Nelson–Kosterlitz vortex-marginality value of the 2D-XY universality class: the coupling
at which the Kosterlitz RG separatrix sits (`πK − 2 = 0`). It is taken from established statistical
mechanics. The CLR does NOT produce it — the bulk Shannon CLR provably *repels* from it
(`Rung0_Substrate/CLR.lean` N-CLR-GRAD + `certs/clr_repulsion` N-CLR-REPEL). The fine-structure
derivation imports exactly this one critical value: "137.036 from one imported critical value (2/π)
plus the forced/selected lattice skeleton (z=4)", NOT "zero free parameters".
-/
import Mathlib
import Foundation.Meta

namespace Foundation.Rung1
open Foundation.Meta

/-- The BKT critical coupling `K_BKT = 2/π`. **IMPORTED** (Kosterlitz vortex-marginality, 2D-XY);
not a CLR dynamical output. -/
noncomputable def K_BKT : ℝ := 2 / Real.pi

/-- The Nelson–Kosterlitz marginality condition holds at `K_BKT`: `π · K_BKT = 2`.
(This is arithmetic. The *content* — that the 2D-XY critical point sits at the marginality value —
is the physics IMPORT, recorded by `node_K_BKT_imported`, not by this trivial identity.) -/
theorem pi_mul_K_BKT : Real.pi * K_BKT = 2 := by
  unfold K_BKT
  field_simp

/-- Imported-status node: `K_BKT = 2/π` is taken from established physics, NOT derived. Marked
`assumed` (the closest Lean `NodeKind` to the spine's IMPORTED label). -/
def node_K_BKT_imported : NodeMeta :=
  { decl := ``K_BKT, rung := 1, kind := .assumed, root := .mathematics,
    title := "K_BKT = 2/π — IMPORTED Kosterlitz vortex-marginality value (2D-XY); NOT a CLR output",
    paper := "foundation/docs/COHERENCE_FIRST_FOUNDATION.md §3 (imported ledger), §7" }

/-- The marginality arithmetic as a (trivial) proven node. -/
def node_marginality : NodeMeta :=
  { decl := ``pi_mul_K_BKT, rung := 1, kind := .proven, root := .mathematics,
    title := "Marginality condition at K_BKT: π·K_BKT = 2 (πK−2=0, the NK separatrix)",
    paper := "foundation/docs/COHERENCE_FIRST_FOUNDATION.md §6 (Rung 1)" }

end Foundation.Rung1
