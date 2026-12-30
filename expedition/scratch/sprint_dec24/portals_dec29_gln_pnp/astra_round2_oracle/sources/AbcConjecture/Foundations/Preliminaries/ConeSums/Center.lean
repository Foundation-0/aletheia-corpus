module

public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.HCone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {S : Set (X × X)} {n n' x x' y z : X}

theorem par_of_nonneg (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ ip z n) (h₂ : 0 ≤ ip z n') : Par n n' z :=
  le_antisymm (ip_add_ip_nonpos_of_box_eq_zero h z) (add_nonneg h₁ h₂)
theorem inner_box_nonneg (h₁ : 0 ≤ ip z x) (h₂ : 0 ≤ ip z y) : 0 ≤ ip z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (coneInner_box_superadditive z x y)

def KeptBy (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, Par q.1 q.2 z
def Centre (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ KeptBy S x ∧ KeptBy S x' ∧ ∀ z, KeptBy S z → Par x x' z}
structure Commuting (S : Set (X × X)) : Prop where
  opp : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  keeps : ∀ q ∈ S, KeptBy S q.1 ∧ KeptBy S q.2

theorem Centre.kept (hx : x ∈ Centre S) : KeptBy S x := hx.choose_spec.2.1
theorem Centre.inner_box_of_mem_centre (hx : x ∈ Centre S) (hy : KeptBy S y) (hz : KeptBy S z) : ip z (x ⊞₂ y) = ip z x + ip z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [box_comm, Par.inner_box_of_parallel o (k y hy) (k z hz), add_comm]
theorem Centre.assoc (hx : x ∈ Centre S) (hy : KeptBy S y) (hz : KeptBy S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [box_comm x (y ⊞₂ z), box_comm y z, Par.assoc o (k z hz) (k y hy), box_comm z, box_comm x y]

namespace Commuting
variable (h : Commuting S)
include h
theorem mem (hn : (n, n') ∈ S) : n ∈ Centre S :=
  ⟨n', h.opp _ hn, (h.keeps _ hn).1, (h.keeps _ hn).2, fun _ hz => hz _ hn⟩
theorem keptBy_box (hx : KeptBy S x) (hy : KeptBy S y) : KeptBy S (x ⊞₂ y) :=
  fun q hq => Par.box (h.opp q hq) (hx q hq) (hy q hq)
theorem flatCone : FlatCone (Centre S) where
  zero := ⟨0, box_zero 0, fun q _ => par_zero _ _, fun q _ => par_zero _ _, fun z _ => by simp [Par]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', opp_smul o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).smul_left a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', oy, ky, ky', cy⟩ =>
    have sum := opp_box oy o (cy x k) (cy x' k')
    ⟨x' ⊞₂ y', sum.1, h.keptBy_box k ky, h.keptBy_box k' ky', fun z hz => sum.2 z (cy z hz) (c z hz)⟩
  add _ hx _ hy _ hz := Centre.inner_box_of_mem_centre hx (Centre.kept hy) (Centre.kept hz)
theorem isCone_orth (hz : KeptBy S z) : JetTheory.IsCone {x | x ∈ Centre S ∧ ip z x = 0} where
  zero := ⟨h.flatCone.zero, coneInner_zero_right z⟩
  smul a x hx := ⟨h.flatCone.smul a x hx.1, by rw [coneInner_smul_right, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.flatCone.box x hx.1 y hy.1, by
    rw [Centre.inner_box_of_mem_centre hx.1 (Centre.kept hy.1) hz, hx.2, hy.2, add_zero]⟩
end Commuting

end AbcFoundations.HCone
