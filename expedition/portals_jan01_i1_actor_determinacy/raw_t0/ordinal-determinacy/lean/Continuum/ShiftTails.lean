import Continuum.ShiftWorld

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit
open UniversalDet.Limit.Family (carrier relation)
open CanonicalContinuum.Long (Restores)
variable {M V U G H X P R D F B : Z} {φ ψ : Form (Fin 1)}
variable {α β γ δ ε τ ρ κ i j k : Ord}
local notation "S₀" => stages φ M
local notation "W₀" => extension M G
variable (w : Restores (pres φ) U M G P R)
include w

theorem bounded (h : k.toZFSet ∈ M) (e : Boundary i) (l : i < k)
    (small : τ < (S₀ i).γ) :
    Long.KeepsLists (world φ M G i) (world φ M G k) τ := by
  let r := layer (φ := φ) w.basis w.count h
  have u := setup (φ := φ) w.basis w.count h
  have st := r.staged (fun _ k => (u _ k).top) (fun _ k => (u _ k).reservoir)
  have lv := levels (C := r.coding) (fun _ k => k.2) u
  have g : GenericOver r.alphabet M (G ∩ (S₀ k).P) := by
    change Generic M (S₀ k).P r.alphabet.relation _
    rw [r.rel_eq]
    exact (prefix_filter w h).1
  have a := st.early lv g
  have v := w.basis.model.trans _ (u _ l).ctx.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr small)
  have z := quotient_distributive st.pres w.basis.model (st.realized lv) (st.tokens lv) e
    l g (st.real g) v (fun _ q => a.rank _ q _)
    (fun _ q y => small.trans (a.smaller _ q _ y))
    (fun _ q => small.trans_eq (a.fixed _ l _ q).symm) ((a.level _ l).dc _ small)
  dsimp only at z
  rw [st.earlier _ l, restrict w h l] at z
  exact z

theorem preserved (h : i.toZFSet ∈ M) (e : Boundary i) (small : τ < (S₀ i).γ) :
    Long.KeepsLists (world φ M G i) W₀ τ := by
  constructor
  · intro f a t
    obtain ⟨_,l,k,x⟩ := appears w h a
    exact (bounded w k e l small).1 _ x t
  intro B b f a t Y y s
  obtain ⟨_,l,k,x⟩ := appears w h y
  exact (bounded w k e l small).2 _ b _ a t _ x s

theorem tail (h : i.toZFSet ∈ M) (e : Boundary i) :
    Arithmetic.ShortLists (world φ M G i) W₀ (S₀ i).γ :=
  ⟨world_model w h,w.zfc.1,world_in w h,fun _ s => (preserved w h e s).1⟩

theorem empty_prefix : world φ M G 0 = M := by
  have h : (0 : Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact w.basis.model.empty
  let r := layer (φ := φ) w.basis w.count h
  have u := setup (φ := φ) w.basis w.count h
  have st := r.staged (fun _ k => (u _ k).top) (fun _ k => (u _ k).reservoir)
  have eq : (S₀ 0).P = {r.coding.code r.top} := empty_stage st.pres r.alphabet rfl r.top
  have g := (prefix_filter w h).1
  have a := (built_at φ w.basis w.count h).valid.ctx.base
  rw [eq] at a g
  unfold world
  rw [eq]
  exact one_extension a g

end
end CanonicalContinuum.Flat.Shift
