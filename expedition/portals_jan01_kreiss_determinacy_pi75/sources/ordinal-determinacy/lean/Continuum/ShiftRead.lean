import Continuum.ShiftTails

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

theorem row_factor (hi : i.toZFSet ∈ M) :
    TwoStep (world φ M G i) (world φ M G (i+1)) (S₀ i).γ (S₀ i).δ ∧
    (Chosen M S₀ ∅ i → Passage (world φ M G i) (world φ M G (i+1)) (S₀ i).γ (S₀ i).δ) := by
  let k : Ord := i+1
  have h : k.toZFSet ∈ M := succ_mem w.basis.model hi
  let r := layer (φ := φ) w.basis w.count h
  have u := setup (φ := φ) w.basis w.count h
  have st := r.staged (fun _ k => (u _ k).top) (fun _ k => (u _ k).reservoir)
  have lv := levels (C := r.coding) (fun _ k => k.2) u
  have g : GenericOver r.alphabet M (G ∩ (S₀ k).P) := by
    change Generic M (S₀ k).P r.alphabet.relation _
    rw [r.rel_eq]
    exact (prefix_filter w h).1
  have lt : i < k := lt_succ _
  have eq : front M S₀ (G ∩ (S₀ k).P) r.frame.endPt i = world φ M G i := by
    change front M S₀ (G ∩ (S₀ k).P) k i = _
    rw [front,ite_eq_left lt,restrict w h lt]
    rfl
  have last : front M S₀ (G ∩ (S₀ k).P) r.frame.endPt (i+1) = world φ M G (i+1) := by
    change front M S₀ (G ∩ (S₀ k).P) k k = _
    rw [front,ite_eq_right (lt_irrefl _)]
    rfl
  rw [← eq,← last]
  exact ⟨st.pieces lv g lt,fun z => st.passage lv r.top_empty g lt z⟩

omit w in
def levelsOf (φ : Form (Fin 1)) (M : Z) (i : Ord) := (stages φ M (3*i)).γ

theorem realized_block (l : i.toZFSet ∈ W₀) :
    Arithmetic.RealizedBlock W₀ (levelsOf φ M i) (levelsOf φ M (i+1))
      (Diagram.Bit M i.toZFSet) := by
  have m := w.basis.model
  have a := w.present.ordinals l
  have b := scale_mem m a
  have c := succ_mem m b
  have d := succ_mem m c
  have e := scale_mem m (succ_mem m a)
  have x := (built_at φ w.basis w.count b).valid.start ⟨i,rfl⟩
  have y := (built_at φ w.basis w.count c).valid.middle
  have z := (built_at φ w.basis w.count d).valid.bit
  have f := (built_at φ w.basis w.count e).valid.next
  have p := (row_factor w b).2 x
  have q := (row_factor w c).2 y.2
  rw [y.1] at q
  have r := (row_factor w d).1
  rw [z.1,z.2,← next_block] at r
  have t := tail w e ⟨i+1,rfl⟩
  rw [f] at t
  rw [levelsOf,levelsOf,f]
  exact p.decode q r t

theorem first_column (h : X ∈ rankIn M (S₀ (0+1)).γ) (n : X.Nonempty) :
    ∃ f ∈ W₀, Approx.Surjects (S₀ 0).γ.toZFSet X f := by
  have z : (0 : Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact w.basis.model.empty
  have a := (built_at φ w.basis w.count z).valid.start zero_boundary
  have p := (row_factor w z).2 a
  have k := succ_mem w.basis.model z
  have e : (S₀ (0+1)).γ = (S₀ 0).δ := by
    have l := (built_at φ w.basis w.count (succ_mem w.basis.model
      (scale_mem w.basis.model z))).valid.middle.1
    rwa [mul_zero] at l
  rw [e] at h
  obtain ⟨f,v,g⟩ := p.row.covers p.model (world_up w z) (built_at φ w.basis w.count z).valid.ctx.high
    p.level h n
  exact ⟨_,world_in w k v,g⟩

end
end CanonicalContinuum.Flat.Shift
