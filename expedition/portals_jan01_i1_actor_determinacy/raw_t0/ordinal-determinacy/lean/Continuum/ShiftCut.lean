import Continuum.ShiftDirected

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
open UniversalDet.Limit.Packing UniversalDet.Companion UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Definition CanonicalContinuum.Collapse
open CanonicalContinuum.Long (listModel targetWidth Linked Comparison91)
variable {K Q T A C : Z} {high : Bool}
local notation "Ω₀" => Ordinal.omega0
local notation "W₁" => extension M H

variable {S t : Z}

theorem stage_directed (b : Basis M) (cnt : (M : Set Z).Countable)
    (a : ρ.toZFSet ∈ M) (small : ρ < (S₀ 0).γ) (k : κ.toZFSet ∈ M)
    (g : Generic M (S₀ κ).P (S₀ κ).R G) :
    Directed.Closed M (S₀ κ).P (S₀ κ).R ρ := by
  let r := layer (φ := φ) b cnt k
  have u := setup (φ := φ) b cnt k
  have st := r.staged (fun _ k => (u _ k).top) (fun _ k => (u _ k).reservoir)
  have lv := levels (C := r.coding) (fun _ k => k.2) u
  have gen : GenericOver r.alphabet M G := by
    change Generic M (S₀ κ).P r.alphabet.relation G
    rwa [r.rel_eq]
  have early := st.early lv gen
  have sh (h) (j : h ∈ r.coding.cuts) : ρ < h :=
    small.trans (early.smaller _ j _ (r.coding.direct _ j).limit.pos)
  have y := directed st.pres b.model r.alphabet (st.tower lv) r.top_empty st.tail sh
    (fun j hj x he => (small.trans_le (lv.increasing 0 j zero_boundary bot_le hj)).trans_eq
      (early.fixed j hj x he).symm) a
  rw [r.rel_eq] at y
  exact y

theorem cut_directed (w : Restores (pres φ) U M G P R)
    (l : ListsFrom M V ρ) (small : ρ < (S₀ 0).γ)
    (c : CutOrder (pres φ) M P R κ A S t) :
    Directed.Closed V A S ρ ∧ Directed.Bounded V A S ρ := by
  have s := system φ w.basis w.count
  obtain ⟨rfl,rfl⟩ := s.same w.present.union (Limit.laws w.present.order)
  have k := c.high
  have h : A ⊆ (S₀ κ).P := fun _ i =>
    s.below k (c.proj.sub i) (rankIn_iff.mp (c.union.small i)).2
  have u := w.present
  have g := (s.projection k).generic u.trans u.sep u.order
    (show M ⊆ U from fun _ j => u.trans _ u.ground j) u.generic
  have e := stage_directed w.basis w.count l.width small k g
  have a := Directed.project c.proj h (s.sub k)
    (fun _ _ _ _ => s.incl k) (fun _ a _ b => s.reflects k a b) e
  have z := Directed.lift l c.base.conditions a
  exact ⟨z,Directed.bounded l.outer.1 (l.sub l.width) ⟨_,c.top.1⟩ z⟩

end
end CanonicalContinuum.Flat.Shift
