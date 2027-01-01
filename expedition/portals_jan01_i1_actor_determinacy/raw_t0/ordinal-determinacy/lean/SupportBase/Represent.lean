import SupportBase.Seeds

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {fixed : Bool}
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {r : Family D} {a b c d R T Y : Z}

def programs (D Y : Z) := powers D (prod (Cantor D) Y)

def Represents (fixed : Bool) (r : Family D) (Y x : Z) :=
  ∃ f ∈ programs D Y, r.Has f ∧ ∃ t ∈ Cantor D, (fixed = true → t = ∅) ∧ ev f t = x

theorem programs_mem (m : ModelsZF D) (h : Y ∈ D) : programs D Y ∈ D :=
  m.power _ (m.product (cantor_mem m) h)

theorem represents_real (m : ModelsZF D) (h : Cantor D ⊆ Y) :
    Uses D (fun r => ∀ x ∈ Cantor D, Represents false r Y x) := by
  have hx := cantor_mem m
  have t : graphOn (Cantor D) id ∈ D := graph_mem m hx (by unfold id; model)
  have a : graphOn (Cantor D) id ∈ programs D Y :=
    mem_powers.mpr ⟨t,(graph_fn (q := id) fun _ c => h c).1⟩
  exact (Uses.one t).gives fun _ _ k _ c => ⟨_,a,k,_,c,by simp,ev_graph c⟩

theorem represents_ord (m : ModelsZF D) (hy : Y ∈ D) :
    Uses D (fun r => ∀ x ∈ Y, r.Has x → Represents fixed r Y x) := by
  have hx := cantor_mem m
  have t : graphOn Y (fun y => graphOn (Cantor D) (fun _ => y)) ∈ D :=
    graph_mem m hy (by model)
  apply (Uses.one t).gives
  intro r a c x h k
  have e := m.trans _ hy h
  have b : graphOn (Cantor D) (fun _ => x) ∈ D := graph_mem m hx (by model)
  have v : graphOn (Cantor D) (fun _ => x) ∈ programs D Y :=
    mem_powers.mpr ⟨b,(graph_fn (q := fun _ => x) fun _ _ => h).1⟩
  have z : ∅ ∈ Cantor D := mem_powers.mpr ⟨m.empty,empty_subset _⟩
  exact ⟨_,v,Family.graph_app a c k h,_,z,fun _ => rfl,ev_graph z⟩

theorem four (m : ModelsZF D) (ha : a ∈ Cantor D) (hb : b ∈ Cantor D)
    (hc : c ∈ Cantor D) (hd : d ∈ Cantor D) :
    ∃ t ∈ Cantor D, Game.col D (natZ 0) t = a ∧ Game.col D (natZ 1) t = b ∧
      Game.col D (natZ 2) t = c ∧ Game.col D (natZ 3) t = d := by
  classical
  let f := fun i => if i = natZ 0 then a else if i = natZ 1 then b else if i = natZ 2 then c else d
  have e (i : Z) : f i ∈ D := by
    apply m.trans _ (cantor_mem m)
    unfold f
    split_ifs <;> assumption
  have t := finite_graph m f (fun i _ => e i) 4
  have eq (n : ℕ) (l : n < 4) (x) (p : x ∈ Cantor D) (q : f (natZ n) = x) :
      Game.col D (natZ n) (joinReal D (graphOn (natZ 4) f)) = x := by
    have v := (ev_graph (q := f) (natZ_lt.mpr l)).trans q
    exact (Game.unjoin m (natZ_in_omega n) (v.symm ▸ p : ev (graphOn (natZ 4) f) (natZ n) ∈ Cantor D)).trans v
  exact ⟨_,join_real m t,eq 0 (by decide) _ ha (by simp [f]),
    eq 1 (by decide) _ hb (by simp [f,natZ_inj]),eq 2 (by decide) _ hc (by simp [f,natZ_inj]),
    eq 3 (by decide) _ hd (by simp [f,natZ_inj])⟩

end
end VerificationMaster.Support
