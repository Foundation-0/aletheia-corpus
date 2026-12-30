module

public import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

namespace Fil
variable {L L' : Type*} [RkLat L] [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def KeepsPair (x y : Fil L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem KeepsPair.dist_eq {x y : Fil L} (h : KeepsPair f x y) :
    dist (mapVal f hv ht x) (mapVal f hv ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [dist_def, ell, ValLat.rel, mapVal_step, hv, h _ _, h']

theorem KeepsPair.mapVal_box {x y : Fil L} (h : KeepsPair f x y) :
    mapVal f hv ht (x ⊞₂ y) = mapVal f hv ht x ⊞₂ mapVal f hv ht y :=
  mapVal_box_of_dist f hv ht (h.dist_eq hv ht)

include hv ht in
theorem KeepsPair.smul_left {x y : Fil L} (h : KeepsPair f x y) (t : ℝ≥0) : KeepsPair f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [smul_def, scale_zero, const_step]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, hv]
    · rw [map_bot_of_val f hv, bot_inf_eq, bot_inf_eq, RkLat.val_bot, RkLat.val_bot]
  · rw [smul_step ne, h]
end Fil

namespace LeveledPartitionPartyModel
variable {K K' : Type} [Field K] [Field K'] (A : LeveledPartitionPartyModel K)

structure Carrier (N : FiniteLengthSystem.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : FiniteLengthSystem.Act (GG Name) N) : Prop where
  lg : ∀ S, FiniteLengthSystem.lg (f S) = FiniteLengthSystem.lg S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : LeveledPartitionParty Name, x.Plus → x'.Plus → Fil.KeepsPair f (A.F x) (A.F x')
  power : ∀ {m} (c : Copies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → LeveledPartitionParty Name) (a : κ → ℝ), (∀ i j, (x i j).IsOn (c.I j)) →
    FiniteLengthSystem.lg (M := N) (⨆ i, PP.Sub.col (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      FiniteLengthSystem.lg (M := N) (⨆ i, PP.Sub.col (fun r => v r i)
        (f ((A.F (LeveledPartitionParty.addList (List.ofFn (x i)))).step (a i))))

variable {A} {N : FiniteLengthSystem.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : FiniteLengthSystem.Act (GG Name) N} (h : A.Carrier N f b)

def Carrier.model : LeveledPartitionPartyModel K' where
  M := N
  mass := by rw [FiniteLengthSystem.mass, ← h.top, h.lg, ← A.mass, FiniteLengthSystem.mass]
  F x := Fil.mapVal f h.lg h.top (A.F x)
  act := b.toAct
  act_length := b.lg
  act_F g x a hx := (h.act g _).trans (congrArg f (A.act_F g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, Fil.mapVal_smul]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).mapVal_box]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, LeveledPartitionParty.isOn_F le_rfl⟩ ⟨I, hx⟩).smul_left h.lg h.top ϱ).mapVal_box,
      Fil.mapVal_smul]
  lift_dist ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).dist_eq h.lg h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_eq h.lg h.top,
      A.lift_dist ϱ I x x' hx hx']
  power := h.power

end LeveledPartitionPartyModel

end AbcFoundations
