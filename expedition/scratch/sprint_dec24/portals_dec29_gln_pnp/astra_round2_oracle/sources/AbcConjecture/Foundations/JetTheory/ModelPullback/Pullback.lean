module

public import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {K : Type} [Field K]

structure Below (W : LeveledPartitionPartyModel K) where
  M : FiniteLengthSystem.{0} K
  φ : M.toPP.Hom W.M.toPP
  keeps : FiniteLengthSystem.PreservesLength φ
  F : LeveledPartitionParty Name → M.F
  map_F : ∀ x : LeveledPartitionParty Name, x.Plus → FiniteLengthSystem.mapFiltration₂ φ (keeps Unit) (F x) = W.F x
  act : FiniteLengthSystem.Act (GG Name) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι), φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)

namespace Below
variable {W : LeveledPartitionPartyModel K} (b : Below W)
theorem app_step {x : LeveledPartitionParty Name} (h : x.Plus) (a : ℝ) : b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by
  rw [← b.map_F x h, FiniteLengthSystem.mapFiltration_step]
theorem map_injective : Function.Injective (FiniteLengthSystem.mapFiltration₂ b.φ (b.keeps Unit)) := (FiniteLengthSystem.isometry_mapFiltration₂ _ _).injective
theorem mass : b.M.mass = 1 := b.keeps.mass.symm.trans W.mass
theorem act_F (g : GG Name) (x : LeveledPartitionParty Name) (a : ℝ) (h : x.Plus) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a := b.keeps.injective <| by
  rw [b.map_act, b.app_step h, b.app_step (h.move g.2), W.act_F g x a h]
theorem length_inf_step {x x' : LeveledPartitionParty Name} (h : x.Plus) (h' : x'.Plus) (a a' : ℝ) :
    FiniteLengthSystem.lg (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      FiniteLengthSystem.lg (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.keeps, b.φ.app_inf, b.app_step h, b.app_step h']
theorem chain : ChainNormal LeveledPartitionParty.Plus b.F := fun I x x' h h' hc p q r hp hq hr a a' =>
  (b.length_inf_step h h' a a').trans (W.chain I x x' h h' hc p q r hp hq hr a a')
theorem normal (x x' : LeveledPartitionParty Name) (h : x.Plus) (h' : x'.Plus) : ∃ p q r, ∀ a a',
    FiniteLengthSystem.lg (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = normalCorner p q r a a' := by
  simpa only [b.length_inf_step h h'] using W.normal x x' h h'
theorem scale (ξ : ℝ≥0) (x : LeveledPartitionParty Name) (hξ : ξ ≠ 0) (h : x.Plus) : b.F (x.scale ξ) = ξ • b.F x :=
  b.map_injective <| by
    have plus : (x.scale ξ).Plus := h.imp fun _ hI => hI.scale (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ))
    rw [FiniteLengthSystem.mapFiltration_smul₂, b.map_F _ plus, b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset Name) (x x' : LeveledPartitionParty Name) (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') :
    b.F (x.add x') = b.F x ⊞₂ b.F x' := b.map_injective <| by
  rw [FiniteLengthSystem.mapFiltration_box, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F _ ⟨_, h⟩, b.map_F _ ⟨_, h'⟩, W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset Name) (x : LeveledPartitionParty Name) (h : x.IsOn I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (LeveledPartitionParty.F (fine I))) ⊞₂ b.F x := b.map_injective <| by
  rw [FiniteLengthSystem.mapFiltration_box, FiniteLengthSystem.mapFiltration_smul₂, b.map_F _ ⟨_, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, LeveledPartitionParty.isOn_F le_rfl⟩,
    b.map_F _ ⟨_, h⟩, W.lift ϱ I x h]
theorem dist_F {x x' : LeveledPartitionParty Name} (h : x.Plus) (h' : x'.Plus) : dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (FiniteLengthSystem.isometry_mapFiltration₂ _ _).dist_eq]
theorem lift_dist (ϱ : ℝ≥0) (I : Finset Name) (x x' : LeveledPartitionParty Name) (h : x.IsOn I) (h' : x'.IsOn I) :
    dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_F ⟨_, h.lift ϱ.coe_nonneg⟩ ⟨_, h'.lift ϱ.coe_nonneg⟩, b.dist_F ⟨_, h⟩ ⟨_, h'⟩,
    W.lift_dist ϱ I x x' h h']
theorem length_iSup_step {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → LeveledPartitionParty Name} (h : ∀ i, (y i).Plus) (a : κ → ℝ) :
    FiniteLengthSystem.lg (M := b.M) (⨆ i, PP.Sub.col (fun r => v r i) ((b.F (y i)).step (a i))) =
      FiniteLengthSystem.lg (M := W.M) (⨆ i, PP.Sub.col (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.keeps, b.keeps.app_iSup]
  simp only [b.φ.app_col, b.app_step (h _)]
theorem power {m : ℕ} (c : Copies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → LeveledPartitionParty Name) (a : κ → ℝ) (h : ∀ i j, (x i j).IsOn (c.I j)) :
    FiniteLengthSystem.lg (M := b.M) (⨆ i, PP.Sub.col (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      FiniteLengthSystem.lg (M := b.M) (⨆ i, PP.Sub.col (fun r => v r i)
        ((b.F (LeveledPartitionParty.addList (List.ofFn (x i)))).step (a i))) := by
  rw [b.length_iSup_step v fun i => (c.plus_pow (h i)).1, b.length_iSup_step v fun i => (c.plus_pow (h i)).2, W.power c v x a h]

def model : LeveledPartitionPartyModel K where
  M := b.M
  mass := b.mass
  F := b.F
  act := b.act.toAct
  act_length := b.act.lg
  act_F := b.act_F
  chain := b.chain
  normal := b.normal
  scale := b.scale
  add := b.add
  lift := b.lift
  lift_dist := b.lift_dist
  power := b.power
theorem map_smul (g : GG Name) (y : b.model.M.F) :
    FiniteLengthSystem.mapFiltration₂ b.φ (b.keeps Unit) (g • y) = g • FiniteLengthSystem.mapFiltration₂ b.φ (b.keeps Unit) y :=
  Fil.ext (funext fun a => b.map_act g Unit (y.step a))
theorem steps_lift : ∀ U ∈ W.steps, ∃ V ∈ b.model.steps, b.φ.app Unit V = U := by
  rintro _ ⟨x, a, h, rfl⟩
  exact ⟨(b.F x).step a, ⟨x, a, h, rfl⟩, b.app_step h a⟩
theorem cl_eq_univ {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.WordClosure W.steps ι) :
    b.model.M.WordClosure b.model.steps ι = Set.univ := Set.eq_univ_of_forall fun S ε hε => by
  obtain ⟨B, hB, d⟩ := h S ε hε
  obtain ⟨B', hB', rfl⟩ := FiniteLengthSystem.word_lift b.φ b.steps_lift hB
  exact ⟨B', hB', (b.keeps.d1 S B').symm.trans_lt d⟩
end Below

theorem exists_below (W : LeveledPartitionPartyModel K) :
    ∃ b : Below W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.WordClosure W.steps ι := by
  have party : ∀ x : LeveledPartitionParty Name, ∃ y : (W.M.gen W.steps).F, x.Plus →
      FiniteLengthSystem.mapFiltration₂ (W.M.genIncl W.steps) (FiniteLengthSystem.keepsLg_genIncl Unit) y = W.F x := fun x => by
    by_cases h : x.Plus
    · obtain ⟨y, hy⟩ := (FiniteLengthSystem.range_mapFiltration_genIncl (M := W.M) (𝒰 := W.steps)).ge
        fun a => FiniteLengthSystem.mem_cl_of_word (.gen ⟨x, a, h, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using party
  obtain ⟨act, hact⟩ := FiniteLengthSystem.Act.exists_gen (𝒰 := W.steps) ⟨W.act, W.act_length⟩
    fun g _ hU => FiniteLengthSystem.mem_cl_of_word (LeveledPartitionPartyModel.Word.act (.gen hU) g)
  exact ⟨⟨_, _, FiniteLengthSystem.keepsLg_genIncl, F, hF, act, hact⟩, fun _ _ => FiniteLengthSystem.range_genIncl⟩

end AbcFoundations.JetTheory
