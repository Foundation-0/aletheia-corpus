module

public import AbcConjecture.Foundations.JetTheory.Digits
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.PowerMap
open HCone

section Graph
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}
def lengthStepSpan {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  FiniteLengthSystem.lg (M := M) (⨆ i, PP.Sub.col (fun r => v r i) ((y i).step (a i)))

theorem exists_graph (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      lengthStepSpan v (fun i => (z i).1) a = lengthStepSpan v (fun i => (z i).2) a) :
    ∃ (M₀ : FiniteLengthSystem.{0} K) (φ : M₀.toPP.Hom M.toPP) (ψ : M₀.toPP.Hom N.toPP)
      (hφ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := M) (φ.app Unit S) = FiniteLengthSystem.lg S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := N) (ψ.app Unit S) = FiniteLengthSystem.lg S),
      ∀ z ∈ R, ∃ x, FiniteLengthSystem.mapFiltration₂ φ hφ x = z.1 ∧ FiniteLengthSystem.mapFiltration₂ ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.genIncl 𝒰).app Unit) := fun j =>
    (M.mem_range_genIncl 𝒰).2 (M.word_mem_Cl 𝒰 (.gen ⟨j, rfl⟩))
  have inj := FiniteLengthSystem.hom_injective (ι := Unit) _ (M.length_genIncl 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, hψU, hψ⟩ := FiniteLengthSystem.exists_hom (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (Fil.const_step_of_le le_rfl))) (Fil.const_step_of_le le_rfl)
    (fun ι _ => FiniteLengthSystem.cl_gen (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.length_genIncl 𝒰, FiniteLengthSystem.hom_iSup]
      simp only [PP.Hom.app_col, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.genIncl 𝒰, ψ, M.length_genIncl 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := FiniteLengthSystem.exists_mapFiltration_eq _ (M.length_genIncl 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, Fil.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [FiniteLengthSystem.mapFiltration_step, this]
  exact hψU (some (⟨z, hz⟩, a))
end Graph

theorem fibCone_graph {p : ℕ} [Fact p.Prime] {M₀ M N : FiniteLengthSystem.{0} (Kb p)} (φ : M₀.toPP.Hom M.toPP)
    (ψ : M₀.toPP.Hom N.toPP) (hφ) (hψ) : FibCone₂ (Set.range fun x => (FiniteLengthSystem.mapFiltration₂ φ hφ x, FiniteLengthSystem.mapFiltration₂ ψ hψ x)) where
  zero := ⟨0, Prod.ext (mapFiltration_zero₃ φ hφ) (mapFiltration_zero₃ ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (mapFiltration_smul₃ φ hφ c x) (mapFiltration_smul₃ ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (mapFiltration_box₂ φ hφ x y) (mapFiltration_box₂ ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (isometry_mapFiltration₃ φ hφ).dist_eq, (isometry_mapFiltration₃ ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (rat p), Function.invFun (rat (K := Kb p) p) v ∈ C := fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      rwa [Function.leftInverse_invFun (rat p).injective]
    refine ⟨hR p C x s, Prod.ext ?_ ?_⟩
    · exact (hInf_hom p _ _ _ φ hφ).symm.trans (hInf_congr p _ _ _ _ fun v hv => congrArg Prod.fst (hx _ (node v hv)))
    · exact (hInf_hom p _ _ _ ψ hψ).symm.trans (hInf_congr p _ _ _ _ fun v hv => congrArg Prod.snd (hx _ (node v hv)))

section Power
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
theorem F_sum {J : Type} (s : Finset J) (x : J → LeveledPartitionParty Name) (A : J → Finset Name) (h : ∀ j, (x j).IsOn (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (LeveledPartitionParty.sum s x) = finsetBoxSum s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (LeveledPartitionParty.sum l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, LeveledPartitionParty.sum_empty, W.F_zero]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, LeveledPartitionParty.sum_insert, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (LeveledPartitionParty.isOn_sum _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, finsetBoxSum] using list _ s.nodup_toList

theorem sum_single {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → LeveledPartitionParty Name}
    (h : ∀ i ≠ j, x i = LeveledPartitionParty.zero) : LeveledPartitionParty.sum Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → LeveledPartitionParty.sum s x = LeveledPartitionParty.zero := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact LeveledPartitionParty.sum_empty x
    | insert i s _ ih =>
      rw [LeveledPartitionParty.sum_insert, ih fun h' => hs (Finset.mem_insert_of_mem h'), LeveledPartitionParty.add_zero']
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), LeveledPartitionParty.sum_insert, zero _ (Finset.notMem_erase _ _), LeveledPartitionParty.add_zero']

theorem F_pow_single {m : ℕ} (c : Copies m) (j : Fin m) {x : LeveledPartitionParty Name} (hx : x.IsOn (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zero) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • finsetBoxSum Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).IsOn (c.I' j k) := fun k => hx.move (c.moves j k) (c.moves_off j k)
  have disj : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.disj' (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [Copies.pow, LeveledPartitionParty.addList_ofFn, sum_single j fun i hi => ?_, Function.update_self, LeveledPartitionParty.addList_ofFn, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, LeveledPartitionParty.isOn_sum _ _ _ (fun k _ => on k) fun _ _ _ _ ne => disj ne⟩,
    F_sum _ _ _ on disj]
  · exact congrArg _ (finsetBoxSum_congr₃ fun k _ => (g_F _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, LeveledPartitionParty.move_zero]
    rw [LeveledPartitionParty.addList_ofFn, sum_single ⟨0, c.pos i⟩ fun _ _ => rfl, LeveledPartitionParty.leveledPartitionParty_scale_zero (pos i)]

theorem lengthStepSpan_power {σ : Type} [Fintype σ] {I : σ → Finset Name} (disj : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → Ren} {I' : ∀ α, Fin (q α) → Finset Name}
    (moves : ∀ α k, (fine (I α)).move (g α k).1 = fine (I' α k) ∧ (off (I α)).move (g α k).1 = off (I' α k))
    (disj' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, LeveledPartitionParty.IsOn x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • finsetBoxSum Finset.univ fun k => g α k • W.F x)) :
    lengthStepSpan v (fun i => (z i).1) a = lengthStepSpan v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : Copies (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => disj (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (moves _ k).1, fun j k => (moves _ k).2,
    fun _ _ ne => disj' (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have party : ∀ i, ∃ x : Fin (Fintype.card σ) → LeveledPartitionParty Name, (∀ j, (x j).IsOn (c.I j)) ∧
      (z i).1 = W.F (LeveledPartitionParty.addList (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .zero, fun _ => LeveledPartitionParty.isOn_zero, by rw [c.pow_zero.2, W.F_zero], by rw [c.pow_zero.1, W.F_zero]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .zero) j x, fun j' => ?_, ?_, (F_pow_single c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact LeveledPartitionParty.isOn_zero
    · rw [LeveledPartitionParty.addList_ofFn, sum_single j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using party
  simp only [lengthStepSpan, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end AbcFoundations.JetTheory.PowerMap
