module

public import AbcConjecture.Foundations.JetTheory.Bands.Ultraproducts
public import AbcConjecture.Foundations.JetTheory.Bands.MemberOperations
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Sums
variable {K : Type} [Field K] {M N P : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev colSum (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, PP.Sub.col (fun k => t k i) (A i)

omit [Fintype ι] in
theorem length_colSum_degeneration_le (c : FiniteLengthSystem.Degen M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    FiniteLengthSystem.lg (colSum t fun i => c.gr Unit (A i)) ≤ FiniteLengthSystem.lg (colSum t A) := by
  rw [← c.lengthGr κ]
  exact FiniteLengthSystem.length_strictMono.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.gr κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem length_colSum_submatrix {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : FiniteLengthSystem.lg (colSum (t.submatrix r s) (A ∘ s)) = FiniteLengthSystem.lg (colSum t A) := by
  classical
  have ker : PP.Sub.comap (selectionMatrix₂ K r) (⊥ : M.Sub κ') = ⊥ :=
    PP.Sub.ker_eq_bot (s := selectionMatrix₂ K r.symm) (by ext i j; simp [selectionMatrix_mul₂, selectionMatrix₂, Matrix.one_apply, eq_comm])
  rw [FiniteLengthSystem.length_eq_map_add_ker (selectionMatrix₂ K r) (colSum t A), ker, inf_bot_eq, FiniteLengthSystem.length_bot₂, add_zero]
  congr 1
  rw [colSum, colSum, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (PP.Sub.map (selectionMatrix₂ K r)) (PP.Sub.map_sup _) (PP.Sub.map_bot _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, PP.Sub.col_map]
  congr 1
  funext k
  simp [selectionMatrix₂, Matrix.mulVec, dotProduct]

theorem hom_eq_degen_on_word (c : FiniteLengthSystem.Degen M N) (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := N) (φ.app ι A) = FiniteLengthSystem.lg A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.gr Unit U) {A : M.Sub κ} (hA : PP.Word 𝒰 κ A) : φ.app κ A = c.gr κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.gr ι A → φ.app ι A = c.gr ι A :=
    fun h => ValLat.eq_of_le_of_val_le (L := N.Sub _) h ((c.lengthGr _ _).trans (hφ _ _).symm).le
  have of_ge : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.gr ι A ≤ φ.app ι A → φ.app ι A = c.gr ι A :=
    fun h => (ValLat.eq_of_le_of_val_le (L := N.Sub _) h ((hφ _ _).trans (c.lengthGr _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.app_bot]; exact bot_le)
  | inf _ _ x y => exact of_ge (by rw [φ.app_inf, x, y]; exact (c.gr _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.app_sup, x, y]; exact (c.gr _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.app_map, x]; exact c.map_le t _)
  | comap t _ x => exact of_ge (by rw [φ.app_comap, x]; exact c.le_comap t _)

theorem exists_hom_eq_degen (c : FiniteLengthSystem.Degen M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.WordClosure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      FiniteLengthSystem.lg (colSum t fun i => c.gr Unit (A i)) = FiniteLengthSystem.lg (colSum t A)) :
    ∃ φ : M.toPP.Hom N.toPP, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.gr κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, lg⟩ := FiniteLengthSystem.exists_hom M N U (fun x => c.gr Unit (U x)) rfl (c.gr_top Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← length_colSum_submatrix (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← length_colSum_submatrix (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => ValLat.eq_of_dense (L := M.Sub κ) (L' := N.Sub κ) (s := {A | PP.Word 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (FiniteLengthSystem.hom_d1 φ (lg κ) A B).le)
    (ValLat.d1_map_le (c.gr κ).mono (c.lengthGr κ)) fun A hA => hom_eq_degen_on_word c φ lg (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev SumIdx (M : FiniteLengthSystem.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def degenerateSumLength (d : FiniteLengthSystem.Degen M N) (q : SumIdx M) : ℝ := FiniteLengthSystem.lg (colSum q.2.2.1 fun i => d.gr Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → FiniteLengthSystem.{0} K} {Ω : FiniteLengthSystem.{0} K} (U : UP 𝒰 N' Ω)
theorem UP.cls_colSum (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => colSum t fun k => A k i) = colSum t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.cls_map (0 : Matrix κ κ K) ⊥
    simp only [PP.Sub.map_zero_matrix] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => PP.Sub.col (fun l => t l k) (A k i))
    (U.cls κ) (U.cls_sup κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.cls_map _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem exists_ultra_degen (O : Obj K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → Obj K G)
    (d : ∀ i, EDegen O.a (O' i).a) : ∃ (Ω : Obj K G) (D : EDegen O.a Ω.a),
      (∀ x x', (∀ i, Fil.Opp ((d i).fil x) ((d i).fil x')) → Fil.Opp (D.fil x) (D.fil x')) ∧
      ∀ q, Tendsto (fun i => degenerateSumLength (d i).toDegen q) 𝒰 (𝓝 (degenerateSumLength D.toDegen q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_UP 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.exists_act one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, gr, fil⟩ := U.exists_degen one Set.univ univ_mem fun i _ => (d i).toDegen
  have gr' : ∀ κ [Fintype κ] S, D.gr κ S = U.cls κ fun i => (d i).gr κ S := fun κ _ S => gr κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.mass one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' opp => ?_, fun q => ?_⟩
  · rw [gr', gr']
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).equi g κ S⟩)
  · obtain ⟨tx, ex⟩ := fil x (fun i => (d i).fil x) fun _ _ => rfl
    obtain ⟨tx', ex'⟩ := fil x' (fun i => (d i).fil x') fun _ _ => rfl
    have zero := U.lim_smul one 0 tx
    simp only [HCone.zero_smul] at zero
    change D.fil x ⊞₂ D.fil x' = 0
    rw [ex, ex', ← U.lim_box one tx tx', ← zero]
    exact congrArg _ (funext opp)
  · have e : degenerateSumLength D q = ulim 𝒰 fun i => degenerateSumLength (d i).toDegen q := by
      simp only [degenerateSumLength, gr']
      rw [← U.cls_colSum, U.length_cls]
    rw [e]
    refine tendsto_ultralimit_of_bounded 𝒰 (C := FiniteLengthSystem.lg (colSum q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ degenerateSumLength (d i).toDegen q from ENNReal.toReal_nonneg)]
    exact length_colSum_degeneration_le _ _ _

theorem exists_lower_degen (O : Obj K G) {I : Type} [Nonempty I] (O' : I → Obj K G) (d : ∀ i, EDegen O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => degenerateSumLength (d i).toDegen) : ∃ (Ω : Obj K G) (D : EDegen O.a Ω.a),
      (∀ x x', (∀ i, Fil.Opp ((d i).fil x) ((d i).fil x')) → Fil.Opp (D.fil x) (D.fil x')) ∧
      ∀ i, degenerateSumLength D.toDegen ≤ degenerateSumLength (d i).toDegen := by
  let _ : Preorder I := .lift fun i => degenerateSumLength (d i).toDegen
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, opp, lim⟩ := exists_ultra_degen O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, opp, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem exists_minimal {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem exists_min_degen (O : Obj K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, Fil.Opp (x j) (x' j)) :
    ∃ (O₁ : Obj K G) (d : EDegen O.a O₁.a), (∀ j, Fil.Opp (d.fil (x j)) (d.fil (x' j))) ∧
      ∀ (O₂ : Obj K G) (c : EDegen O₁.a O₂.a), (∀ j, Fil.Opp (c.fil (d.fil (x j))) (c.fil (d.fil (x' j)))) →
        degenerateSumLength (d.trans c).toDegen = degenerateSumLength d.toDegen := by
  let s : Set (SumIdx O.M → ℝ) := {r | ∃ (O₁ : Obj K G) (d : EDegen O.a O₁.a),
    (∀ j, Fil.Opp (d.fil (x j)) (d.fil (x' j))) ∧ degenerateSumLength d.toDegen = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, opp, le⟩ := exists_lower_degen O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => opp _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := exists_minimal s ⟨_, O, (EquivariantHom.refl O.a).degen, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : degenerateSumLength (d.trans c).toDegen ≤ degenerateSumLength d.toDegen := fun q => length_colSum_degeneration_le c.toDegen _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end AbcFoundations.JetTheory
