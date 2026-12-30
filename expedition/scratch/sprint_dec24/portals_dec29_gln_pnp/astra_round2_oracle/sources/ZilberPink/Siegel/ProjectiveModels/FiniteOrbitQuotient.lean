import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def IsAction (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def FiniteOrbits (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, Closed X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed X 𝓕 (a γ '' W)

private lemma act_mem (h : IsAction a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma act_inv_act (h : IsAction a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma image_subset_of_subset (h : IsAction a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact act_mem h hγ (hW hτ)

private lemma inv_image_image (h : IsAction a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => act_inv_act h hγ (hW hτ)

private lemma image_inv_image (h : IsAction a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := inv_image_image h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma subset_sat (h : IsAction a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ sat a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma sat_mono {W W' : Set A} (hW : W ⊆ W') : sat a Γ W ⊆ sat a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma sat_subset (h : IsAction a Γ X) {W : Set A} (hW : W ⊆ X) : sat a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact act_mem h hγ (hW hτ)

private lemma sat_sat (h : IsAction a Γ X) {W : Set A} (hW : W ⊆ X) :
    sat a Γ (sat a Γ W) = sat a Γ W := by
  refine subset_antisymm ?_ (subset_sat h (sat_subset h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma sat_image (h : IsAction a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    sat a Γ (a γ '' W) = sat a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (act_mem h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, act_inv_act h hγ (hW hτ)]

private lemma sat_eq_sUnion (W : Set A) : sat a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma sat_union (Y Z : Set A) : sat a Γ (Y ∪ Z) = sat a Γ Y ∪ sat a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma sat_empty : sat a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma closed_subset {W : Set A} (hW : Closed X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma subset_of_subset_sUnion (hempty : Closed X 𝓕 ∅)
    (hunion : ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → Closed X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : Subvariety X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (hcl : ∀ Y ∈ 𝒞, Closed X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, Closed X 𝓕 Y) → Closed X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H hcl).2 hsub
  clear hcl hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro hcl
    obtain ⟨h1, h2⟩ := ih fun Z hZ => hcl Z (mem_insert_of_mem _ hZ)
    have hY := hcl Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, hZ, hWZ⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ hZ, hWZ⟩

private lemma chains_mono {W W' : Set A} (hW : W ⊆ W') : chains X 𝓕 W ⊆ chains X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma mem_chains_of_le {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ chains X 𝓕 W) :
    m ∈ chains X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma subvariety_image (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : Subvariety X 𝓕 W) : Subvariety X 𝓕 (a γ '' W) := by
  have hWX := closed_subset hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY hZ hsub => ?_⟩
  have hWYZ : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := act_inv_act h hγ (hWX hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z hZ).2 _ hγ') hWYZ with hWY | hWZ
  · exact Or.inl ((image_mono hWY).trans (image_inv_image h hγ (closed_subset hY)).subset)
  · exact Or.inr ((image_mono hWZ).trans (image_inv_image h hγ (closed_subset hZ)).subset)

private lemma chains_image_subset (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : chains X 𝓕 (a γ '' W) ⊆ chains X 𝓕 W := by
  rintro n ⟨c, hc, hcW⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hcX : ∀ i, c i ⊆ X := fun i => (hcW i).2.trans (image_subset_of_subset h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨subvariety_image h hfin hγ' (hcW i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (image_inv_image h hγ (hcX i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := image_inv_image h hγ (hcX j)
  · exact (image_mono (hcW i).2).trans (inv_image_image h hγ hW).subset

private lemma closed_sat (n1 : N1) (hno : Noeth X 𝓕) (hfin : FiniteOrbits a Γ X 𝓕) {W : Set A}
    (hW : Closed X 𝓕 W) : Closed X 𝓕 (sat a Γ W) := by
  rw [sat_eq_sUnion]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma exists_subset_image (n1 : N1) (hno : Noeth X 𝓕) (hfin : FiniteOrbits a Γ X 𝓕)
    {Z W : Set A} (hZ : Subvariety X 𝓕 Z) (hW : Closed X 𝓕 W) (hZW : Z ⊆ sat a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have hcl : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, Closed X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 hcl).2 Z hZ (by rwa [← sat_eq_sUnion])
  exact ⟨γ, hγ, hY⟩

private lemma chains_sat (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X)
    (hfin : FiniteOrbits a Γ X 𝓕) {Z : Set A} (hZ : Subvariety X 𝓕 Z) :
    chains X 𝓕 (sat a Γ Z) = chains X 𝓕 Z := by
  refine Subset.antisymm ?_ (chains_mono (subset_sat h (closed_subset hZ.1)))
  rintro n ⟨c, hc, hcZ⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    exists_subset_image n1 hno hfin (hcZ (Fin.last n)).1 hZ.1 (hcZ (Fin.last n)).2
  exact chains_image_subset h hfin hγ (closed_subset hZ.1)
    ⟨c, hc, fun i => ⟨(hcZ i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma sat_ssubset (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X)
    (hfin : FiniteOrbits a Γ X 𝓕) {Y Z : Set A} (hY : Subvariety X 𝓕 Y) (hZ : Subvariety X 𝓕 Z)
    (hYZ : Y ⊂ Z) : sat a Γ Y ⊂ sat a Γ Z := by
  refine lt_of_le_of_ne (sat_mono hYZ.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z hZ hYZ
  have hc : chains X 𝓕 Y = chains X 𝓕 Z := by
    rw [← chains_sat n1 hno h hfin hY, ← chains_sat n1 hno h hfin hZ, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma subvariety_sat (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W)
    (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {W : Set A}
    (hW : Subvariety X 𝓕 W) :
    Subvariety X 𝓕' (sat a Γ W) := by
  have hWX := closed_subset hW.1
  refine ⟨(hcl' _).2 ⟨closed_sat n1 hno hfin hW.1, sat_sat h hWX⟩,
    hW.2.1.mono (subset_sat h hWX), ?_⟩
  intro Y Z hY hZ hsub
  rw [hcl'] at hY hZ
  rcases hW.2.2 Y Z hY.1 hZ.1 ((subset_sat h hWX).trans hsub) with hWY | hWZ
  · left
    rw [← hY.2]
    exact sat_mono hWY
  · right
    rw [← hZ.2]
    exact sat_mono hWZ

private lemma exists_sat_eq (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W)
    (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {W' : Set A}
    (hW' : Subvariety X 𝓕' W') :
    ∃ Y, Subvariety X 𝓕 Y ∧ sat a Γ Y = W' := by
  obtain ⟨hcl, hst⟩ := (hcl' W').1 hW'.1
  have hempty' : Closed X 𝓕' ∅ := (hcl' ∅).2 ⟨hno.empty, sat_empty⟩
  have hunion' : ∀ Y Z, Closed X 𝓕' Y → Closed X 𝓕' Z → Closed X 𝓕' (Y ∪ Z) := fun Y Z hY hZ => by
    rw [hcl'] at hY hZ ⊢
    exact ⟨hno.union _ _ hY.1 hZ.1, by rw [sat_union, hY.2, hZ.2]⟩
  obtain ⟨hfinc, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' hcl
  set comps := {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W') Y}
  have hprop : ∀ Y ∈ comps, Subvariety X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (sat a Γ '' comps) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, hxY⟩ := hx
    exact ⟨sat a Γ Y, mem_image_of_mem _ hY, subset_sat h (closed_subset (hprop Y hY).1.1) hxY⟩
  have hcls : ∀ Y' ∈ sat a Γ '' comps, Closed X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (hcl' _).2 ⟨closed_sat n1 hno hfin (hprop Y hY).1.1,
      sat_sat h (closed_subset (hprop Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, hW'Y⟩ :=
    subset_of_subset_sUnion hempty' hunion' hW' (hfinc.image _) hcls hsub
  refine ⟨Y, (hprop Y hY).1, Subset.antisymm ?_ hW'Y⟩
  calc sat a Γ Y ⊆ sat a Γ W' := sat_mono (hprop Y hY).2
    _ = W' := hst

private lemma exists_sat_eq_of_subset (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W)
    (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {W' V : Set A}
    (hW' : Subvariety X 𝓕' W') (hV : Closed X 𝓕 V)
    (hsub : W' ⊆ sat a Γ V) : ∃ W, Subvariety X 𝓕 W ∧ W ⊆ V ∧ sat a Γ W = W' := by
  obtain ⟨Z, hZ, rfl⟩ := exists_sat_eq hcl' n1 hno h hfin hW'
  have hZX := closed_subset hZ.1
  obtain ⟨γ, hγ, hZV⟩ := exists_subset_image n1 hno hfin hZ hV ((subset_sat h hZX).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, subvariety_image h hfin hγ' hZ, ?_, sat_image h hγ' hZX⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono hZV
    _ = V := inv_image_image h hγ (closed_subset hV)

private lemma dim_lt (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W)
    (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {W' V' : Set A}
    (hW' : Subvariety X 𝓕' W')
    (hV' : Subvariety X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := exists_sat_eq hcl' n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := exists_sat_eq_of_subset hcl' n1 hno h hfin hW' hY.1 hWV.subset
  have hne : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, hne⟩)
  unfold dim at hlt ⊢
  rwa [chains_sat n1 hno h hfin hW, chains_sat n1 hno h hfin hY]

private lemma chains_stable_eq (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W)
    (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {W : Set A}
    (hW : sat a Γ W ⊆ W) :
    chains X 𝓕' W = chains X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, hcW⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      dim_lt hcl' n1 hno h hfin (hcW i).1 (hcW j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, hYc⟩ := exists_sat_eq hcl' n1 hno h hfin (hcW (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← hYc, chains_sat n1 hno h hfin hY]
    have hYW : Y ⊆ W := (subset_sat h (closed_subset hY.1)).trans (hYc ▸ (hcW _).2)
    refine mem_chains_of_le (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact chains_mono hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, hcW⟩
    exact ⟨fun i => sat a Γ (c i),
      fun i j hij => sat_ssubset n1 hno h hfin (hcW i).1 (hcW j).1 (hc hij),
      fun i => ⟨subvariety_sat hcl' n1 hno h hfin (hcW i).1, (sat_mono (hcW i).2).trans hW⟩⟩

private lemma dim_sat (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W)
    (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {W : Set A}
    (hW : Subvariety X 𝓕 W) : dim X 𝓕' (sat a Γ W) = dim X 𝓕 W := by
  have hWX := closed_subset hW.1
  unfold dim
  rw [chains_stable_eq hcl' n1 hno h hfin (sat_sat h hWX).subset,
    chains_sat n1 hno h hfin hW]

private lemma dim_image (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (chains_image_subset h hfin hγ hW) ?_
  have := chains_image_subset (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (image_subset_of_subset h hγ hW)
  rwa [inv_image_image h hγ hW] at this

private lemma defect_sat (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W)
    (n1 : N1) (hno : Noeth X 𝓕) (h : IsAction a Γ X) (hfin : FiniteOrbits a Γ X 𝓕)
    {Spc Spc' : Set A → Prop}
    (hspc : ∀ S, Spc S → ∀ γ ∈ Γ, Spc (a γ '' S))
    (hspc' : ∀ S', Spc' S' ↔ ∃ S, Spc S ∧ S' = sat a Γ S) (hs : Sound0 X 𝓕 Spc) {W : Set A}
    (hW : Subvariety X 𝓕 W) : defect X 𝓕' Spc' (sat a Γ W) = defect X 𝓕 Spc W := by
  have hWX := closed_subset hW.1
  have hset : {n | ∃ S', Spc' S' ∧ sat a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, Spc S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', hWS', rfl⟩
      obtain ⟨S, hS, rfl⟩ := (hspc' S').1 hS'
      have hSv := hs.1 S hS
      obtain ⟨γ, hγ, hWS⟩ :=
        exists_subset_image n1 hno hfin hW hSv.1 ((subset_sat h hWX).trans hWS')
      exact ⟨a γ '' S, hspc S hS γ hγ, hWS, by
        rw [dim_image h hfin hγ (closed_subset hSv.1), dim_sat hcl' n1 hno h hfin hSv]⟩
    · rintro ⟨S, hS, hWS, rfl⟩
      exact ⟨sat a Γ S, (hspc' _).2 ⟨S, hS, rfl⟩, sat_mono hWS,
        dim_sat hcl' n1 hno h hfin (hs.1 S hS)⟩
  unfold defect
  rw [hset, dim_sat hcl' n1 hno h hfin hW]

end SiegelZilberPink.F

theorem SiegelZilberPink.F.finiteOrbitQuotient_of : SiegelZilberPink.F.N1 → SiegelZilberPink.F.FiniteOrbitQuotient := by
  intro n1 A G _ a Γ X 𝓕 𝓕' Spc Spc' hno h hfin hcl' hspc hspc' hs
  have hempty' : Closed X 𝓕' ∅ := (hcl' ∅).2 ⟨hno.empty, sat_empty⟩
  have hunion' : ∀ Y Z, Closed X 𝓕' Y → Closed X 𝓕' Z → Closed X 𝓕' (Y ∪ Z) := fun Y Z hY hZ => by
    rw [hcl'] at hY hZ ⊢
    exact ⟨hno.union _ _ hY.1 hZ.1, by rw [sat_union, hY.2, hZ.2]⟩
  have hX : chains X 𝓕' X = chains X 𝓕 X :=
    chains_stable_eq hcl' n1 hno h hfin (sat_subset h subset_rfl)
  refine ⟨⟨hempty', hunion', fun 𝒞 hne h𝒞 => hno.wf 𝒞 hne fun Y hY => ((hcl' Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => subvariety_sat hcl' n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (hspc' S').1 hS'
      exact subvariety_sat hcl' n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := exists_sat_eq hcl' n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, hYS⟩, hleast⟩ := hs.2 Y hY
      refine ⟨sat a Γ S, ⟨(hspc' _).2 ⟨S, hS, rfl⟩, sat_mono hYS⟩, ?_⟩
      rintro S' ⟨hS', hYS'⟩
      obtain ⟨T, hT, rfl⟩ := (hspc' S').1 hS'
      have hTX : T ⊆ X := closed_subset (hs.1 T hT).1
      obtain ⟨γ, hγ, hYT⟩ := exists_subset_image n1 hno hfin hY (hs.1 T hT).1
        ((subset_sat h (closed_subset hY.1)).trans hYS')
      calc sat a Γ S ⊆ sat a Γ (a γ '' T) := sat_mono (hleast ⟨hspc T hT γ hγ, hYT⟩)
        _ = sat a Γ T := sat_image h hγ hTX
  · intro hopt V' hV'
    obtain ⟨V, hV, rfl⟩ := exists_sat_eq hcl' n1 hno h hfin hV'
    refine ((hopt V hV).image (sat a Γ)).subset ?_
    rintro W' ⟨hW', hW'V, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := exists_sat_eq_of_subset hcl' n1 hno h hfin hW' hV.1 hW'V
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (sat a Γ U) (subvariety_sat hcl' n1 hno h hfin hU)
      (sat_ssubset n1 hno h hfin hW hU hWU) (sat_mono hUV)
    rwa [defect_sat hcl' n1 hno h hfin hspc hspc' hs hW,
      defect_sat hcl' n1 hno h hfin hspc hspc' hs hU] at this
