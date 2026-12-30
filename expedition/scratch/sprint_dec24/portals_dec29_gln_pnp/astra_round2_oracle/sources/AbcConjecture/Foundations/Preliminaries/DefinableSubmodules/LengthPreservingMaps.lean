module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeneratedSystems
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.FiniteLengthSystem
open HCone
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : FiniteLengthSystem.{u} R} (φ : M.toPP.Hom N.toPP) {ι : Type} [Fintype ι]

theorem hom_d1 (h : ∀ A : M.Sub ι, lg (M := N) (φ.app ι A) = lg A) (A B : M.Sub ι) :
    ValLat.d1 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValLat.d1 A B := by
  change lg (M := N) (φ.app ι A ⊔ φ.app ι B) - lg (M := N) (φ.app ι A ⊓ φ.app ι B) = lg (A ⊔ B) - lg (A ⊓ B)
  rw [← φ.app_sup, ← φ.app_inf, h, h]

theorem hom_injective (h : ∀ A : M.Sub ι, lg (M := N) (φ.app ι A) = lg A) : Function.Injective (φ.app ι) :=
  fun A B e => ValLat.eq_of_d1 (L := M.Sub ι) (by rw [← hom_d1 φ h, e, ValLat.d1_self])

theorem hom_iSup {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.app_finsetSup _ A

theorem hom_unique {ψ : M.toPP.Hom N.toPP} {𝒰 : Set (M.Sub Unit)} (hgen : M.WordClosure 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, lg (M := N) (φ.app ι A) = lg A) (hψ : ∀ A : M.Sub ι, lg (M := N) (ψ.app ι A) = lg A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine ValLat.eq_of_d1 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ValLat.d1_nonneg _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have tri := ValLat.d1_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hom_d1 φ hφ, φ.eq_on_word h hB, hom_d1 ψ hψ, ValLat.d1_comm B] at tri
  linarith

variable (h : ∀ A : M.Sub Unit, lg (M := N) (φ.app Unit A) = lg A)
theorem inner_mapFiltration₃ (x y : M.F) : ip (mapFiltration₂ φ h x) (mapFiltration₂ φ h y) = ip x y := map_coneInner (isometry_mapFiltration₂ φ h) (mapFiltration_zero₂ φ h) x y
theorem mean_mapFiltration₃ (x : M.F) : (mapFiltration₂ φ h x).mean = x.mean := Fil.mean_mapVal _ _ _ x
theorem mapFiltration_opp_iff {x y : M.F} : Fil.Opp (mapFiltration₂ φ h x) (mapFiltration₂ φ h y) ↔ Fil.Opp x y := by
  rw [Fil.Opp, Fil.Opp, ← mapFiltration_box, ← mapFiltration_zero₂ φ h, (isometry_mapFiltration₂ φ h).injective.eq_iff]
theorem mapFiltration_keeps {n n' x : M.F} (o : Fil.Opp n n') (k : Fil.Keeps n n' x) :
    Fil.Keeps (mapFiltration₂ φ h n) (mapFiltration₂ φ h n') (mapFiltration₂ φ h x) := by
  rw [((mapFiltration_opp_iff φ h).2 o).keeps_iff, inner_mapFiltration₃, inner_mapFiltration₃]
  exact (o.keeps_iff x).1 k

theorem exists_mapFiltration_eq {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, mapFiltration₂ φ h x = y := by
  choose s hs using hy
  have inj := hom_injective φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.app_inf, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have lip : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [val_eq_length, h, one_mul, le_refl]
  have val_s : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, val_eq_length, val_eq_length, h]
  have mass_eq : AbcFoundations.mass (M.Sub Unit) = AbcFoundations.mass (N.Sub Unit) := by
    rw [AbcFoundations.mass, AbcFoundations.mass, val_eq_length, val_eq_length, ← h, φ.app_top]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, Fil.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', RkLat.map_iInf_of_directed (L' := N.Sub Unit) mono lip dir]
    simp only [hs]
  · rw [RkLat.map_iSup_of_directed (L' := N.Sub Unit) mono lip anti.directed_le, φ.app_top]
    simp only [hs]
    exact y.top
  · rw [RkLat.map_iInf_of_directed (L' := N.Sub Unit) mono lip anti.directed_ge, φ.app_bot]
    simp only [hs]
    exact y.bot
  · simpa only [val_s] using y.sqPos
  · simpa only [val_s, mass_eq] using y.sqNeg
end Isometric

section Gen
variable (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem length_genIncl (A : (M.gen 𝒰).Sub ι) : lg (M := M) ((M.genIncl 𝒰).app ι A) = lg A := rfl
theorem mem_range_genIncl {A : M.Sub ι} : A ∈ Set.range ((M.genIncl 𝒰).app ι) ↔ A ∈ M.WordClosure 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem word_mem_Cl {A : M.Sub ι} (h : PP.Word 𝒰 ι A) : A ∈ M.WordClosure 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [ValLat.d1_self]⟩

variable {M 𝒰}
theorem word_lift {N : FiniteLengthSystem.{u} R} (φ : M.toPP.Hom N.toPP) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : PP.Word 𝒰 ι B) :
    ∃ A, PP.Word 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.app_bot⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.app_inf A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.app_sup A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.app_map t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.app_comap t A⟩

theorem cl_gen {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.genIncl 𝒰).app Unit V = U) :
    (M.gen 𝒰).WordClosure 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.mem_range_genIncl 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := word_lift (M.genIncl 𝒰) h hB
  exact ⟨B', hB', by rwa [hom_d1 _ (M.length_genIncl 𝒰)] at d⟩
end Gen

end AbcFoundations.FiniteLengthSystem
