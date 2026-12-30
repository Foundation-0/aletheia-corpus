module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationAction
import AbcConjecture.Foundations.HadamardValuedLattices.Subsystems.WordLengths

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R]
def WordClosure (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, PP.Word 𝒰 ι B ∧ ValLat.d1 A B < ε}
theorem isDefinableSystem_generated (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : IsPositivePrimitiveSystem R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.WordClosure 𝒰 ι} :=
  (opClosed_cl (PP.opClosed_word 𝒰)).isPositivePrimitiveSystem_class
def wordLimitSystem (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : PP.{u} R :=
  PP.of M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.WordClosure 𝒰 ι}) (isDefinableSystem_generated M 𝒰)
theorem isPreLen_gen (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    IsPreLen (wordLimitSystem M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  isPreLen_sys (opClosed_cl (PP.opClosed_word 𝒰))
theorem isFLen_gen (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : IsFLen
    (PreLen.of (wordLimitSystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (isPreLen_gen M 𝒰)) :=
  isFLen_sys (opClosed_cl (PP.opClosed_word 𝒰)) fun _ _ => (ValLat.cl_cl _).le
def gen (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : FiniteLengthSystem.{u} R := FiniteLengthSystem.of
  (PreLen.of (wordLimitSystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (isPreLen_gen M 𝒰))
  (isFLen_gen M 𝒰)
def genIncl (M : FiniteLengthSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toPP.Hom M.toPP where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl
section Gen
variable {M : FiniteLengthSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem keepsLg_genIncl : PreservesLength (M.genIncl 𝒰) := fun _ _ _ => rfl
theorem mem_cl_of_word {A : M.Sub ι} (h : PP.Word 𝒰 ι A) : A ∈ M.WordClosure 𝒰 ι := ValLat.subset_cl _ h
theorem range_genIncl : Set.range ((M.genIncl 𝒰).app ι) = M.WordClosure 𝒰 ι :=
  (opClosed_cl (PP.opClosed_word 𝒰)).range_incl
private theorem gens_lift : ∀ U ∈ 𝒰, ∃ V ∈ (M.genIncl 𝒰).app Unit ⁻¹' 𝒰, (M.genIncl 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := range_genIncl.ge (mem_cl_of_word (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem cl_gen_preimage : (M.gen 𝒰).WordClosure ((M.genIncl 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := range_genIncl.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.genIncl 𝒰).exists_word gens_lift hB
    exact ⟨B', hB', by rwa [keepsLg_genIncl.d1] at d⟩
theorem WordClosure.closed : ValLat.cl (M.WordClosure 𝒰 ι) ⊆ M.WordClosure 𝒰 ι := (ValLat.cl_cl _).le
theorem WordClosure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.WordClosure 𝒱 Unit) : M.WordClosure 𝒰 ι ⊆ M.WordClosure 𝒱 ι := fun _ hA =>
  WordClosure.closed fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (opClosed_cl (PP.opClosed_word 𝒱)).word_mem h hB, d⟩
theorem WordClosure.app {N : FiniteLengthSystem.{u} R} {φ : M.toPP.Hom N.toPP} (hφ : PreservesLength φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.WordClosure 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.WordClosure 𝒰 ι) : φ.app ι A ∈ N.WordClosure 𝒱 ι :=
  WordClosure.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.word (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.d1 A B).trans_lt d⟩
theorem WordClosure.eq_on {N : FiniteLengthSystem.{u} R} {φ ψ : M.toPP.Hom N.toPP} (hφ : PreservesLength φ) (hψ : PreservesLength ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.WordClosure 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine ValLat.eq_of_d1 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ValLat.d1_nonneg ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have tri := ValLat.d1_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.d1, φ.eq_on_word h hB, hψ.d1, ValLat.d1_comm B] at tri
  linarith
theorem range_mapFiltration_genIncl :
    Set.range (mapFiltration₂ (M.genIncl 𝒰) (keepsLg_genIncl Unit)) = {y | ∀ a, y.step a ∈ M.WordClosure 𝒰 Unit} := by
  rw [← range_genIncl]
  exact Fil.range_mapVal _ (keepsLg_genIncl Unit) (M.genIncl 𝒰).app_top (M.genIncl 𝒰).app_inf
theorem Act.exists_gen {G : Type} [Group G] (a : Act G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.WordClosure 𝒰 Unit) :
    ∃ b : Act G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.genIncl 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.genIncl 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toPP.Hom (M.gen 𝒰).toPP := fun g =>
    (opClosed_cl (PP.opClosed_word 𝒰)).lift ((a.hom g).comp (M.genIncl 𝒰)) fun _ _ A =>
      WordClosure.app (a.keepsLg g) (h g) (range_genIncl.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.genIncl 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.genIncl 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => keepsLg_genIncl.injective ?_, fun g g' ι _ A => keepsLg_genIncl.injective ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← keepsLg_genIncl, hb, a.lg, keepsLg_genIncl]
end Gen
theorem exists_hom {T : Type} (M N : FiniteLengthSystem.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.WordClosure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      lg (M := M) (⨆ i, PP.Sub.col (fun k => t k i) (U (a i))) =
      lg (M := N) (⨆ i, PP.Sub.col (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toPP.Hom N.toPP, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), lg (M := N) (φ.app ι A) = lg A :=
  exists_hom_of_cl hU hV h hgen
theorem hom_ext_of_gen {M N : FiniteLengthSystem.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.WordClosure 𝒰 ι = Set.univ)
    {φ ψ : M.toPP.Hom N.toPP} (hφ : PreservesLength φ) (hψ : PreservesLength ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := PP.Hom.ext fun ι _ _ => WordClosure.eq_on hφ hψ h (by rw [hgen]; trivial)
theorem exists_act {T G : Type} [Group G] [MulAction G T] (M : FiniteLengthSystem.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.WordClosure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      lg (M := M) (⨆ i, PP.Sub.col (fun k => t k i) ((a i).elim ⊤ U)) =
      lg (M := M) (⨆ i, PP.Sub.col (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : Act G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.WordClosure (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (WordClosure.mono (Set.range_subset_iff.2 fun j =>
      mem_cl_of_word (.gen ⟨some j, rfl⟩))))
  choose φ hφ keeps using fun g : G => exists_hom M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = PP.Hom.id _ := hom_ext_of_gen hgen (keeps 1) (PreservesLength.id M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, PP.Hom.id_app])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    hom_ext_of_gen hgen (keeps _) (PreservesLength.comp (keeps g') (keeps g))
      (Set.forall_mem_range.2 fun j => by rw [PP.Hom.comp_app, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, PP.Hom.id_app], fun _ _ _ _ _ => by rw [mul, PP.Hom.comp_app]⟩, keeps⟩, app⟩
end FiniteLengthSystem

end AbcFoundations
