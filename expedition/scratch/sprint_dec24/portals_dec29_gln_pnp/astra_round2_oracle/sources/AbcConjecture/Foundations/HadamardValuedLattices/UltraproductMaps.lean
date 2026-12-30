module

public import AbcConjecture.Foundations.HadamardValuedLattices.Ultraproduct
public import AbcConjecture.Foundations.HadamardValuedLattices.SubquotientLemmas
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit
import AbcConjecture.Foundations.HadamardValuedLattices.LengthUltraproduct.Subquotients

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem.IsUltra
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteLengthSystem.{u} R} {N N' : FiniteLengthSystem.{u} R}
  (U : IsUltra 𝒰 M N)
open HCone
abbrev lim (x : ∀ i, (M i).F) : N.F := (U.toRkLat Unit).lim x
theorem exists_hom (U' : IsUltra 𝒰 M' N') (φ : ∀ i, (M i).toPP.Hom (M' i).toPP)
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesLength (φ i)) : ∃ Φ : N.toPP.Hom N'.toPP, PreservesLength Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.cls S) = U'.cls fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := PP.Hom.exists_piMap φ
  have on_fam : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (PP.piSub S) = U'.cls fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.descend (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := PP.piSub_bijective.2 A
    obtain ⟨T, rfl⟩ := PP.piSub_bijective.2 B
    rw [on_fam, on_fam, LengthUltraproduct.cls_eq_of_keepsLg U U' h e]
  have on_cls : ∀ ι [Fintype ι] S, Φ.app ι (U.cls S) = U'.cls fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (on_fam ι S)
  refine ⟨Φ, fun ι _ A => ?_, on_cls⟩
  obtain ⟨S, rfl⟩ := U.cls_surjective A
  rw [on_cls, U'.length_cls, U.length_cls]
  exact ultralimit_congr (h.mono fun i hi => hi ι (S i))
theorem exists_act {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, Act (G i) (M i)) : ∃ b : Act (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.cls S) = U.cls fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ keeps hΦ using fun g : ∀ i, G i =>
    U.exists_hom U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).keepsLg (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, keeps⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.cls_surjective A
  · simp only [hΦ, Pi.one_apply, PP.Act.one]
  · simp only [hΦ, Pi.mul_apply, PP.Act.mul]
theorem exists_act_diag {G : Type} [Group G] (a : ∀ i, Act G (M i)) : ∃ b : Act G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.cls S) = U.cls fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.exists_act a
  ⟨b.comap (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem exists_degen (U' : IsUltra 𝒰 M' N') (d : ∀ i, Degen (M i) (M' i)) : ∃ D : Degen N N',
    ∀ ι [Fintype ι] S, D.gr ι (U.cls S) = U'.cls fun i => (d i).gr ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.cls S) = U'.cls fun i => (d i).gr ι (S i) :=
    fun ι _ => ((U.toRkLat ι).exists_map (U'.toRkLat ι) (fun i => (d i).gr ι) 1 (.of_forall fun i =>
      ⟨((d i).gr ι).mono, fun a b _ => by simp only [val_eq_length, Degen.lengthGr, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.cls_surjective A
    simp only [hF, length_cls, Degen.lengthGr]
  · rw [← U.cls_top, hF, ← U'.cls_top]
    exact congrArg _ (funext fun i => (d i).gr_top ι)
  · obtain ⟨S, rfl⟩ := U.cls_surjective A
    rw [← cls_map, hF, hF, ← cls_map]
    exact U'.cls_mono fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.cls_surjective A
    rw [← cls_comap, hF, hF, ← cls_comap]
    exact U'.cls_mono fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.cls_surjective A
    obtain ⟨T, rfl⟩ := U.cls_surjective B
    simp only [← cls_oplus, hF, Degen.gr_oplus]
theorem length_class_gr_degeneration {M₀ : FiniteLengthSystem.{u} R} (d : ∀ i, Degen M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    lg (U.cls fun i => (d i).gr ι A) = lg A := by simp only [U.length_cls, Degen.lengthGr, ultralimit_const]
def degen {M₀ : FiniteLengthSystem.{u} R} (d : ∀ i, Degen M₀ (M i)) : Degen M₀ N where
  gr ι _ := ⟨fun A => U.cls fun i => (d i).gr ι A, fun _ _ h => U.cls_mono fun i => ((d i).gr ι).mono h⟩
  lengthGr := U.length_class_gr_degeneration d
  gr_top ι _ := (congrArg U.cls (funext fun i => (d i).gr_top ι)).trans U.cls_top
  map_le t A := (U.cls_map t _).ge.trans (U.cls_mono fun i => (d i).map_le t A)
  le_comap t B := (U.cls_mono fun i => (d i).le_comap t B).trans (U.cls_comap t _).le
  gr_oplus A B := (congrArg U.cls (funext fun i => (d i).gr_oplus A B)).trans (U.cls_oplus _ _)
theorem degen_gr {M₀ : FiniteLengthSystem.{u} R} (d : ∀ i, Degen M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.degen d).gr ι A = U.cls fun i => (d i).gr ι A := rfl
theorem uniformIntegrable_degeneration_fil {M₀ : FiniteLengthSystem.{u} R} (d : ∀ i, Degen M₀ (M i)) (x : M₀.F) : Fil.UniformlySquareIntegrable 𝒰 fun i => (d i).fil x :=
  .of_const_law (.of_forall fun i => (d i).law_fil x)
theorem degen_fil {M₀ : FiniteLengthSystem.{u} R} (d : ∀ i, Degen M₀ (M i)) (x : M₀.F) :
    (U.degen d).fil x = U.lim fun i => (d i).fil x :=
  (U.toRkLat Unit).lim_of_map (fun i => (d i).gr Unit) _ _ _ _ _ (fun _ => rfl) x
theorem degeneration_equivariant {M₀ : FiniteLengthSystem.{u} R} (d : ∀ i, Degen M₀ (M i)) {G : Type} [Group G] {a₀ : Act G M₀}
    {a : ∀ i, Act G (M i)} (h : ∀ i, (d i).DegenerationEquivariant a₀ (a i)) {b : Act G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.cls S) = U.cls fun i => ((a i).hom g).app ι (S i)) :
    (U.degen d).DegenerationEquivariant a₀ b := fun g ι _ A => by
  rw [degen_gr, degen_gr, hb]; exact congrArg U.cls (funext fun i => h i g ι A)
def homOf {M₀ : FiniteLengthSystem.{u} R} (φ : ∀ i, M₀.toPP.Hom (M i).toPP) : M₀.toPP.Hom N.toPP := U.hom.comp (PP.Hom.toPi φ)
theorem homOf_app {M₀ : FiniteLengthSystem.{u} R} (φ : ∀ i, M₀.toPP.Hom (M i).toPP) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.homOf φ).app ι A = U.cls fun i => (φ i).app ι A := rfl
theorem keepsLg_homOf {M₀ : FiniteLengthSystem.{u} R} {φ : ∀ i, M₀.toPP.Hom (M i).toPP}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesLength (φ i)) : PreservesLength (U.homOf φ) := fun ι _ A => by
  rw [homOf_app, length_cls, ultralimit_congr (g := fun _ => lg A) (h.mono fun _ e => e ι A), ultralimit_const]
theorem fil_lim (U' : IsUltra 𝒰 M' N') (d : ∀ i, Degen (M i) (M' i)) {D : Degen N N'}
    (hD : ∀ ι [Fintype ι] S, D.gr ι (U.cls S) = U'.cls fun i => (d i).gr ι (S i)) {x : ∀ i, (M i).F}
    (hx : Fil.UniformlySquareIntegrable 𝒰 x) : D.fil (U.lim x) = U'.lim fun i => (d i).fil (x i) :=
  (U.toRkLat Unit).lim_mapVal (U'.toRkLat Unit) (fun i => (d i).gr Unit) _ _ _ _ _ (hD Unit) hx
theorem act_lim {G : Type} [Group G] {b : Act G N} {g : G} {φ : ∀ i, (M i).toPP.Hom (M i).toPP}
    (h : ∀ i, PreservesLength (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.cls S) = U.cls fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : Fil.UniformlySquareIntegrable 𝒰 x) : b.fil g (U.lim x) = U.lim fun i => mapFiltration₂ (φ i) (h i Unit) (x i) :=
  (U.toRkLat Unit).lim_mapVal (U.toRkLat Unit) _ (fun i => h i Unit) (fun i => (φ i).app_top) _ (b.lg g Unit)
    (b.hom g).app_top hb hx
end FiniteLengthSystem.IsUltra

end AbcFoundations
