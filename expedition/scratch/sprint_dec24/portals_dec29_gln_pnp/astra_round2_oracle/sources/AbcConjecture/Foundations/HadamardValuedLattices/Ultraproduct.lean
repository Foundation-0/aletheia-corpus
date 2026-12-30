module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthLattices
public import AbcConjecture.Foundations.HadamardValuedLattices.LatticeUltraproduct
import AbcConjecture.Foundations.HadamardValuedLattices.LengthUltraproduct.LimitLength
import AbcConjecture.Foundations.HadamardValuedLattices.LengthUltraproduct.ProductEndomorphisms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R]
structure IsUltra {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteLengthSystem.{u} R) (N : FiniteLengthSystem.{u} R) where
  hom : (PP.pi fun i => (M i).toPP).Hom N.toPP
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  length_app : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (PP.pi fun i => (M i).toPP).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → lg (M := N) (hom.app ι A) = ulim 𝒰 fun i => lg (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C
theorem exists_ultra' {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteLengthSystem.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C) : ∃ N, Nonempty (IsUltra 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := LengthUltraproduct.exists_len 𝒰 (fun i => (M i).toPreLen)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have to_bot : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (PP.piSub S)) ⊥)) := fun ι _ S => by
    simpa only [PP.piSub_bot, φ.app_bot, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toPP.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.app_top, ← PP.piSub_top]
    exact le_of_tendsto (to_bot Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = PP.piSub S := PP.Sub.ext fun x => (hA x).trans PP.mem_piSub.symm
  exact (ultralimit_eq_of_tendsto₂ ((ENNReal.tendsto_toReal (rel_ne_top (M := ⟨N, fin⟩) _ _)).comp (to_bot ι S))).symm
theorem exists_ultra {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteLengthSystem.{u} R) (C : ℝ) (h : ∀ i, (M i).mass ≤ C) :
    ∃ N, Nonempty (IsUltra 𝒰 M N) := exists_ultra' 𝒰 M C (.of_forall h)
theorem exists_ultra_pre' {I : Type} (𝒰 : Ultrafilter I) (M : I → PreLen.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : Len.{u} R) (φ : (PP.pi fun i => (M i).toPP).Hom N.toPP), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toPP.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (PP.piSub S)) (φ.app ι (PP.piSub T)))) :=
  let ⟨s, hs, empty⟩ := hc
  LengthUltraproduct.exists_len 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem exists_ultra_pre {I : Type} (𝒰 : Ultrafilter I) (M : I → PreLen.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : Len.{u} R) (φ : (PP.pi fun i => (M i).toPP).Hom N.toPP), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toPP.Sub ι) (A B : (PP.pi fun i => (M i).toPP).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := exists_ultra_pre' 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = PP.piSub S from PP.Sub.ext fun x => (hA x).trans PP.mem_piSub.symm,
    show B = PP.piSub T from PP.Sub.ext fun x => (hB x).trans PP.mem_piSub.symm]
  exact h ι S T

namespace IsUltra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteLengthSystem.{u} R} {N : FiniteLengthSystem.{u} R} (U : IsUltra 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def cls (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (PP.piSub S)
theorem length_cls (S : ∀ i, (M i).Sub ι) : lg (U.cls S) = ulim 𝒰 fun i => lg (S i) :=
  U.length_app ι S _ fun _ => PP.mem_piSub
theorem cls_surjective : Function.Surjective (U.cls : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp PP.piSub_bijective.2
theorem cls_inf (S T : ∀ i, (M i).Sub ι) : U.cls (S ⊓ T) = U.cls S ⊓ U.cls T :=
  (congrArg _ (PP.piSub_inf S T)).trans (U.hom.app_inf _ _)
theorem cls_sup (S T : ∀ i, (M i).Sub ι) : U.cls (S ⊔ T) = U.cls S ⊔ U.cls T :=
  (congrArg _ (PP.piSub_sup S T)).trans (U.hom.app_sup _ _)
theorem cls_top : U.cls (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ PP.piSub_top).trans U.hom.app_top
theorem cls_bot : U.cls (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ PP.piSub_bot).trans U.hom.app_bot
theorem cls_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.cls (fun i => (S i).map t) = (U.cls S).map t :=
  (congrArg _ (PP.piSub_map t S)).trans (U.hom.app_map _ _)
theorem cls_comap (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.cls (fun i => (S i).comap t) = (U.cls S).comap t :=
  (congrArg _ (PP.piSub_comap t S)).trans (U.hom.app_comap _ _)
theorem cls_oplus (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.cls (fun i => (S i).oplus (T i)) = (U.cls S).oplus (U.cls T) := by
  simp only [PP.Sub.oplus_eq, ← cls_comap, ← cls_inf]; rfl
theorem cls_pow (S : ∀ i, (M i).Sub Unit) : U.cls (fun i => (S i).pow ι) = (U.cls S).pow ι :=
  (congrArg _ (LengthUltraproduct.piSub_pow S)).trans (U.hom.app_pow _)
include U in
theorem bdd_sub (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), AbcFoundations.mass ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [mass_sub]; gcongr⟩
def toRkLat (ι : Type) [Fintype ι] : RkLat.IsUltra 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.cls, map_sup' := U.cls_sup, map_inf' := U.cls_inf }
  surj := U.cls_surjective
  val_cls := U.length_cls
  bdd := U.bdd_sub ι
@[simp] theorem toRkLat_cls (S : ∀ i, (M i).Sub ι) : (U.toRkLat ι).cls S = U.cls S := rfl
theorem cls_mono : Monotone (U.cls (ι := ι)) := OrderHomClass.mono (U.toRkLat ι).cls
theorem cls_congr {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls S = U.cls T :=
  (U.toRkLat ι).cls_congr h
include U in
theorem tendsto_mass : Tendsto (fun i => (M i).mass) 𝒰 (𝓝 N.mass) := (U.toRkLat Unit).tendsto_mass
end IsUltra
end FiniteLengthSystem

end AbcFoundations
