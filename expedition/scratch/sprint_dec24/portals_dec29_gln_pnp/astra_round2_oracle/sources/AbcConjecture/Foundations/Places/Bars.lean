module

public import AbcConjecture.Foundations.Places.ClosedAction
public import AbcConjecture.Foundations.Places.JoinDegree
import AbcConjecture.Foundations.Places.Bars.Existence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
open PP.Sub Closed BarExtension
universe u

structure Bars (M : FiniteLengthSystem.{0} ℚ) (T : Closed) where
  bar : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.Pure (bar S) ∧ T.rk (bar S) = FiniteLengthSystem.lg S
  oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    bar (S.oplus S' : M.Sub (ι ⊕ κ)) = (bar S).oplus (bar S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    bar (S ⊓ S'.comap (intCastMatrix₂ ℚ t)) = bar S ⊓ (bar S').comap t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (bar S).map t ≤ bar (S.map (intCastMatrix₂ ℚ t))

theorem exists_bars (M : FiniteLengthSystem.{0} ℚ) (hm : M.mass = 1) (T : Closed) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.WordClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.Pure (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.rk (T.sat (PP.Sub.span v fun i => V (a i))) = FiniteLengthSystem.lg (colSpan v fun i => U (a i))) :
    ∃ b : Bars M T, ∀ a, b.bar (U a) = V a := by
  obtain ⟨f, atom, rk_f, inf_f, map_f⟩ := exists_bar gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (inf_f ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (intCastMatrix₂ ℚ t))).1 := fun t S => by
    rw [map_f]
    exact le_pureSaturation (T.map_mem'' t _ (f _ S).2.1) (map_le_o t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.comap (intCastMatrix₂ ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.comap t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.eq_of_le (hS.inf_comap t hB) (le_inf (mono ι inf_le_left)
      (map_le_iff.1 ((map_le t _).trans (mono κ (map_le_iff.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := rk_eq_map_add_ker (hS.inf_comap t hB) t
    have h₂ := rk_eq_map_add_ker hS t
    have h₃ := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ t) (S ⊓ B.comap (intCastMatrix₂ ℚ t))
    have h₄ := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ t) S
    have h₅ : T.rk (T.sat ((f ι S).1.map t)) = FiniteLengthSystem.lg (S.map (intCastMatrix₂ ℚ t) : M.Sub κ) := by
      rw [← rk_f, map_f]; rfl
    have h₆ : T.rk (T.sat ((f ι S).1.map t) ⊓ (f κ B).1) = FiniteLengthSystem.lg (S.map (intCastMatrix₂ ℚ t) ⊓ B : M.Sub κ) := by
      rw [← rk_f, inf_f, map_f]; rfl
    rw [map_inf_comap, inf_assoc, ← PP.Sub.comap_inf, inf_bot_eq] at h₁ h₃
    rw [sat_inf (T.map_mem'' t _ hS.1) (map_le_o t hS.2.1) hB.1 hB.2.1, sat_eq hB] at h₁
    rw [rk_f] at h₂ ⊢
    linarith
  have top_f : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.eq_of_le pure_o.1 (f ι ⊤).2.2.1 (by rw [pure_o.2, rk_f, FiniteLengthSystem.length_top_eq, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, rk_f _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.oplus B)).1 = (f ι S).1.oplus (f κ B).1
  rw [oplus_eq, ← top_inf_eq (S.comap _), ← intCastMatrix_sel (R := ℚ), ← intCastMatrix_sel (R := ℚ), comap_f, comap_f, top_f,
    inf_assoc, ← oplus_eq, pow_sum, inf_eq_right.2 (oplus_mono (f ι S).2.2.1 (f κ B).2.2.1)]

namespace Bars
variable {M : FiniteLengthSystem.{0} ℚ} {T : Closed} (b : Bars M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem bar_top (hm : M.mass = 1) : b.bar (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.eq_of_le pure_o.1 (b.pure ⊤).1.2.1 (by rw [pure_o.2, (b.pure ⊤).2, FiniteLengthSystem.length_top_eq, hm, mul_one])
theorem bar_bot : b.bar (⊥ : M.Sub ι) = ⊥ :=
  (pure_bot.1.eq_of_le (b.pure ⊥).1 bot_le (by rw [pure_bot.2, (b.pure ⊥).2, FiniteLengthSystem.length_bot₂])).symm
theorem bar_inf (S S' : M.Sub ι) : b.bar (S ⊓ S') = b.bar S ⊓ b.bar S' := by
  classical
  simpa only [intCastMatrix_one, comap_one] using b.comap 1 S S'
private theorem bar_map (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.bar (S.map (intCastMatrix₂ ℚ t)) = T.sat ((b.bar S).map t) := by
  have hS := (b.pure S).1
  refine ((pure_sat (T.map_mem'' t _ hS.1) (map_le_o t hS.2.1)).1.eq_of_le (b.pure _).1
    (sat_le (T.map_mem'' t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := rk_eq_map_add_ker hS t
  rw [← b.bar_bot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ t) S]
theorem bar_sup_eq_sat (S S' : M.Sub ι) : b.bar (S ⊔ S') = T.sat (b.bar S ⊔ b.bar S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((pure_sat mem (sup_le hS.2.1 hS'.2.1)).1.eq_of_le (b.pure _).1
    (sat_le mem (b.pure _).1 (b.bar.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := rk_sat_sup hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [sat_eq hS, sat_eq hS', sat_eq (hS.inf hS'), ← b.bar_inf, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteLengthSystem.length_modular₂ S S']
theorem rel_bar_window_le (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.bar S) (T.win φ (b.bar S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.rel_window_le_rank (b.pure S').1 hφ).trans_eq ?_
  rw [← b.bar_inf, (b.pure _).2, (b.pure _).2, ← FiniteLengthSystem.toReal_rel_of_le inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (FiniteLengthSystem.rel_ne_top _ _), M.rel_inf]

section Act
variable {Γ : Type} [Group Γ] (a : PP.Act Γ M.toPP) (a' : T.Act Γ) (g : Γ)

private theorem act_bar_word (hm : M.mass = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.bar U) = b.bar ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : PP.Word 𝒰 ι S) :
    a'.app g (b.bar S) = b.bar ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [PP.Hom.app_bot, b.bar_bot, a'.bot]
  | inf _ _ e e' => rw [PP.Hom.app_inf, b.bar_inf, b.bar_inf, a'.inf g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [PP.Hom.app_sup, b.bar_sup_eq_sat, b.bar_sup_eq_sat,
      a'.sat g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := exists_eq_smul_intCastMatrix t
    rw [map_smul_of_isUnit hc, PP.Hom.app_map, b.bar_map, b.bar_map,
      a'.sat g (T.map_mem'' t _ hA.1) (map_le_o t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := exists_eq_smul_intCastMatrix t
    rw [comap_smul_of_isUnit hc, PP.Hom.app_comap, ← top_inf_eq (B.comap _),
      ← top_inf_eq (((a.hom g).app _ B).comap _), b.comap, b.comap, b.bar_top hm,
      a'.inf_comap g t _ o_mem_C _ (b.pure B).1.1, a'.o, e]
end Act

theorem act_bar (hm : M.mass = 1) {Γ : Type} [Group Γ] (a : PP.Act Γ M.toPP)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := M) ((a.hom g).app ι S) = FiniteLengthSystem.lg S) (a' : T.Act Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.WordClosure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.bar U) = b.bar ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.bar S) = b.bar ((a.hom g).app ι S) := by
  let f : M.Sub ι → PureSub T ι := fun S => ⟨a'.app g (b.bar S), (a'.pure g (b.pure S).1).1⟩
  let f' : M.Sub ι → PureSub T ι := fun S => ⟨b.bar ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.le_iff g (b.pure A).1.1 (b.pure B).1.1).2 (b.bar.mono le)
  have hf' : Monotone f' := fun A B le => b.bar.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (ValLat.eq_of_dense (s := {B | PP.Word 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (ValLat.d1_map_le hf fun A => (a'.pure g (b.pure A).1).2.trans (b.pure A).2)
    (ValLat.d1_map_le hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.act_bar_word a a' g hm (h g) hB)) S)
end Bars

end AbcFoundations
