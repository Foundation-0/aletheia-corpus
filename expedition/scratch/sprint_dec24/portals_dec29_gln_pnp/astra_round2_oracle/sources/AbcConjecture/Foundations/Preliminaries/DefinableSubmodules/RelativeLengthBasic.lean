module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthLattices
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations
universe u

namespace PreLen
variable {R : Type} [CommRing R] (M : PreLen.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open PP PP.Sub

theorem rel_self (A : M.toPP.Sub ι) : M.rel A A = 0 := M.rel_of_le le_rfl
theorem rel_sup_left (A B : M.toPP.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one, comap_one] using M.rel_map 1 A B
theorem rel_sup_left' (A B : M.toPP.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, rel_sup_left]
theorem rel_congr {A B B' : M.toPP.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]
theorem rel_mono_left {A A' : M.toPP.Sub ι} (h : A ≤ A') (B : M.toPP.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.rel_of_le h] using M.rel_triangle A A' B
theorem rel_anti_right (A : M.toPP.Sub ι) {B B' : M.toPP.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.rel_of_le h] using M.rel_triangle A B B'
theorem rel_map_left (t : Matrix κ ι R) (A : M.toPP.Sub ι) (B : M.toPP.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, rel_sup_left]
theorem rel_map_map (t : Matrix κ ι R) (A B : M.toPP.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap t ⊥) := by rw [rel_map_left, comap_map]
theorem rel_map_map_of_le (t : Matrix κ ι R) {A B : M.toPP.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap t ⊥) := by
  rw [rel_map_map, ← M.rel_inf, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem rel_eq_map_add_ker (t : Matrix κ ι R) {A B : M.toPP.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ comap t ⊥) B := by
  rw [M.rel_map_map_of_le t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ comap t ⊥) (sup_le h inf_le_left),
    rel_sup_left']
theorem rel_map_of_inf_ker (t : Matrix κ ι R) {A B : M.toPP.Sub ι} (h : (A ⊔ B) ⊓ comap t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← rel_sup_left, ← Sub.map_sup, M.rel_map_map_of_le t le_sup_right, h, sup_bot_eq, rel_sup_left]
theorem rel_map_split [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toPP.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel_map_of_inf_ker t (by rw [ker_eq_bot h, inf_bot_eq])
theorem rel_oplus (A B : M.toPP.Sub ι) (A' B' : M.toPP.Sub κ) :
    M.rel (A.oplus A') (B.oplus B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toPP.Sub ι) (X' : M.toPP.Sub κ), (X.oplus X').map (selectionMatrix₂ R Sum.inl) = X := fun X X' =>
    ext_mem fun y => by
      simp only [mem_map, mem_oplus, act_selectionMatrix]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toPP.Sub ι) (X' : M.toPP.Sub κ), (X.oplus X').map (selectionMatrix₂ R Sum.inr) = X' := fun X X' =>
    ext_mem fun y => by
      simp only [mem_map, mem_oplus, act_selectionMatrix]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.oplus A') ((A ⊓ B).oplus A') = M.rel A B := by
    rw [← hl A A', rel_map_left, hl]
    refine M.rel_congr (ext_mem fun x => ?_)
    simp only [mem_inf, mem_oplus, mem_comap, act_selectionMatrix]
    tauto
  have h₂ : M.rel ((A ⊓ B).oplus A') ((A ⊓ B).oplus (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel_map_left, hr]
    refine M.rel_congr (ext_mem fun x => ?_)
    simp only [mem_inf, mem_oplus, mem_comap, act_selectionMatrix]
    tauto
  rw [← M.rel_inf, oplus_inf, M.rel_add (oplus_mono le_rfl inf_le_left) (oplus_mono inf_le_left le_rfl), h₁, h₂]
end PreLen

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem length_nonneg₃ (A : M.Sub ι) : 0 ≤ lg A := ENNReal.toReal_nonneg
theorem length_mono₂ {A B : M.Sub ι} (h : A ≤ B) : lg A ≤ lg B := length_strictMono.monotone h
theorem eq_of_le_of_length_le₂ {A B : M.Sub ι} (h : A ≤ B) (h' : lg B ≤ lg A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (length_strictMono hlt).not_ge h'
theorem toReal_rel_of_le {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = lg A - lg B := by
  rw [lg, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _), lg,
    add_sub_cancel_right]
theorem d1_of_le {A B : M.Sub ι} (h : B ≤ A) : ValLat.d1 A B = lg A - lg B := by
  rw [ValLat.d1, sup_eq_left.2 h, inf_eq_right.2 h, val_eq_length, val_eq_length]
theorem d1_map_add_d1_ker (t : Matrix κ ι R) (A B : M.Sub ι) :
    ValLat.d1 (A.map t : M.Sub κ) (B.map t) + ValLat.d1 (A ⊓ PP.Sub.comap t ⊥) (B ⊓ PP.Sub.comap t ⊥) ≤
      ValLat.d1 A B := by
  simp only [ValLat.d1, val_eq_length]
  have h₁ := length_eq_map_add_ker t (A ⊔ B)
  have h₂ := length_eq_map_add_ker t (A ⊓ B)
  have h₃ := length_mono₂ (M := M) (PP.Sub.map_inf_le t A B)
  have h₄ : lg (A ⊓ PP.Sub.comap t ⊥ ⊔ B ⊓ PP.Sub.comap t ⊥) ≤ lg ((A ⊔ B) ⊓ PP.Sub.comap t ⊥) :=
    length_mono₂ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [PP.Sub.map_sup] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end FiniteLengthSystem

end AbcFoundations
