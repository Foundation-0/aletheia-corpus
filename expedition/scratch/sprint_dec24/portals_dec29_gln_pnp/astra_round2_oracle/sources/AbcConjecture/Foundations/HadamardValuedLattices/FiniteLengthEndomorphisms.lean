module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationAction
public import AbcConjecture.Foundations.HadamardValuedLattices.Cells
import AbcConjecture.Foundations.HadamardValuedLattices.DefinableEndomorphisms.CellIdempotents
import AbcConjecture.Foundations.HadamardValuedLattices.DefinableEndomorphisms.Powers

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι : Type} [Fintype ι]
open HCone
theorem exists_idem {x x' : M.F} (h : Fil.Opp x x') (a : ℝ) (ha : x.law {a} = 0) :
    ∃ e : M.toPP.defEnd, e * e = e ∧ PP.Sub.mapEnd e ⊤ = x.step a ∧ PP.Sub.mapEnd (1 - e) ⊤ = x'.step (-a) :=
  PP.exists_idem_of_isCompl (h.isCompl ha)
theorem keeps_iff {x x' : M.F} (h : Fil.Opp x x') (_hm : x.mean = 0) (S : M.Sub Unit) : Fil.KeepsSub x x' S ↔
    ∀ a, x.law {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.keepsSub_iff S
def rk (f : M.toPP.defEnd) : ℝ := lg (PP.Sub.mapEnd f (⊤ : M.Sub Unit))
theorem rk_nonneg (f : M.toPP.defEnd) : 0 ≤ rk f := ENNReal.toReal_nonneg
theorem rk_eq_zero {f : M.toPP.defEnd} : rk f = 0 ↔ f = 0 :=
  ⟨fun h => DefinableEnd.mapEnd_top_eq_bot.1 (RkLat.eq_bot_of_val (L := M.Sub Unit) h.le),
    fun h => by rw [rk, DefinableEnd.mapEnd_top_eq_bot.2 h, length_bot₂]⟩
theorem rk_add_le (f g : M.toPP.defEnd) : rk (f + g) ≤ rk f + rk g :=
  (length_mono₂ (PP.Sub.mapEnd_add_le f g ⊤)).trans (DefinableEnd.length_sup_le₄ _ _)
theorem rk_neg (f : M.toPP.defEnd) : rk (-f) = rk f := by rw [rk, DefinableEnd.mapEnd_neg, rk]
theorem rk_mul_le (f g : M.toPP.defEnd) : rk (f * g) ≤ rk f ∧ rk (f * g) ≤ rk g :=
  ⟨length_mono₂ (DefinableEnd.mapEnd_mul_top_le f g), by rw [rk, PP.Sub.mapEnd_mul]; exact DefinableEnd.length_mapEnd_le₂ f _⟩
theorem rk_add_of_orth {e e' : M.toPP.defEnd} (he : e * e = e) (he' : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : rk (e + e') = rk e + rk e' := by
  obtain ⟨sup, inf⟩ := DefinableEnd.mapEnd_add_of_orth (ι := Unit) he he' h h'
  rw [rk, rk, rk, ← length_modular₂, ← sup, inf, length_bot₂, add_zero]
theorem d1_mapEnd_le (f g : M.toPP.defEnd) (S : M.Sub ι) :
    ValLat.d1 (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤ 2 * Fintype.card ι * rk (f - g) := by
  have h₁ : _ ≤ _ * rk (f - g) := DefinableEnd.rel_mapEnd_le f g S
  have h₂ : _ ≤ _ * rk (g - f) := DefinableEnd.rel_mapEnd_le g f S
  rw [← neg_sub, rk_neg] at h₂
  rw [ValLat.d1_eq]
  linarith
theorem defEnd_complete (f : ℕ → M.toPP.defEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, lg (PP.Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toPP.defEnd, Tendsto (fun n => lg (PP.Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  DefinableEnd.exists_lim f h
private def rkSeminorm (M : FiniteLengthSystem.{u} R) : AddGroupSeminorm M.toPP.defEnd where
  toFun := rk
  map_zero' := rk_eq_zero.2 rfl
  add_le' := rk_add_le
  neg' := rk_neg
theorem exists_tsum {J : Type*} (f : J → M.toPP.defEnd) (h : Summable fun j => rk (f j)) :
    ∃ g : M.toPP.defEnd, Tendsto (fun s : Finset J => rk (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let := (rkSeminorm M).toSeminormedAddCommGroup
  have : CompleteSpace M.toPP.defEnd := Metric.complete_of_cauchySeq_tendsto fun a ha => by
    simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
    exact (defEnd_complete a ha).imp fun g hg => tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem exists_unitHom (f : M.toPP.defEndˣ) :
    ∃ φ : M.toPP.Hom M.toPP, PreservesLength φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  obtain ⟨φ, hφ⟩ := PP.exists_unitHom f
  have inj : Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, DefinableEnd.length_mapEnd_of_injective inj], hφ⟩
theorem exists_cellIdem {Ω : Type*} [MeasurableSpace Ω] (C : CellAlg Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toPP.defEnd, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → PP.Sub.mapEnd (e E) ⊤ = C.cell E) ∧
      ∀ S, C.KeepsSub S ↔ ∀ E, MeasurableSet E → PP.Sub.mapEnd (e E) S ≤ S := by
  obtain ⟨e, he⟩ := DefinableEnd.exists_idem_cell C
  exact ⟨e, DefinableEnd.idem_univ he, fun _ _ => DefinableEnd.idem_inter he, fun _ _ => DefinableEnd.idem_union he, fun E hE => (he E hE).2.1,
    DefinableEnd.keepsSub_iff_idem he⟩
theorem keepsSub_word {x x' : M.F} (h : Fil.Opp x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Fil.KeepsSub x x' U)
    {S : M.Sub ι} (hS : PP.Word 𝒰 ι S) : Fil.KeepsSub (powFiltration ι x) (powFiltration ι x') S := DefinableEnd.keepsSub_word h h𝒰 hS
theorem powFiltration_unit₂ (x : M.F) : powFiltration Unit x = x := DefinableEnd.powFiltration_unit x
end FiniteLengthSystem

end AbcFoundations
