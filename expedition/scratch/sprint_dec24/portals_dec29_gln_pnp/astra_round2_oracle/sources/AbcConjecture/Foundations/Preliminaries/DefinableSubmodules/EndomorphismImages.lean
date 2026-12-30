module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem mapEnd_le_iff_mem {f : M.defEnd} {A B : M.Sub ι} :
    A.mapEnd f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem mapEnd_sup (f : M.defEnd) (A B : M.Sub ι) : (A ⊔ B).mapEnd f = A.mapEnd f ⊔ B.mapEnd f :=
  (gc_mapEnd f).l_sup

theorem mapEnd_bot (f : M.defEnd) : (⊥ : M.Sub ι).mapEnd f = ⊥ := (gc_mapEnd f).l_bot

theorem mapEnd_smul_le (c : R) (f : M.defEnd) (A : M.Sub ι) : A.mapEnd (c • f) ≤ A.mapEnd f :=
  mapEnd_le_iff_mem.2 fun x hx => (A.mapEnd f).1.smul_mem c ⟨x, hx, rfl⟩

theorem mapEnd_neg (f : M.defEnd) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.defEnd, A.mapEnd (-g) ≤ A.mapEnd g := fun g => by simpa using mapEnd_smul_le (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem mapEnd_sub_le (f g : M.defEnd) (A : M.Sub ι) : A.mapEnd (f - g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rw [sub_eq_add_neg, ← mapEnd_neg g]
  exact mapEnd_add_le f (-g) A

theorem mapEnd_sum_le {J : Type*} {s : Finset J} {f : J → M.defEnd} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.mapEnd (f j) ≤ B) : A.mapEnd (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.mapEnd g ≤ B) (fun g g' hg hg' => (mapEnd_add_le g g' A).trans (sup_le hg hg'))
    ((mapEnd_zero A).trans_le bot_le) h

theorem mapEnd_mul_top_le (f g : M.defEnd) : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul]
  exact mapEnd_mono f le_top

theorem mapEnd_top_eq_bot {f : M.defEnd} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero ⊤⟩
  exact congrFun (mem_bot.1 (mapEnd_le_iff_mem.1 h.le (fun _ => w) trivial)) ()

theorem mapEnd_inv_mapEnd (u : M.defEndˣ) (A : M.Sub ι) : (A.mapEnd u.1).mapEnd u⁻¹.1 = A := by
  rw [← mapEnd_mul, Units.inv_mul, mapEnd_one]

theorem mapEnd_mapEnd_inv (u : M.defEndˣ) (A : M.Sub ι) : (A.mapEnd u⁻¹.1).mapEnd u.1 = A := by
  rw [← mapEnd_mul, Units.mul_inv, mapEnd_one]

theorem mem_mapEnd_top_of_idem {e : M.defEnd} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).mapEnd e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem mapEnd_top_le_iff {e f : M.defEnd} (he : e * e = e) :
    (⊤ : M.Sub Unit).mapEnd f ≤ (⊤ : M.Sub Unit).mapEnd e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_mul_top_le e f⟩
  exact (mem_mapEnd_top_of_idem he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem mapEnd_top_inf {e e' : M.defEnd} (he : e * e = e) (he' : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = (⊤ : M.Sub ι).mapEnd (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (mapEnd_mul_top_le e e') (h ▸ mapEnd_mul_top_le e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(mem_mapEnd_top_of_idem he').1 hx.2, (mem_mapEnd_top_of_idem he).1 hx.1]

theorem isCompl_of_idem {e : M.defEnd} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).mapEnd e) ((⊤ : M.Sub ι).mapEnd (1 - e)) := by
  have he' : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [mapEnd_top_inf he he'.one_sub (by noncomm_ring), he'.mul_one_sub_self, mapEnd_zero]
  · simpa only [add_sub_cancel, mapEnd_one] using mapEnd_add_le e (1 - e) (⊤ : M.Sub ι)

end Sub
end PP

namespace FiniteLengthSystem
open PP
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι : Type} [Fintype ι]

theorem length_mapEnd_le (f : M.toPP.defEnd) (S : M.Sub ι) : lg (M := M) (S.mapEnd f) ≤ lg S := by
  linarith [length_eq_mapEnd_add_inf_ker f S, length_nonneg₃ (M := M) (S ⊓ Sub.comapEnd f ⊥)]

theorem length_mapEnd_sub_le (f : M.toPP.defEnd) {S T : M.Sub ι} (h : T ≤ S) :
    lg (M := M) (S.mapEnd f) - lg (M := M) (T.mapEnd f) ≤ lg S - lg T := by
  linarith [length_eq_mapEnd_add_inf_ker f S, length_eq_mapEnd_add_inf_ker f T, length_mono₂ (M := M) (inf_le_inf_right (Sub.comapEnd f ⊥) h)]

theorem mapEnd_iSup {J : Sort*} (f : M.toPP.defEnd) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).mapEnd f = ⨆ j, (A j).mapEnd f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.gc_mapEnd f)

theorem length_sup_le₃ (A B : M.Sub ι) : lg (A ⊔ B) ≤ lg A + lg B := by
  linarith [length_modular₂ A B, length_nonneg₃ (A ⊓ B)]

theorem length_add_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) : lg A + lg B = M.mass := by
  rw [← length_modular₂, h.sup_eq_top, h.inf_eq_bot, length_bot₂, add_zero, mass]

theorem le_of_le_sup_small {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => lg (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (eq_of_le_of_length_le₂ le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (lg B)) (h.mono fun n hn => ?_)
  exact (length_mono₂ (sup_le hn le_sup_left)).trans (length_sup_le₃ B (T n))
end FiniteLengthSystem

end AbcFoundations
