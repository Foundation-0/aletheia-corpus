import Comparison.Realize

/-! Internal families with two inputs. This lets a finite list of
named operations handle all formulas of an internal language. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {R : Z} {k : ℕ} {v : Fin k → Z} {Q : Ternary k}

def grouped (Q : Ternary k) : Binary (Fin (k+2)) :=
  fun W v z t => ∃ x ∈ v 0, ∃ y ∈ v 1,
    z = pair x y ∧ Q W (fun i => v i.succ.succ) x y t

theorem grouped_code (q : Formula3 Q) : Definable (grouped Q) := by
  intro β g z t
  unfold grouped
  firstOrder
  exact q (fun j => some (some (g j.succ.succ))) (some none) none (some (some t))

theorem grouped_at (ha : a ∈ A) (hb : b ∈ B) :
    grouped Q D (Fin.cases A (Fin.cases B v)) (pair a b) = Q D v a b := by
  funext t
  apply propext
  constructor
  · rintro ⟨_,_,_,_,e,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact k
  exact fun k => ⟨_,ha,_,hb,rfl,k⟩

namespace Prepare
theorem two_inputs (m : ModelsZF D) (dc : DC D) (ha : A ∈ D) (hb : B ∈ D)
    (hc : C ∈ D) (q : Formula3 Q) (hv : InModel D v) :
    Prepare D (fun _ H => ∀ a ∈ A, a ∈ H → ∀ b ∈ B, b ∈ H → C.sep (Q D v a b) ∈ H) := by
  have u : InModel D (Fin.cases A (Fin.cases B v)) := Fin.cases ha (Fin.cases hb hv)
  apply (both m dc (pairs m ha hb)
    (sets m (m.product ha hb) hc (grouped_code (@q)) u)).refine_of
  rintro _ _ _ _ _ _ ⟨p,h⟩ a i l b j t
  rw [← grouped_at (Q := Q) (D := D) (v := v) i j]
  exact h _ (pair_mem_prod.mpr ⟨i,j⟩) (p _ i l _ j t)

theorem solve (m : ModelsZF D) (dc : DC D) (ha : A ∈ D) (hb : B ∈ D)
    (hc : C ∈ D) (q : Formula3 Q) (hv : InModel D v) :
    Prepare D (fun _ H => ∀ a ∈ A, a ∈ H → ∀ b ∈ B, b ∈ H →
      (∃ z ∈ C, Q D v a b z) → ∃ z ∈ H ∩ C, Q D v a b z) := by
  have u : InModel D (Fin.cases A (Fin.cases B v)) := Fin.cases ha (Fin.cases hb hv)
  have r := internal_pairs m (m.product (m.product ha hb) hc) (grouped_code (@q)) u
  apply (both m dc (pairs m ha hb) (requests m r)).refine_of
  rintro _ _ _ _ _ _ ⟨p,h⟩ a i l b j t ⟨z,e,f⟩
  obtain ⟨y,hy,k⟩ := h _ (p _ i l _ j t) z
    (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,e⟩,_,i,_,j,rfl,f⟩)
  obtain ⟨s,k⟩ := pair_filterPairs.mp k
  rw [grouped_at i j] at k
  exact ⟨_,mem_inter.mpr ⟨hy,(pair_mem_prod.mp s).2⟩,k⟩

theorem seed (ha : A ∈ D) (hk : s ∈ CountableIn D A) : Prepare D (fun _ H => s ⊆ H) :=
  ⟨_,ha,_,hk,fun _ _ _ _ _ _ k _ => k⟩

theorem lists (m : ModelsZF D) (dc : DC D) (ha : A ∈ D) :
    Prepare D (fun _ H => ∀ l : List (Letter (H ∩ A)), posZ l ∈ H) := by
  apply (both m dc (naturals m) (bound m (positions_in m ha))).refine_of
  rintro _ _ tr _ _ c ⟨o,t⟩ l
  exact c.positions m ha tr t o (fun _ h => (mem_inter.mp h).2) (fun _ h => (mem_inter.mp h).1) l

end Prepare

end
end UniversalDet.TA
