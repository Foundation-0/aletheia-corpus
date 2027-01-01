import Comparison.Controlled

/-! A request names an argument by its source, never by the unknown
final witness. A code names the index, an old constant or a coordinate. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Control
variable {R S P n k j x y p q r l G : Z}


def codes (Y : Z) := prod omegaZ (omegaZ ∪ Y)

def Eval (w z o d p i t x : Z) :=
  (p = pair z z ∧ x = i) ∨ p = pair o x ∨ ∃ j ∈ w, p = pair d j ∧ pair j x ∈ t

abbrev evalAt := Eval omegaZ (natZ 0) (natZ 1) (natZ 2)

theorem eval_unique (fn : UniqueValues t) (h : evalAt p i t x) (k : evalAt p i t y) :
    x = y := by
  rcases h with ⟨rfl,rfl⟩|rfl|⟨j,_,rfl,e⟩ <;>
    rcases k with ⟨a,rfl⟩|a|⟨l,_,a,b⟩
  · rfl
  · have := natZ_inj.mp (pair_inj.mp a).1; omega
  · have := natZ_inj.mp (pair_inj.mp a).1; omega
  · have := natZ_inj.mp (pair_inj.mp a).1; omega
  · exact (pair_inj.mp a).2
  · have := natZ_inj.mp (pair_inj.mp a).1; omega
  · have := natZ_inj.mp (pair_inj.mp a).1; omega
  · have := natZ_inj.mp (pair_inj.mp a).1; omega
  · obtain rfl := (pair_inj.mp a).2
    exact fn e b

def Names (Y H b f x : Z) :=
  ∃ p ∈ H, p ∈ codes Y ∧ ∃ k : ℕ, ∀ n : ℕ, k ≤ n →
    ∀ t, IsFunc (natZ n) Y t → Tuples.Sub t f → evalAt p b t x

theorem names (m : ModelsZF D) (dc : DC D) (hy : Y ∈ D) :
    Prepare D (fun _ H => ∀ b f, f ∈ sequences D Y →
      ∀ x ∈ hull Y H b f, Names Y H b f x) := by
  apply (Prepare.both m dc (Prepare.naturals m)
    (Prepare.pairs m m.omega_mem (m.un m.omega_mem hy))).refine_of
  rintro _ _ _ H _ _ ⟨o,c⟩ b f hf x hx
  have code (n : ℕ) {z : Z} (h : z ∈ omegaZ ∪ Y) (k : z ∈ H) :
      pair (natZ n) z ∈ H ∧ pair (natZ n) z ∈ codes Y :=
    ⟨c _ (natZ_in_omega n) (o (natZ_in_omega n)) _ h k,pair_mem_prod.mpr ⟨natZ_in_omega n,h⟩⟩
  rcases mem_hull.mp hx with rfl|⟨a,k⟩|⟨_,j,hj,t⟩
  · obtain ⟨h,p⟩ := code 0 (mem_union.mpr (.inl (natZ_in_omega 0))) (o (natZ_in_omega 0))
    exact ⟨_,h,p,0,fun _ _ _ _ _ => .inl ⟨rfl,rfl⟩⟩
  · obtain ⟨h,p⟩ := code 1 (mem_union.mpr (.inr k)) a
    exact ⟨_,h,p,0,fun _ _ _ _ _ => .inr (.inl rfl)⟩
  · obtain ⟨h,p⟩ := code 2 (mem_union.mpr (.inl hj)) (o hj)
    obtain ⟨r,rfl⟩ := omegaZ_cases hj
    refine ⟨_,h,p,r+1,?_⟩
    intro n le s a sub
    obtain ⟨u,k,_⟩ := a.2 _ (natZ_lt.mpr le)
    obtain rfl := (isFunc_iff.mp (mem_sep.mp hf).2).2.1 (sub _ k) t
    exact .inr (.inr ⟨_,hj,rfl,k⟩)

theorem codes_mem (m : ModelsZF D) (hy : Y ∈ D) : codes Y ∈ D :=
  m.product m.omega_mem (m.un m.omega_mem hy)
end Control

end
end UniversalDet.TA
