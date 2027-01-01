import Foundations.TowerClub

/-! The internal pressing-down argument works for a multivalued
regressive relation. A choice function for that relation is unnecessary. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

def misses (M X A F : Z) :=
  filterPairs (prod X ((CountableIn M X).powerset ∩ M)) fun i C =>
    ClubCode.Club M omegaZ X C ∧ ∀ a ∈ C, a ∈ A → pair a i ∉ F

theorem misses_mem (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M) (hf : F ∈ M) :
    misses M X A F ∈ M := by
  let j := fun i : Fin 4 => some (some (some i))
  have h : InModel M ![omegaZ,X,A,F] := by
    intro i; fin_cases i; exact m.omega_mem; exact hx; exact ha; exact hf
  apply table_mem m (m.product hx (m.power _ (countable_in m hx))) _ h _
    (fun W v => ClubCode.Club W (v (j 0)) (v (j 1)) (v none) ∧
      ∀ a ∈ v none, a ∈ v (j 2) → pair a (v (some none)) ∉ v (j 3))
  · apply Expressible.conj (ClubCode.club_code _ _ _)
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem Positive.press (h : Positive M X A) (m : ModelsZFC M) (hx : X ∈ M)
    (hf : F ∈ M) (r : ∀ a ∈ A, ∃ i ∈ a, pair a i ∈ F) :
    ∃ i ∈ X, Positive M X (fiber A F i) := by
  by_contra! n
  let V := (CountableIn M X).powerset ∩ M
  have hv := m.1.power _ (countable_in m.1 hx)
  have q : ∀ i ∈ X, ∃ C ∈ V, pair i C ∈ misses M X A F := by
    intro i hi
    have z : fiber A F i ⊆ CountableIn M X := fun _ w => h.domain (mem_sep.mp w).1
    obtain ⟨C,c,d⟩ := miss (fiber_in m.1 h.member hf (m.1.trans _ hx hi)) z (n _ hi)
    have v : C ∈ V := mem_inter.mpr ⟨mem_powerset.mpr c.domain,c.member⟩
    exact ⟨_,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,v⟩,
      (ClubCode.club m.1 hx c.member).mpr c,fun _ k l t => d _ k (mem_sep.mpr ⟨l,t⟩)⟩⟩
  obtain ⟨G,hg,g,s⟩ := Omega.select m hx hv (misses_mem m.1 hx h.member hf) q
  have l : ClubList M X G := by
    refine ⟨hg,isFunc_unique g,?_⟩
    intro i C w
    have c := m.1.trans _ hv (pair_mem_prod.mp (g.1 w)).2
    exact (ClubCode.club m.1 hx c).mp (pair_filterPairs.mp (s w)).2.1
  obtain ⟨B,b,k⟩ := l.diagonal m hx
  obtain ⟨a,ha,e⟩ := h.meets _ b
  obtain ⟨i,hi,p⟩ := r _ e
  obtain ⟨C,w,_⟩ := g.2 _ ((countable_parts (h.domain e)).2 hi)
  exact (pair_filterPairs.mp (s w)).2.2 a (k _ ha _ hi _ w) e p

end
end UniversalDet.Foundations.Tower
