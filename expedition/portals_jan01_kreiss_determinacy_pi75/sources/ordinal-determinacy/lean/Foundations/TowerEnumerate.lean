import Foundations.TowerGoals

/-! On a stable club each sampled internally countable subset of U
is included in the sample. Choose the enumeration graphs uniformly. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

theorem enumerate_all (m : ModelsZFC M) (hu : U ∈ M) :
    ∃ F ∈ M, IsFunc (CountableIn M U) ((prod omegaZ U).powerset ∩ M) F ∧
      ∀ a G, pair a G ∈ F → Partial omegaZ a G := by
  let V := CountableIn M U
  let J := (prod omegaZ U).powerset ∩ M
  let S := filterPairs (prod V J) (Partial omegaZ)
  have hv := countable_in m.1 hu
  have hj := m.1.power _ (m.1.product m.1.omega_mem hu)
  have hs : S ∈ M := by
    apply table_mem m.1 (m.1.product hv hj) (fun _ : Fin 1 => omegaZ) (fun _ => m.1.omega_mem) _
      (fun _ v => Partial (v (some (some (some 0)))) (v (some none)) (v none))
    · unfold Partial
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨F,hf,t,q⟩ := Omega.select m hv hj hs (by
    intro a h
    obtain ⟨G,hg,k⟩ := partial_exists m.1 (countable_parts h).1 (countable_parts h).2
      (lists_of_count m.1 h)
    exact ⟨_,hg,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hg⟩,k⟩⟩)
  exact ⟨_,hf,t,fun _ _ e => (pair_filterPairs.mp (q e)).2⟩

def PickEntry : Rule3 (Fin 3) := fun M v a i y =>
  a ∈ v 0 → i ∈ v 1 → ∀ G ∈ M, pair a G ∈ v 2 → ∀ x ∈ a, pair i x ∈ G → x = y

theorem pick_code : Described3 PickEntry := by
  intro β v a i y
  unfold PickEntry
  firstOrder

theorem Stage.covers (s : Stage M K W) (hu : U ∈ W) :
    Sustains M K W (fun a => ∀ b ∈ a, b ∈ CountableIn M U → b ⊆ a) := by
  have m := s.model
  have u := s.old hu
  have hv := countable_in m.1 u
  obtain ⟨F,hf,t,k⟩ := enumerate_all m u
  have w := count_of_lists m.1 m.1.omega_mem
    (show omegaZ ⊆ W from fun _ e => s.large.trans _ s.large.omega_mem e)
    (Limit.Packing.Lists.idle m.1 m.1.omega_mem)
  have e : InModel M ![CountableIn M U,omegaZ,F] := by
    intro i; fin_cases i; exact hv; exact m.1.omega_mem; exact hf
  have q := s.answers pick_code e (by
    intro b hb i _
    by_cases r : ∃ G ∈ M, pair b G ∈ F ∧ ∃ x ∈ b, pair i x ∈ G
    · obtain ⟨G,_,l,x,hx,g⟩ := r
      refine ⟨_,s.large.trans _ hb hx,?_⟩
      intro _ wi H _ p y hy j
      obtain rfl := isFunc_unique t l p
      exact (k _ _ l).1 _ wi _ hy _ hx j g
    refine ⟨_,hb,?_⟩
    intro _ _ _ v p _ x y
    exact (r ⟨_,v,p,_,x,y⟩).elim)
  refine ((s.contains w).and s q).mono ?_
  rintro a _ ⟨d,l⟩ b hb r x hx
  obtain ⟨G,z,_⟩ := t.2 _ r
  obtain ⟨i,hi,h⟩ := (k _ _ z).2 _ hx
  obtain ⟨y,hy,p⟩ := l _ hb _ (d hi)
  exact (p r hi _ (snd_in m.1.trans (m.1.trans _ hf z)) z _ hx h).symm ▸ hy

end
end UniversalDet.Foundations.Tower
