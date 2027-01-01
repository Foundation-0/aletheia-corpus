import Comparison.UnionGame

/-! TA excludes even a partial single-valued ordinal enumeration of
the reals. A fine measure makes any real-valued function constant on
a positive set, contradicting selection of a missing real. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}


abbrev Reals (D : Z) := powers D omegaZ

theorem reals_mem (m : ModelsZF D) : Reals D ∈ D := m.power _ m.omega_mem

theorem missing (m : ModelsZF D) (h : s ∈ CountableIn D (Reals D)) :
    ∃ r ∈ Reals D, r ∉ s := by
  obtain ⟨f,hf,u,l⟩ := lists_of_count h m
  let R := fun i => ¬ ∃ x ∈ s, pair i x ∈ f ∧ i ∈ x
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ¬ ∃ x ∈ v (some 0), pair (v none) x ∈ v (some 1) ∧ v none ∈ x) := by firstOrder
  have old : omegaZ.sep R ∈ D := p.sep m m.omega_mem ![s,f] (by
    intro i; fin_cases i; exact (countable_parts h).1; exact hf)
  refine ⟨_,mem_powers.mpr ⟨old,sep_subset⟩,?_⟩
  intro k
  obtain ⟨i,hi,e⟩ := l _ k
  have no : i ∉ omegaZ.sep R := fun a => (mem_sep.mp a).2 ⟨_,k,e,a⟩
  apply no
  refine mem_sep.mpr ⟨hi,?_⟩
  rintro ⟨x,_,r,t⟩
  exact no (u r e ▸ t)

def Uniform (R F A n : Z) :=
  (∀ s ∈ A, ∀ r ∈ R, pair s r ∈ F → n ∈ r) ∨
  (∀ s ∈ A, ∀ r ∈ R, pair s r ∈ F → n ∉ r)

theorem homogeneous (m : ModelsZF D) (dc : DC D) (hi : I ∈ D)
    (u : IsMeasure D I U) (hf : F ∈ D) (fn : IsFunc I (Reals D) F) :
    ∃ A ∈ U, ∀ s ∈ A, ∀ t ∈ A, ∀ x ∈ Reals D, ∀ y ∈ Reals D,
      pair s x ∈ F → pair t y ∈ F → x = y := by
  have h := reals_mem m
  have code : Definable (α := Fin 2) (fun _ v => Uniform (v 0) (v 1)) := by
    intro β g a n; unfold Uniform; firstOrder
  have v : InModel D ![Reals D,F] := by intro i; fin_cases i; exact h; exact hf
  have hr := internal_pairs m (m.product u.internal m.omega_mem) (@code) v
  have choice (n : Z) (hn : n ∈ omegaZ) : ∃ A ∈ U, Uniform (Reals D) F A n := by
    let S := I.sep (fun s => ∃ r ∈ Reals D, pair s r ∈ F ∧ n ∈ r)
    have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ r ∈ v (some 0), pair (v none) r ∈ v (some 1) ∧ v (some 2) ∈ r) := by firstOrder
    have e : S ∈ D := p.sep m hi ![Reals D,F,n] (by
      intro i; fin_cases i; exact h; exact hf; exact m.trans _ m.omega_mem hn)
    rcases u.decides S (mem_powers.mpr ⟨e,sep_subset⟩) with a|a
    · refine ⟨_,a,.inl ?_⟩
      intro s hs r _ f
      obtain ⟨_,x,_,k,t⟩ := mem_sep.mp hs
      exact (isFunc_iff.mp fn).2.1 k f ▸ t
    · exact ⟨_,a,.inr (fun _ hs _ t e f => (mem_sdiff.mp hs).2
        (mem_sep.mpr ⟨(mem_sdiff.mp hs).1,_,t,e,f⟩))⟩
  obtain ⟨p,hp,k⟩ := cover m dc u.internal hr (omega_small m (X := omegaZ) (fun _ t => t))
    ⟨_,u.unit⟩ (by
      intro i a
      obtain ⟨_,b,s⟩ := choice i a
      exact ⟨_,b,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,a⟩,s⟩⟩)
  have full := u.complete _ hp (fun i => (p i).property)
  refine ⟨_,full,?_⟩
  intro s a t b x hx y hy e f
  ext n
  by_cases hn : n ∈ omegaZ
  · obtain ⟨i,hi⟩ := k _ hn
    rcases (pair_filterPairs.mp hi).2 with q|q
    · exact iff_of_true (q _ ((mem_sep.mp a).2 i) _ hx e) (q _ ((mem_sep.mp b).2 i) _ hy f)
    · exact iff_of_false (q _ ((mem_sep.mp a).2 i) _ hx e) (q _ ((mem_sep.mp b).2 i) _ hy f)
  · exact iff_of_false (fun k => hn ((mem_powers.mp hx).2 k)) (fun k => hn ((mem_powers.mp hy).2 k))

def Omits (I R E s r : Z) :=
  r ∉ s ∧ ∃ i ∈ I, pair i r ∈ E ∧ ∀ j ∈ i, ∀ y ∈ R, pair j y ∈ E → y ∈ s

theorem no_enumeration (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (he : E ∈ D)
    (un : UniqueValues E) (onto : ∀ r ∈ Reals D, ∃ i ∈ I, pair i r ∈ E) : False := by
  let R := Reals D
  let C := CountableIn D R
  let F := filterPairs (prod C R) (Omits I R E)
  have hr := reals_mem m
  have hc := countable_in m hr
  have code : Definable (α := Fin 3) (fun _ v => Omits (v 0) (v 1) (v 2)) := by
    intro β g a b; unfold Omits; firstOrder
  have v : InModel D ![I,R,E] := by intro i; fin_cases i; exact hi; exact hr; exact he
  have hf : F ∈ D := internal_pairs m (m.product hc hr) (@code) v
  have fn : IsFunc C R F := by
    refine ⟨by unfold F filterPairs; exact sep_subset,?_⟩
    intro s hs
    obtain ⟨x,hx,k⟩ := missing m hs
    obtain ⟨i,t,e⟩ := onto x hx
    obtain ⟨a,⟨ha,r,h,b,n⟩,l⟩ := ZFSet.mem_wf.has_min
      {a | a ∈ I ∧ ∃ r ∈ R, pair a r ∈ E ∧ r ∉ s} ⟨i,t,x,hx,e,k⟩
    have low (j : Z) (hj : j ∈ a) (y : Z) (hy : y ∈ R) (g : pair j y ∈ E) : y ∈ s :=
      Classical.byContradiction fun no => l _ ⟨o.mem_trans hj ha,y,hy,g,no⟩ hj
    refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hs,h⟩,n,a,ha,b,low⟩,?_⟩
    intro y hy
    unfold F at hy
    obtain ⟨sub,miss,j,hj,g,u⟩ := pair_filterPairs.mp hy
    rcases (o.mem ha).mem_trichotomous (o.mem hj) with p|p|p
    · exact (n (u _ p _ h b)).elim
    · subst j; exact un g b
    · exact (miss (low _ p _ (pair_mem_prod.mp sub).2 g)).elim
  have q := quasi_ultra m dc ta hr
  obtain ⟨A,hA,same⟩ := homogeneous m dc hc q.measure hf fn
  obtain ⟨s,hs⟩ := q.measure.nonempty hA
  obtain ⟨r,h,k⟩ := (isFunc_iff.mp fn).2.2 _ ((q.measure.parts hA).2 hs)
  obtain ⟨t,ht,a,hit⟩ := q.measure.somewhere hA (q.fine r h)
  obtain ⟨y,hy,e⟩ := (isFunc_iff.mp fn).2.2 _ ht
  obtain rfl := same _ hs _ a _ h _ hy k e
  unfold F at e
  exact (pair_filterPairs.mp e).2.1 (mem_sep.mp hit).2
end Cut

end
end UniversalDet.TA
