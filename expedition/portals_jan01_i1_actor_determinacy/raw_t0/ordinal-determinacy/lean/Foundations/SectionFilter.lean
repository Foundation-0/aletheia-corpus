import Foundations.CountableJoin

/-! Specialize Successor.same_countable to old plays on a single
alphabet. This is enough for the section to see its full sample space. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M X D : Z} {δ γ : Ord} {s : OrdinaryTower M δ}

theorem local_countable (m : ModelsZF D) (sub : D ⊆ M) (old : ∀ x : Play (Letter X), playZ x ∈ M → playZ x ∈ D)
    (hx : X ∈ D) : CountableIn M X = CountableIn D X := by
  ext a
  constructor
  · intro k
    have h := (mem_sep.mp k).2
    have inc := (countable_parts k).2
    have pow := mem_powerset.mpr inc
    rcases h with lack|⟨f,hf,fn,surj⟩
    · have eq : a = ∅ := by
        ext x
        exact iff_of_false (fun t => lack ⟨x,t,rfl⟩) (notMem_empty _)
      exact mem_sep.mpr ⟨mem_inter.mpr ⟨pow,eq ▸ m.empty⟩,.inl lack⟩
    have big : IsFunc omegaZ X f := by
      refine ⟨?_,fn.2⟩
      intro z hz
      obtain ⟨i,hi,x,hh,rfl⟩ := mem_prod.mp (fn.1 hz)
      exact pair_mem_prod.mpr ⟨hi,inc hh⟩
    obtain ⟨p,rfl⟩ := isFunc_iff_play.mp big
    have mem := old p hf
    have eq : a = X.sep (fun z => ∃ i ∈ omegaZ, pair i z ∈ playZ p) := by
      ext z
      rw [mem_sep]
      exact ⟨fun t => ⟨inc t,surj _ t⟩,
        fun ⟨_,_,_,entry⟩ => (pair_mem_prod.mp (fn.1 entry)).2⟩
    have hm : a ∈ D := by
      rw [eq]
      have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
          ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
      exact code.sep m hx ![omegaZ,playZ p] (by intro i; fin_cases i; exact m.omega_mem; exact mem)
    exact mem_sep.mpr ⟨mem_inter.mpr ⟨pow,hm⟩,.inr ⟨_,mem,fn,surj⟩⟩
  intro k
  obtain ⟨ha,h⟩ := mem_sep.mp k
  obtain ⟨pow,mem⟩ := mem_inter.mp ha
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨pow,sub mem⟩,?_⟩
  rcases h with lack|⟨f,hf,t⟩
  · exact .inl lack
  exact .inr ⟨f,sub hf,t⟩

theorem countable_equal (m : ModelsZF M) (hd : γ.toZFSet ∈ M)
    (old : ∀ x : ℕ → Z, (∀ n, x n ∈ sets M γ.toZFSet) →
      seqZ x ∈ M → seqZ x ∈ component M γ.toZFSet) :
    CountableIn M (sets M γ.toZFSet) = CountableIn (component M γ.toZFSet) (sets M γ.toZFSet) :=
  local_countable (component_zf m hd) (component_sub _ _)
    (fun p => old (fun n => (p n).val) (fun n => (p n).property)) (component_sets m hd)

theorem filter_trace (m : ModelsZF M) (hd : γ.toZFSet ∈ M)
    (old : ∀ x : ℕ → Z, (∀ n, x n ∈ sets M γ.toZFSet) →
      seqZ x ∈ M → seqZ x ∈ component M γ.toZFSet) :
    filter M γ.toZFSet ∩ component M γ.toZFSet ∈ component M γ.toZFSet := by
  let V := component M γ.toZFSet
  let P := CountableIn M (sets M γ.toZFSet)
  have d := component_zf m hd
  have h : P ∈ V := by
    unfold P
    rw [countable_equal m hd old]
    exact countable_in d (component_sets m hd)
  have eq : filter M γ.toZFSet ∩ V = (P.powerset ∩ V) ∩ filter M γ.toZFSet := by
    ext A
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun ⟨k,t⟩ => ⟨⟨mem_powerset.mpr (mem_filter.mp k).1.1,t⟩,k⟩,
      fun ⟨⟨_,t⟩,k⟩ => ⟨k,t⟩⟩
  rw [eq]
  exact component_filter m hd (d.power _ h)

theorem filter_trace_of_comparison (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ) (h : CanonicalAt s N)
    (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ) :
    filter M γ.toZFSet ∩ component M γ.toZFSet ∈ component M γ.toZFSet :=
  filter_trace m.1 card.1 (fun _ => sequence_of_comparison m cnt unb sc h card big)

end
end UniversalDet.Foundations.Berkeley
