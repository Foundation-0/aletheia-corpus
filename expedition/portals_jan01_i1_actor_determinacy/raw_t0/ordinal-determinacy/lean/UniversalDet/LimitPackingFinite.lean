import UniversalDet.LimitPackingOps

/-!
# Finite rectangles and infinite initial ordinals in a ZF model
-/
namespace UniversalDet.Limit.Packing
noncomputable section
open ZFSet Order Iteration Search.Code.Collapse
variable {M K W O x y z : Z} {α γ : Ord}

theorem finite_square (m : ModelsZF M) (h : α < Ordinal.omega0) :
    ∃ b < Ordinal.omega0, Lists M b.toZFSet (prod α.toZFSet α.toZFSet) := by
  obtain ⟨n,e⟩ := omegaZ_cases (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  rw [← e]
  have fin : finite (prod (natZ n) (natZ n)) := by
    let l := (List.range n).map natZ
    have mem (x : Z) : x ∈ l ↔ x ∈ natZ n := by
      simp only [l,List.mem_map,List.mem_range]
      exact ⟨by rintro ⟨_,h,rfl⟩; exact natZ_lt.mpr h,natZ_cases⟩
    refine ⟨l.flatMap (fun i => l.map (pair i)),?_⟩
    intro p
    simp only [List.mem_flatMap,List.mem_map,mem,mem_prod]
    exact ⟨by rintro ⟨a,ha,b,hb,rfl⟩; exact ⟨a,ha,b,hb,rfl⟩,
      by rintro ⟨a,ha,b,hb,rfl⟩; exact ⟨a,ha,b,hb,rfl⟩⟩
  have hn := natZ_mem m n
  obtain ⟨b,hb,f,hf,fn,c⟩ := (finite_iff m (m.product hn hn)).mpr fin
  obtain ⟨r,hr,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  exact ⟨r,hr,f,hf,isFunc_unique fn,c⟩

def Shift (K W O x y : Z) : Prop :=
  (x ∈ W → (x = O ∧ y = K) ∨ (y ∈ x ∧ ∀ z ∈ x, z ∈ y ∨ z = y)) ∧
  (x ∉ W → x = y)

theorem shift_unique (h : Shift K W ∅ x y) (q : Shift K W ∅ x z) : y = z := by
  by_cases e : x ∈ W
  · rcases h.1 e with ⟨rfl,rfl⟩|⟨a,b⟩
    · exact ((q.1 e).resolve_right (fun t => notMem_empty _ t.1)).2.symm
    · rcases q.1 e with ⟨t,_⟩|⟨c,d⟩
      · subst x
        exact (notMem_empty _ a).elim
      exact (d _ a).resolve_left (fun k => (b _ c).elim (fun l => ZFSet.mem_asymm k l)
        (fun l => ZFSet.mem_irrefl z (l ▸ k)))
  · exact (h.2 e).symm.trans (q.2 e)

theorem shift (m : ModelsZF M) (hk : α.toZFSet ∈ M) (h : Ordinal.omega0 ≤ α) :
    Lists M α.toZFSet (α+1).toZFSet := by
  let A := α.toZFSet
  let f := filterPairs (prod A (insert A A)) (Shift A omegaZ ∅)
  have hm : f ∈ M := by
    let k := fun j : Fin 3 => some (some (some j))
    have c : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      Shift (v (k 0)) (v (k 1)) (v (k 2)) (v (some none)) (v none)) := by
      unfold Shift
      firstOrder
    obtain ⟨p,hp⟩ := c
    have bound := m.product hk (m.adjoin hk hk)
    have hv : InModel M ![A,omegaZ,∅] := by
      intro n; fin_cases n; exact hk; exact m.omega_mem; exact m.empty
    apply m.filter bound _ _ hv p
    intro x a y b z d
    exact hp M m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![A,omegaZ,∅])))
      (((hv.cons (m.trans _ bound d)).cons a).cons b)
  rw [Ordinal.toZFSet_add_one]
  refine ⟨f,hm,fun {_ _ _} a b => shift_unique (pair_filterPairs.mp a).2
    (pair_filterPairs.mp b).2,?_⟩
  intro y hy
  have small : omegaZ ⊆ A := sub h
  rcases mem_insert_iff.mp hy with rfl|ha
  · have hz : (∅ : Z) ∈ omegaZ := by simpa [natZ] using natZ_in_omega 0
    exact ⟨_,small hz,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨small hz,hy⟩,
      fun _ => .inl ⟨rfl,rfl⟩,fun t => (t hz).elim⟩⟩
  by_cases e : y ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases e
    have hw := natZ_in_omega (n+1)
    refine ⟨_,small hw,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨small hw,hy⟩,
      fun _ => .inr ⟨natZ_lt.mpr (Nat.lt_succ_self _),?_⟩,fun t => (t hw).elim⟩⟩
    intro z hz
    rw [natZ_step] at hz
    exact (mem_insert_iff.mp hz).symm
  · exact ⟨y,ha,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ha,hy⟩,
      fun a => (e a).elim,fun _ => rfl⟩⟩

theorem limit (m : ModelsZF M) (card : CardinalIn M γ) (h : Ordinal.omega0 ≤ γ) :
    IsSuccLimit γ := by
  rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨(Ordinal.omega0_pos.trans_le h).ne',?_⟩
  intro i hi
  refine ⟨i+1,lt_succ _,(succ_le_of_lt hi).lt_of_ne ?_⟩
  intro eq
  have w : Ordinal.omega0 ≤ i := by
    by_contra! l
    exact (Ordinal.isSuccLimit_omega0.succ_lt l).not_ge (h.trans_eq eq.symm)
  apply Lists.contra _ m card hi
  rw [← eq]
  exact shift m (low m card.1 hi) w

end
end UniversalDet.Limit.Packing
