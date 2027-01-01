import Standard.Ranks

namespace UniversalDet.Standard
noncomputable section
open ZFSet Limit Order
variable {Ω : Cardinal.{0}} {a b η : Ord} {S : Z → Prop} {F : Ord → Ord}

structure Space (Ω : Cardinal.{0}) (F : Ord → Ord) (a b η : Ord) : Prop where
  index : a < b
  high : Ordinal.omega0 < b
  closed : ∀ i < b, F i < b
  room : b < η
  lim : IsSuccLimit η
  top : η < Ω.ord

theorem space (hΩ : Ω.IsInaccessible) (aΩ : a < Ω.ord)
    (small : ∀ i < Ω.ord, F i < Ω.ord) : ∃ b η, Space Ω F a b η := by
  have w : Ordinal.omega0 < Ω.ord := by
    rw [← Cardinal.ord_aleph0,Cardinal.ord_lt_ord]
    exact hΩ.aleph0_lt
  let step (k : Ord) := ⨆ i : Set.Iio (k + 1), F i.val + 1
  let seq : ℕ → Ord := Nat.rec (max a Ordinal.omega0) (fun _ k => step k)
  have lt (n : ℕ) : seq n < Ω.ord := by
    induction n with
    | zero => exact max_lt aΩ w
    | succ n ih =>
      exact sup_small hΩ (stages_small hΩ ih) (f := fun i => F i.val)
        (fun i => small _ ((le_of_lt_succ i.property).trans_lt ih))
  let b := ⨆ n, seq n + 1
  have all (n : ℕ) : seq n < b := Ordinal.lt_iSup_add_one seq n
  have init : max a Ordinal.omega0 < b := all 0
  obtain ⟨η,top,room,lim⟩ := limit_above hΩ (countable_sup_small hΩ lt)
  obtain ⟨lo,hi⟩ := max_lt_iff.mp init
  refine ⟨b,η,lo,hi,?_,room,lim,top⟩
  intro i ib
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_add_one_iff.mp ib
  exact (Ordinal.lt_iSup_add_one (fun t : Set.Iio (seq n+1) => F t.val)
    ⟨i,lt_succ_of_le h⟩).trans (all (n+1))

theorem actual_mem (lim : IsSuccLimit η) {i : Ord} (h : i < η) :
    (actual (vonNeumann i) S).code ∈ vonNeumann η := by
  have d : vonNeumann i ∈ vonNeumann η := mem_vonNeumann.mpr ((rank_vonNeumann _).trans_lt h)
  simp only [actual,Model.code]
  exact full_pair lim d (full_pair lim (mem_vonNeumann_of_subset sep_subset
    (mem_vonNeumann.mpr (Iteration.rank_prod_lt lim (mem_vonNeumann.mp d)
      (mem_vonNeumann.mp d)))) (mem_vonNeumann_of_subset sep_subset d))

def stream (f : ℕ → Ord) := seqZ fun n => (f n).toZFSet

theorem stream_mem (l : IsSuccLimit η) (w : Ordinal.omega0 < b)
    (h : b < η) {f : ℕ → Ord} (hf : ∀ n, f n < b) :
    stream f ∈ vonNeumann η := by
  have hd : b.toZFSet ∈ vonNeumann η := mem_vonNeumann.mpr ((Ordinal.rank_toZFSet _).trans_lt h)
  apply mem_vonNeumann_of_subset (y := prod b.toZFSet b.toZFSet) _
    (mem_vonNeumann.mpr (Iteration.rank_prod_lt l (mem_vonNeumann.mp hd) (mem_vonNeumann.mp hd)))
  intro z hz
  obtain ⟨n,rfl⟩ := mem_range.mp hz
  exact pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 n).trans w),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (hf n)⟩

end
end UniversalDet.Standard
