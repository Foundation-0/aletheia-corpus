import Foundations.ClosingRule

/-! The union of the first ω entries is an internal limit ordinal
closed under the specified witness bounds. -/
namespace UniversalDet.Foundations.Closing
noncomputable section
open ZFSet Recurrence Search.Code Search.Code.Listing Iteration
variable {M X F H x y : Z} {α : Ord} {R : Rule}

theorem gather (m : ModelsZF M) (hh : H ∈ M) :
    ∃ U ∈ M, ∀ x, x ∈ U ↔ ∃ i ∈ omegaZ, ∃ y ∈ M, pair i y ∈ H ∧ x ∈ y := by
  have c : Expressible (fun W (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), ∃ y ∈ W, pair i y ∈ v (some 1) ∧ v none ∈ y) := by firstOrder
  have hd := m.union _ (m.union _ (m.union _ hh))
  refine ⟨_,c.sep m hd ![omegaZ,H] (by intro i; fin_cases i; exact m.omega_mem; exact hh),?_⟩
  intro x
  refine ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨?_,h⟩⟩
  obtain ⟨i,_,y,_,e,t⟩ := h
  exact mem_sUnion_of_mem t (mem_sUnion_of_mem
    (mem_pair.mpr (.inr rfl) : y ∈ ({i,y} : Z)) (mem_sUnion_of_mem (by simp [pair]) e))

theorem point (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (hi : α.toZFSet ∈ M)
    (c : Code R) (tot : Total R M X F) (dn : Down R M X F) :
    ∃ δ > α, δ.toZFSet ∈ M ∧ Order.IsSuccLimit δ ∧
      ∀ β < δ, ∃ γ < δ, R M X F β.toZFSet γ.toZFSet := by
  have hz := m.ordered (m.ordered hx hf) hi
  obtain ⟨H,hh,h⟩ := exists_history (code c) m (z := input X F α) hz
    (isOrdinal_toZFSet Ordinal.omega0) m.omega_mem
  have good {i y : Z} (e : pair i y ∈ H) : y.IsOrdinal ∧ α.toZFSet ∈ y ∧
      ∀ k ∈ i, ∀ x ∈ M, pair k x ∈ H → x.IsOrdinal → x ∈ y ∧ R M X F x y := by
    have hm := m.trans _ m.omega_mem (h.entry_dom e)
    have g := h.step_of_unique e (advance m hx hf hi tot dn (take_mem m hm hh))
    obtain ⟨o,_,_,_,_,_,_,_,_,p,q,l,u⟩ := g.1
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact ⟨ordinal_iff.mp o,l,fun k a x b d t => u k a x b
      (take_pair.mpr ⟨d,a⟩) (ordinal_iff.mpr t)⟩
  obtain ⟨U,hu,u⟩ := gather m hh
  have o : U.IsOrdinal := by
    apply ordinal_iff.mp
    intro i k j l
    obtain ⟨_,hn,y,hy,e,r⟩ := (u _).mp k
    have t := (good e).1
    exact ⟨(u _).mpr ⟨_,hn,_,hy,e,t.isTransitive _ r l⟩,
      fun _ a => (t.mem r).isTransitive _ l a⟩
  have step {i y : Z} (a : i ∈ omegaZ) (e : pair i y ∈ H) :
      y ∈ U ∧ ∃ z, pair (insert i i) z ∈ H ∧ R M X F y z := by
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    have sn := natZ_in_omega (n+1)
    rw [natZ_step] at sn
    obtain ⟨z,hz,k⟩ := h.entry m sn
    obtain ⟨l,t⟩ := (good k).2.2 _ (mem_insert _ _) _ (h.entry_in m e) e (good e).1
    exact ⟨(u _).mpr ⟨_,sn,_,hz,k,l⟩,_,k,t⟩
  have high : α < U.rank := by
    apply Ordinal.toZFSet_mem_toZFSet_iff.mp
    rw [o.toZFSet_rank_eq]
    obtain ⟨_,hy,e⟩ := h.entry m (natZ_in_omega 0)
    exact (u _).mpr ⟨_,natZ_in_omega 0,_,hy,e,(good e).2.1⟩
  have next : ∀ β < U.rank, ∃ γ < U.rank, β < γ ∧ R M X F β.toZFSet γ.toZFSet := by
    intro β l
    have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
    rw [o.toZFSet_rank_eq] at k
    obtain ⟨_,hn,y,_,e,r⟩ := (u _).mp k
    obtain ⟨_,z,g,t⟩ := step hn e
    have zz := (step (h.entry_dom g) g).1
    have zy := (good g).2.2 _ (mem_insert _ _) _ (h.entry_in m e) e (good e).1
    have b := (rank_lt_of_mem r)
    rw [Ordinal.rank_toZFSet] at b
    rw [← (good e).1.toZFSet_rank_eq,← (good g).1.toZFSet_rank_eq] at t
    exact ⟨_,rank_lt_of_mem zz,b.trans (rank_lt_of_mem zy.1),dn b.le t⟩
  refine ⟨_,high,m.rankOrdinal hu,?_,fun β l => ?_⟩
  · refine ⟨?_,?_⟩
    · exact fun i => (not_le_of_gt high) (i high.le)
    intro β l
    obtain ⟨γ,k,t,_⟩ := next β l.1
    exact l.2 t k
  obtain ⟨γ,k,_,t⟩ := next β l
  exact ⟨γ,k,t⟩

end
end UniversalDet.Foundations.Closing
