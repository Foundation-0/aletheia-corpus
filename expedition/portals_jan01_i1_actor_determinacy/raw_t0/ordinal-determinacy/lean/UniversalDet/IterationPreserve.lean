import UniversalDet.IterationHistoryRead

/-! Full-history dependent choice survives an ordinal-closed set
forcing at the same length. This needs only the given ordinal instance
of choice in the ground and closure through that length. -/
namespace UniversalDet.Iteration
open ZFSet Forcing
noncomputable section
variable {M P R G X B : Z} {τ : Ord}

theorem history_names (b : Base M P R) (gen : Generic M P R G) (hx : X ∈ extension M G) :
    ∃ A ∈ M, A.Nonempty ∧ graphOn A (val G) ∈ extension M G ∧
      ∀ x ∈ X, ∃ a ∈ A, val G a = x := by
  obtain ⟨z,hz,rfl⟩ := (eval_extension M G _).mp hx
  let β := ({z,z} : Z).rank
  let A := rankIn M β
  have hβ := b.model.rankOrdinal (b.model.pair _ hz _ hz)
  have hA := b.model.rank_mem hβ
  have lt : z.rank < β := rank_lt_of_mem (show z ∈ ({z,z} : Z) from mem_pair.mpr (.inl rfl))
  refine ⟨A,hA,⟨z,rankIn_iff.mpr ⟨hz,lt⟩⟩,?_,?_⟩
  · have w := b.zf gen
    have image := w.rank_mem (b.ground gen hβ)
    apply valuation_graph w (rankIn_trans b.model.trans β) (rankIn_trans w.trans β)
      (b.ground gen hA) image (b.generic_mem gen)
    intro a ha
    obtain ⟨hm,h⟩ := rankIn_iff.mp ha
    exact rankIn_iff.mpr ⟨(eval_extension M G _).mpr ⟨a,hm,rfl⟩,(val_rank G a).trans_lt h⟩
  · intro x h
    obtain ⟨a,ha,_,_,k,e⟩ := (mem_val_ground b.model.trans hz).mp h
    exact ⟨a,rankIn_iff.mpr ⟨ha,(first_lower k).trans lt⟩,e⟩

theorem preserve_history (b : Base M P R) (gen : Generic M P R G)
    (hi : τ.toZFSet ∈ M) (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) :
    HistoryDC (extension M G) τ := by
  intro X hx L hl total
  obtain ⟨A,ha,ne,hk,cover⟩ := history_names b gen hx
  obtain ⟨F,hf,f,plan⟩ := History.planned b gen hi dc closed ha ne hk hx hl
  exact History.answer_run (b.zf gen) (b.ground gen hi) (isOrdinal_toZFSet τ).isTransitive
    hk hx cover total (b.ground gen hf) f plan

theorem extension_factor (b : Base M P R) (gen : Generic M P R G) (hb : B ∈ M)
    (ne : (G ∩ B).Nonempty) :
    extension (extension M (G ∩ B)) G = extension M G := by
  have w := b.zf gen
  have sub := b.ground gen
  have hg := b.generic_mem gen
  have hm := evaluations_subset (eval_extension M (G ∩ B)) w sub (w.intersection hg (sub hb))
  have lhs := evaluations_subset (eval_extension (extension M (G ∩ B)) G) w hm hg
  obtain ⟨p,hp⟩ := ne
  have low := ground_in b.model (eval_extension M (G ∩ B)) hp (b.point (gen.cond _ (mem_inter.mp hp).1))
  apply ZFSet.ext
  intro x
  refine ⟨fun h => lhs h,?_⟩
  intro h
  obtain ⟨z,hz,e⟩ := (eval_extension M G x).mp h
  exact (eval_extension _ _ _).mpr ⟨z,low hz,e⟩

end
end UniversalDet.Iteration
