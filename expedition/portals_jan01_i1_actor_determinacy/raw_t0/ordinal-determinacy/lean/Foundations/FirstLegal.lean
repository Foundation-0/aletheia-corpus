import Foundations.DecodeSchedule

/-! The least-index argument of Neeman 6.4–6.6. Legality can vary
with the full play. The requests are in the ground even when this
play, the selected indices and their legality predicate are new. -/
namespace UniversalDet.Foundations.Schedule
noncomputable section
open ZFSet Search.Code
variable {M X : Z} {u : Play (Letter X)} {e : ℕ → ℕ} {L : ℕ → Letter X → Prop}

theorem crossing (inj : Function.Injective e) (k b : ℕ)
    (h : ∀ i ≤ k, e i < b) : ∃ n ≥ k, e n < b ∧ b ≤ e (n+1) := by
  classical
  have ex : ∃ j, b ≤ e j := by
    by_contra! hz
    let f : ℕ → Fin b := fun j => ⟨e j,hz j⟩
    have hf : Function.Injective f := fun _ _ w => inj (congrArg Fin.val w)
    have : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ
  have le := Nat.find_spec ex
  have gt : k < Nat.find ex := lt_of_not_ge fun r => (h _ r).not_ge le
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  refine ⟨n,by omega,?_,by rw [hn] at le; exact le⟩
  exact lt_of_not_ge (Nat.find_min ex (show n < Nat.find ex by omega))

theorem bound_indices (e : ℕ → ℕ) (k : ℕ) : ∃ b, ∀ i ≤ k, e i ≤ b := by
  induction k with
  | zero => exact ⟨e 0,fun i h => by rw [Nat.eq_zero_of_le_zero h]⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (e (k+1)),?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact le_max_right _ _
    · exact le_trans (h i (Nat.lt_succ_iff.mp lt)) (le_max_left _ _)

/-- A response which is legal whenever the preceding choice occurred
in its history must itself be selected at a subsequent round. -/
theorem selected (real : Realizes M u) (inj : Function.Injective e)
    (least : ∀ n i, L n (u i) → e n ≤ i) (k : ℕ)
    {R : Z} (hr : R ∈ M) (r : Responds X R)
    (legal : ∀ n ≥ k, ∀ l : List (Letter X), ∀ a : Letter X,
      pair (posZ l) a.val ∈ R → u (e n) ∈ l → L (n+1) a) :
    ∃ n > k, ∃ l : List (Letter X), pair (posZ l) (u (e n)).val ∈ R := by
  obtain ⟨b,bnd⟩ := bound_indices e k
  obtain ⟨i,gt,hit⟩ := real R hr r b
  obtain ⟨n,le,prev,hi⟩ := crossing inj k i (fun t h => lt_of_le_of_lt (bnd _ h) gt)
  have mem : u (e n) ∈ prefixAt u i := by
    rw [prefixAt,List.mem_ofFn]
    exact ⟨⟨e n,prev⟩,rfl⟩
  have eq := le_antisymm (least _ _ (legal n le _ _ hit mem)) hi
  exact ⟨n+1,by omega,prefixAt u i,by rw [eq]; exact hit⟩

/-- Uniform descent obstruction, with branch length i, selected round n
and ordinal of realization α kept separate. The next ordinal and the
request may depend on the full branch. -/
theorem descent (real : Realizes M u) (inj : Function.Injective e)
    (least : ∀ n i, L n (u i) → e n ≤ i) (Q : ℕ → ℕ → Ord → Prop)
    {α : Ord} (start : Q 0 0 α)
    (next : ∀ i k β, Q i k β → ∃ γ < β, ∃ R ∈ M, Responds X R ∧
      (∀ n ≥ k, ∀ l : List (Letter X), ∀ a : Letter X,
        pair (posZ l) a.val ∈ R → u (e n) ∈ l → L (n+1) a) ∧
      (∀ n > k, ∀ l : List (Letter X), pair (posZ l) (u (e n)).val ∈ R → Q (i+1) n γ)) :
    False := by
  suffices ∀ β i k, Q i k β → False from this α 0 0 start
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro i k h
    obtain ⟨γ,lt,R,hr,r,legal,go⟩ := next i k β h
    obtain ⟨n,gt,l,hit⟩ := selected real inj least k hr r legal
    exact ih γ lt (i+1) n (go n gt l hit)

end
end UniversalDet.Foundations.Schedule
