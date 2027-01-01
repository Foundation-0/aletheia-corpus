import UniversalDet.LimitNext
import UniversalDet.LimitOmega
import UniversalDet.ColumnSize

/-!
# The row bound at the base and at limits

Regularity is boundedness of internal ordinal functions, not
regularity in the exterior universe. At an irregular limit use the
first ordinal not enumerated by the old bound. The singular case uses
full-history choice at the old bound, obtained from the shorter cases.
-/
namespace UniversalDet.Rows
noncomputable section
open ZFSet Iteration Limit.Packing
variable {M : Z} {σ γ δ : Ord}

structure Level (M : Z) (γ : Ord) : Prop where
  infinite : Ordinal.omega0 < γ
  cardinal : CardinalIn M γ
  regular : RegularBound M γ
  dc : ∀ α < γ, HistoryDC M α

theorem Level.ready (h : Level M γ) (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    (lt : γ < δ) : Columns.Ready M γ δ :=
  ⟨⟨m,h.cardinal.1,hd⟩,h.infinite,lt,h.cardinal.limit m h.infinite.le,h.cardinal,
    h.regular,packs m h.cardinal h.infinite.le,h.dc⟩

theorem cardinal (hs : σ.toZFSet ∈ M) (lim : Order.IsSuccLimit σ)
    (reg : RegularBound M σ) : CardinalIn M σ := by
  refine ⟨hs,?_⟩
  intro a ha
  rintro ⟨f,hf,fn,c⟩
  obtain ⟨b,hb,k⟩ := reg a ha f hf fn
  obtain ⟨j,hj,p⟩ := c _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lim.succ_lt hb))
  exact ZFSet.mem_irrefl _ (k j hj _ p (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ b)))

theorem after (m : ModelsZF M) (hs : σ.toZFSet ∈ M) (big : Ordinal.omega0 ≤ σ)
    (dc : HistoryDC M σ) (n : Next M σ γ) : Level M γ :=
  ⟨big.trans_lt (n.above m hs),n.initial m hs,n.regular m hs big dc,n.shorter m hs dc⟩

theorem base (m : ModelsZF M) (dc : Forcing.DC M) :
    ∃ γ, Next M Ordinal.omega0 γ ∧ Level M γ := by
  obtain ⟨γ,n⟩ := next_exists m m.omega_mem
  exact ⟨γ,n,after m m.omega_mem le_rfl (Limit.Runs.omega_dc m dc) n⟩

def AtLimit (M : Z) (σ γ : Ord) : Prop :=
  (RegularBound M σ ∧ γ = σ) ∨ (¬ RegularBound M σ ∧ Next M σ γ)

theorem next_unique (h : Next M σ γ) (k : Next M σ δ) : γ = δ := by
  rcases lt_trichotomy γ δ with lt|eq|lt
  · exact (h.large (k.small γ lt)).elim
  · exact eq
  · exact (k.large (h.small δ lt)).elim

theorem AtLimit.unique (h : AtLimit M σ γ) (k : AtLimit M σ δ) : γ = δ := by
  rcases h with ⟨a,e⟩ | ⟨a,e⟩ <;> rcases k with ⟨b,f⟩ | ⟨b,f⟩
  · exact e.trans f.symm
  · exact (b a).elim
  · exact (a b).elim
  · exact next_unique e f

theorem AtLimit.upper (h : AtLimit M σ γ) (m : ModelsZF M)
    (hs : σ.toZFSet ∈ M) : σ ≤ γ :=
  h.elim (fun a => a.2.symm.le) (fun a => (a.2.above m hs).le)

theorem AtLimit.level (h : AtLimit M σ γ) (m : ModelsZF M) (hs : σ.toZFSet ∈ M)
    (big : Ordinal.omega0 < σ) (lim : Order.IsSuccLimit σ)
    (dc : ∀ a < σ, HistoryDC M a) : Level M γ := by
  rcases h with ⟨reg,rfl⟩ | ⟨sing,n⟩
  · exact ⟨big,cardinal hs lim reg,reg,dc⟩
  · exact after m hs big.le (singular_dc m hs dc sing) n

theorem limit (m : ModelsZF M) (hs : σ.toZFSet ∈ M)
    (big : Ordinal.omega0 < σ) (lim : Order.IsSuccLimit σ)
    (dc : ∀ a < σ, HistoryDC M a) :
    ∃ γ, AtLimit M σ γ ∧ σ ≤ γ ∧ Level M γ := by
  have ex : ∃ γ, AtLimit M σ γ := by
    by_cases reg : RegularBound M σ
    · exact ⟨σ,.inl ⟨reg,rfl⟩⟩
    obtain ⟨γ,n⟩ := next_exists m hs
    exact ⟨γ,.inr ⟨reg,n⟩⟩
  obtain ⟨γ,h⟩ := ex
  exact ⟨γ,h,h.upper m hs,h.level m hs big lim dc⟩

end
end UniversalDet.Rows
