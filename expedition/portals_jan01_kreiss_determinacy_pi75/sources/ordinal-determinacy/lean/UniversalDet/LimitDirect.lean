import UniversalDet.LimitHeight
import UniversalDet.SearchListing
import UniversalDet.IterationGround

/-!
# The internal direct-limit condition, including small-rank bounds

The code quantifies over ordinary function graphs in the model.
A cofinal sequence in a larger universe does not affect this test.
-/
namespace UniversalDet.Iteration
noncomputable section
open ZFSet Limit
variable {M N K : Z} {δ : Ord} {α : Type} {j : Z → Z} {P : Z → Prop}

def DirectTest (M K : Z) :=
  Search.Code.Listing.OrdinalTest K ∧ NoLast K ∧
    ∀ i ∈ K, ∃ X ∈ M, Hierarchy.Value M i X ∧
      ∀ f ∈ M, IsFunc X K f →
        ∃ a ∈ K, ∀ x ∈ X, ∀ b ∈ K, pair x b ∈ f → b ∈ a ∨ b = a

theorem direct_code (i : α) : Expressible (fun W v => DirectTest W (v i)) := by
  unfold DirectTest Search.Code.Listing.OrdinalTest NoLast
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.bound
  apply Expressible.conj
  · apply Hierarchy.code_value
  · firstOrder

theorem direct_iff (m : ModelsZF M) (hd : δ.toZFSet ∈ M) :
    DirectTest M δ.toZFSet ↔ Direct M δ := by
  rw [DirectTest,Search.Code.Listing.ordinal_iff,and_iff_right (isOrdinal_toZFSet _),
    noLast_iff]
  have hr (i : Ord) (h : i < δ) : i.toZFSet ∈ M :=
    m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  constructor
  · rintro ⟨lim,k⟩
    refine ⟨lim,hd,?_,?_⟩
    · intro i hi
      rw [cut_eq_rankIn]
      exact m.rank_mem (hr _ hi)
    intro i hi f hf fn
    rw [cut_eq_rankIn] at fn ⊢
    obtain ⟨X,hX,hv,w⟩ := k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
    obtain rfl := Hierarchy.value_eq m.trans hX hv
    obtain ⟨a,ha,h⟩ := w _ hf fn
    obtain ⟨γ,hγ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    refine ⟨γ,hγ,?_⟩
    intro x hx b hb
    rcases h _ hx _ (pair_mem_prod.mp (fn.1 hb)).2 hb with lt|eq
    · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp lt).le
    · exact (Ordinal.toZFSet_injective eq).le
  · intro d
    refine ⟨d.limit,?_⟩
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
    have val := Hierarchy.built m (hr i hi)
    refine ⟨_,val.1,val.2,?_⟩
    intro f hf fn
    have k := d.noCofinal i hi f hf
    rw [cut_eq_rankIn] at k
    obtain ⟨a,ha,w⟩ := k fn
    refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,?_⟩
    intro x hx b hb e
    obtain ⟨β,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    rcases (w x hx β e).lt_or_eq with lt|eq
    · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    · exact .inr (congrArg Ordinal.toZFSet eq)

theorem direct_set_iff (m : ModelsZF M) (hk : K ∈ M) :
    DirectTest M K ↔ ∃ i : Ord, K = i.toZFSet ∧ Direct M i := by
  constructor
  · intro h
    have eq := (Search.Code.Listing.ordinal_iff.mp h.1).toZFSet_rank_eq
    exact ⟨K.rank,eq.symm,(direct_iff m (eq.symm ▸ hk)).mp (eq.symm ▸ h)⟩
  · rintro ⟨i,rfl,d⟩
    exact (direct_iff m hk).mpr d

theorem direct_map (e : Elementary P M N j) (m : ModelsZF M) (n : ModelsZF N)
    (hd : δ.toZFSet ∈ M) : Direct M δ ↔ Direct N (up j δ) := by
  have h : DirectTest M δ.toZFSet ↔ DirectTest N (j δ.toZFSet) :=
    (direct_code (0 : Fin 1)).transfer e m.trans n.trans (fun _ => _) (fun _ => hd)
  have eq : j δ.toZFSet = (up j δ).toZFSet :=
    (maps_ordinal e m.trans n.trans hd (isOrdinal_toZFSet δ)).toZFSet_rank_eq.symm
  rw [eq,direct_iff m hd,direct_iff n (eq ▸ e.maps hd)] at h
  exact h

end
end UniversalDet.Iteration
