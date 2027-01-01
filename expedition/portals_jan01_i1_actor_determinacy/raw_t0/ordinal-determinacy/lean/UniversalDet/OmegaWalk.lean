import UniversalDet.OmegaBasic

/-!
# Supremum of an internal increasing walk

Regularity is applied to the actual graph supplied by dependent
choice in W. In particular this argument does not presuppose that
the ordinal is uncountable from outside W.
-/
namespace UniversalDet.Omega
noncomputable section
open ZFSet Order
variable {W R : Z} {κ β : Ord}

theorem walk (m : ModelsZFC W) (b : Big W κ) (hR : R ∈ W)
    (total : ∀ x ∈ κ.toZFSet, ∃ y ∈ κ.toZFSet, pair x y ∈ R)
    (inc : ∀ x ∈ κ.toZFSet, ∀ y ∈ κ.toZFSet, pair x y ∈ R → x ∈ y) (hl : β < κ) :
    ∃ α < κ, β < α ∧ CofOmega W α ∧ ∀ x ∈ α.toZFSet,
      ∃ y ∈ α.toZFSet, ∃ z ∈ α.toZFSet, x ∈ y ∧ pair y z ∈ R := by
  obtain ⟨f,hf,first,step⟩ := Forcing.dc_zfc m _ b.card.1 _ hR total
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hl⟩
  choose a _ eq using fun n => Ordinal.mem_toZFSet_iff.mp (f n).property
  have lt (n : ℕ) : a n < a (n+1) := by
    have e := inc _ (f n).property _ (f (n+1)).property (step n)
    rw [← eq,← eq] at e
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp e
  let α := ⨆ n, a n + 1
  have low (n : ℕ) : a n < α := Ordinal.lt_iSup_add_one a n
  have high (x : Ord) (h : x < α) : ∃ n, x < a n := by
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_add_one_iff.mp h
    exact ⟨n+1, hn.trans_lt (lt n)⟩
  obtain ⟨d,hd,bound⟩ := b.reg _ b.uncountable _ hf (play_isFunc f)
  have below : α ≤ d := by
    by_contra! bad
    obtain ⟨n,hn⟩ := high d bad
    have h := bound _ (natZ_in_omega n) (f n).val ((seqZ_apply _ _ _).mpr rfl)
    rw [← eq] at h
    exact ZFSet.mem_irrefl _ (h (Ordinal.toZFSet_mem_toZFSet_iff.mpr hn))
  have start : a 0 = β := Ordinal.toZFSet_injective ((eq 0).trans (congrArg Subtype.val first))
  have hβ : β < α := start ▸ low 0
  have inside (n : ℕ) : (f n).val ∈ α.toZFSet := by
    rw [← eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (low n)
  have cofinal (x : Z) (hx : x ∈ α.toZFSet) : ∃ n, x ∈ (f n).val := by
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n,hn⟩ := high i hi
    refine ⟨n,?_⟩
    rw [← eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hn
  refine ⟨α,below.trans_lt hd,hβ,⟨?_,playZ f,hf,?_,?_⟩,?_⟩
  · rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨(bot_le.trans_lt hβ).ne',?_⟩
    intro i hi
    obtain ⟨n,hn⟩ := high _ hi
    exact ⟨_,hn,low n⟩
  · exact play_isFunc (X := α.toZFSet) fun n => ⟨_,inside n⟩
  · intro x hx
    obtain ⟨n,hn⟩ := cofinal x hx
    exact ⟨_,natZ_in_omega n,_,inside n,(seqZ_apply _ _ _).mpr rfl,hn⟩
  · intro x hx
    obtain ⟨n,hn⟩ := cofinal x hx
    exact ⟨_,inside n,_,inside (n+1),hn,step n⟩

end
end UniversalDet.Omega
