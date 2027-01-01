import Foundations.JoinRead

/-! Countable joins on the canonical alphabet, computed inside a
single section at any infinite initial ordinal of the ambient model. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Join Iteration
variable {M : Z} {δ γ : Ord} {s : OrdinaryTower M δ} {v : ℕ → Z}

theorem sequence (m : ModelsZFC M) (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ)
    (s : OrdinaryTower M δ) (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a)
    (crit : ∀ a, OrdSet M a → (GHCode.Canonical M a ↔ Fixed s a))
    (hv : ∀ n, v n ∈ sets M γ.toZFSet) (hp : seqZ v ∈ M) :
    seqZ v ∈ component M γ.toZFSet := by
  let K := γ.toZFSet
  let V := component M K
  have d := component_zf m.1 card.1
  have vk := component_ordinal m.1 card.1 card.1
  have sub : V ⊆ M := component_sub _ _
  have small : CardinalIn V γ :=
    ⟨vk,fun β l ⟨f,hf,t⟩ => card.2 _ l ⟨_,sub hf,t⟩⟩
  obtain ⟨D,hd,o,u,F,hf,w,c⟩ := Join.enumerate d small big
  have fk := ord _ card.1 (isOrdinal_toZFSet _)
  have fd := ord _ (sub hd) o
  have ff := Join.fixed m card.1 (sub hd) o (sub hf) (w.up sub) fk fd
  have fp : Fixed s (seqZ v) := by
    intro i j
    rw [seq_image m.1 _ (sets_in m.1 card.1) hv hp,seq_image m.1 _ (sets_in m.1 card.1) hv hp]
    apply congrArg seqZ
    funext n
    obtain ⟨⟨l,h⟩,k⟩ := mem_sets.mp (hv n)
    exact (crit _ ⟨h,fun _ z => (isOrdinal_toZFSet γ).mem (l z)⟩).mp k i j
  let T := pack M K D F (seqZ v)
  have tm : T ∈ M := pack_mem m.1 card.1 (sub hd) (sub hf) hp
  have tk : T ⊆ K := fun _ h => u (mem_sep.mp h).1
  have tc : T ∈ sets M K := mem_sets.mpr ⟨⟨tk,tm⟩,
    (crit _ ⟨tm,fun _ z => (isOrdinal_toZFSet γ).mem (tk z)⟩).mpr
      (pack_fixed m.1 card.1 (sub hd) (sub hf) hp fk fd ff fp)⟩
  have hC := component_sets m.1 card.1
  exact decode d vk hf hC (d.trans _ hC tc) (fun _ h => (mem_sets.mp h).1.1) hv
    (fun n _ h => read_pack m.1 (sub hf) hp (Limit.Packing.sub big) (isFunc_unique w.1) c n h)

theorem sequence_of_comparison (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ) (h : CanonicalAt s N)
    (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ)
    (hv : ∀ n, v n ∈ sets M γ.toZFSet) (hp : seqZ v ∈ M) :
    seqZ v ∈ component M γ.toZFSet := by
  refine sequence m card big s (fun _ k o => ordinal_fixed m.1 h k o) ?_ hv hp
  intro a ha
  rw [← ordinal_set_iff m cnt unb sc h ha]
  exact ⟨fun k => h.fixed _ ⟨k,ha.2⟩,detects m cnt unb sc s h.reps _ ha⟩

end
end UniversalDet.Foundations.Berkeley
