import Erdos1183.TerminalTariffTrip
import Erdos1183.TreeChecks

/-! An abstract list of exceptional starts suffices for paired
remote rows. The first row is already injective at the fair key. -/
namespace Erdos1183.Terminal.Run.Tariff
open Finset Growth Giant Erdos1183.Tree Erdos1183.Tree.Remote Erdos1183.Tree.Incoming
open scoped Classical
noncomputable section

variable {Ω β γ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {G : ℤ → β} {W : ℤ → γ} {A V : Finset ℕ}
    {M J L q F T B U d r C j : ℕ} {v u : RunRow} {D : Slots}

theorem incoming_rank (hz : deficit (fun x : ℕ => G x) v j = 0) :
    v.gaps+1 ≤ keyCount G (v.sites j) := Nat.sub_eq_zero_iff_le.mp hz

theorem incoming_gain (hd : 10*d ≤ 3*(v.gaps+1))
    (h : ManyLetters (fun x : ℕ => W x) v u j) :
    Many W v u (v.gaps+1+d) j := by
  unfold Many
  rw [Angle.letters_eq,Angle.letters_eq]
  unfold ManyLetters at h
  omega

theorem paired_list (h : Tariff μ E X A G W v M J L q F T B U d)
    (hb : B ≤ M+1) (hd : 10*d ≤ 3*(v.gaps+1)) (hr : 2^r ≤ F^20)
    (ho : Bits (jointOffsets v v u).card U) (hc : 2 ≤ C)
    (hv : V.card*F^24 ≤ M+1)
    (ht : ∀ j ≤ M, ∀ x ∈ v.sites j, ∀ y ∈ u.sites j, x ≠ y → D.thin x y → j ∈ V) :
    Costs μ E q (2*(M+2)) (fun ω =>
      Paired (X ω) M (fun x : ℕ => G x) (fun x : ℕ => W x) v u C r D) := by
  let Z := fun ω => pairAccepted (X ω) M (fun x : ℕ => G x) (fun x : ℕ => W x) v u D
  let H := fun j => ManyLetters (fun x : ℕ => W x) v u j
  have hz (ω : Ω) : Z ω ⊆ success (X ω) M [v] := by
    intro j hj
    obtain ⟨hj,ha⟩ := mem_success.mp (mem_filter.mp hj).1
    exact mem_success.mpr ⟨hj,by simpa using ha v (by simp)⟩
  have hg (ω : Ω) (j : ℕ) (hj : j ∈ Z ω) : v.gaps+1 ≤ keyCount G (v.sites j) :=
    incoming_rank (mem_filter.mp hj).2.1
  have hm := h.many (Z := fun ω => (Z ω).filter H) (V := range (M+1))
    le_rfl hb ho le_rfl (fun ω _ j hj => hg ω j (mem_filter.mp hj).1)
    (by
      intro ω _ j hj
      obtain ⟨hj,hy⟩ := mem_filter.mp hj
      have hx := (mem_success.mp (mem_filter.mp hj).1).2
      exact ⟨hx _ (by simp),hx _ (by simp),incoming_gain hd hy⟩)
    (fun ω _ => ⟨(filter_subset ..).trans (hz ω),
      (filter_subset ..).trans ((hz ω).trans (filter_subset ..))⟩)
    (by rw [card_range];omega)
  have hs := h.small (Z := fun ω => Z ω ∩ V) (V := V)
    le_rfl hb (fun ω _ j hj => hg ω j (mem_inter.mp hj).1)
    (fun ω _ => ⟨inter_subset_left.trans (hz ω),inter_subset_right⟩)
    (by rw [mul_comm];omega)
  rw [two_mul]
  apply (hm.both hs).imply
  rintro ω _ ⟨hm,hs⟩
  have hsub : Z ω ⊆ (Z ω).filter H ∪ (Z ω ∩ V) := by
    intro j hj
    by_cases hh : H j
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,hh⟩)
    obtain ⟨x,hx,y,hy,hxy,hthin⟩ := ((mem_filter.mp hj).2.2.2).resolve_left hh
    exact mem_union_right _ (mem_inter.mpr ⟨hj,ht j (mem_success.mp (hz ω hj)).1 x hx y hy hxy hthin⟩)
  unfold Paired
  rw [pow_add]
  refine (Nat.mul_le_mul ((card_le_card hsub).trans (card_union_le _ _))
    (Nat.mul_le_mul_left _ hr)).trans ?_
  rw [add_mul]
  exact (Nat.add_le_add hm hs).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hc)

end
end Erdos1183.Terminal.Run.Tariff
