import Erdos1183.TerminalJointShort
import Erdos1183.TerminalPlan

/-! It suffices for each actual alias to have bounded displacement.
Neither the support diameter nor the total carried weight is used.
This is the local form of the full-key transfer. -/

namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {γ δ : Type*} {f : ℤ → γ} {g : ℤ → δ}
variable {p q v : RunRow} {X S : Finset ℕ}
variable {A D R j z n b C t w L : ℕ}

def AliasBound (f : ℤ → γ) (X : Finset ℕ) (D : ℕ) :=
  ∀ x ∈ X, ∀ y ∈ X, f x = f y → |(x:ℤ)-y| ≤ (D:ℤ)

structure PairCount (f : ℤ → γ) (S : Finset ℕ) (n : ℕ) (rows : List RunRow)
    (p q : RunRow) (t w z : ℕ) : Prop where
  ranked : ∀ j ∈ success S n rows, Ranked f p t j ∧ Ranked f q t j
  saved : ((success S n rows).filter (Many f p q w)).card ≤ z

theorem row_span (h : p.gaps*p.step ≤ D) (j : ℕ) : Span (p.sites j) D := by
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩ := RunRow.mem_sites.mp hx
  obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hy
  have h₁ := Nat.mul_le_mul_right p.step hs
  have h₂ := Nat.mul_le_mul_right p.step ht
  rw [abs_le]
  omega

theorem gap_span {x y : ℕ} (hx : x ∈ p.sites j) (hy : y ∈ p.sites j) (hn : x ≠ y)
    (h : |(x:ℤ)-y| ≤ (D:ℤ)) : p.step ≤ D := by
  obtain ⟨s,hs,rfl⟩ := RunRow.mem_sites.mp hx
  obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hy
  rw [abs_le] at h
  rcases lt_trichotomy s t with hst | hst | hst
  · have := Nat.mul_le_mul_right p.step (Nat.succ_le_of_lt hst)
    rw [Nat.succ_mul] at this
    omega
  · subst s; contradiction
  · have := Nat.mul_le_mul_right p.step (Nat.succ_le_of_lt hst)
    rw [Nat.succ_mul] at this
    omega

theorem union_span {Y Z : Finset ℕ} {x y : ℕ} (hY : Span Y A) (hZ : Span Z R)
    (hx : x ∈ Y) (hy : y ∈ Z) (h : |(x:ℤ)-y| ≤ (D:ℤ)) (hu : A+D+R ≤ L) :
    Span (Y ∪ Z) L := by
  intro u hu' v hv
  rw [abs_le] at h ⊢
  rcases mem_union.mp hu' with hu' | hu' <;> rcases mem_union.mp hv with hv | hv
  · have := abs_le.mp (hY _ hu' _ hv); omega
  · have := abs_le.mp (hY _ hu' _ hx); have := abs_le.mp (hZ _ hv _ hy); omega
  · have := abs_le.mp (hZ _ hu' _ hy); have := abs_le.mp (hY _ hv _ hx); omega
  · have := abs_le.mp (hZ _ hu' _ hv); omega

theorem match_pair (c : γ) (hc : c ∈ letters f p j ∩ letters f q j) :
    ∃ x ∈ p.sites j, ∃ y ∈ q.sites j, f x = f y ∧ f y = c := by
  rw [letters_eq,letters_eq] at hc
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hc
  obtain ⟨x,hx,he⟩ := mem_image.mp h₁
  obtain ⟨y,hy,hf⟩ := mem_image.mp h₂
  exact ⟨x,hx,y,hy,he.trans hf.symm,hf⟩

theorem AliasBound.triple (h : AliasBound f X D) (hs : p.sites j ⊆ X) (ht : q.sites j ⊆ X)
    (hp : p.gaps*p.step ≤ D) (hq : q.gaps*q.step ≤ D)
    (h₁ : Ranked f p t j) (h₂ : Ranked f q t j)
    (hw : w+t+t ≤ p.gaps+1+(q.gaps+1)) (hm : ¬ Many f p q w j)
    (hR : D+D+D ≤ R) : Span (p.sites j ∪ q.sites j) R := by
  have hc : 0 < (letters f p j ∩ letters f q j).card := by
    have := card_union_add_card_inter (letters f p j) (letters f q j)
    unfold Ranked at h₁ h₂
    unfold Many at hm
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hc
  obtain ⟨x,hx,y,hy,he,-⟩ := match_pair a ha
  exact union_span (row_span hp j) (row_span hq j) hx hy (h _ (hs hx) _ (ht hy) he) hR

theorem AliasBound.double (h : AliasBound f X D) (hs : p.sites j ⊆ X) (ht : q.sites j ⊆ X)
    (hp : p.gaps*p.step ≤ D)
    (h₁ : Ranked f p t j) (h₂ : Ranked f q t j)
    (hw : w+2 ≤ (p.gaps+1-t)+(q.gaps+1-t)) (hm : ¬ Many f p q w j)
    (hR : D+D+q.gaps*(3*D) ≤ R) : Span (p.sites j ∪ q.sites j) R := by
  have hc : 1 < (letters f p j ∩ letters f q j).card := by
    have := card_union_add_card_inter (letters f p j) (letters f q j)
    unfold Ranked at h₁ h₂
    unfold Many at hm
    omega
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hc
  obtain ⟨x,hx,y,hy,he,ha'⟩ := match_pair a ha
  obtain ⟨u,hu,v,hv,he',hb'⟩ := match_pair b hb
  have hxy := h _ (hs hx) _ (ht hy) he
  have huv := h _ (hs hu) _ (ht hv) he'
  have hyz : y ≠ v := fun hy => hn (ha'.symm.trans ((congrArg (fun z : ℕ => f z) hy).trans hb'))
  have hyv : |(y:ℤ)-v| ≤ ((3*D:ℕ):ℤ) := by
    have := row_span hp j _ hx _ hu
    rw [abs_le] at hxy huv this ⊢
    omega
  have hf := Nat.mul_le_mul_left q.gaps (gap_span hy hv hyz hyv)
  exact union_span (row_span hp j) (row_span hf j) hx hy hxy hR

theorem PairCount.raise {rows : List RunRow} (h : PairCount f S n rows p q t w z)
    (hx : X ⊆ S) (hn : z < (success X n rows).card) :
    ∃ j ∈ success X n rows, Ranked f p t j ∧ Ranked f q t j ∧ ¬ Many f p q w j := by
  by_contra! hno
  refine hn.not_ge ((card_le_card ?_).trans h.saved)
  intro j hj
  obtain ⟨hj,hs⟩ := mem_success.mp hj
  have hm : j ∈ success S n rows := mem_success.mpr ⟨hj,fun u hu => (hs _ hu).trans hx⟩
  obtain ⟨hp,hq⟩ := h.ranked _ hm
  exact mem_filter.mpr ⟨hm,hno j (mem_success.mpr ⟨hj,hs⟩) hp hq⟩

end
end Erdos1183.Terminal.Giant
