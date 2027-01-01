import Erdos1183.TerminalJointBound

/-! A full-key count on a prescribed physical support suffices for
the truncated plan on any subset with short full-key aliases. -/

namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {γ δ : Type*} {f : ℤ → γ} {g : ℤ → δ}
variable {p q v : RunRow} {X S : Finset ℕ}
variable {A D R j z n b C t w L : ℕ}

theorem starts_sub (hx : X ⊆ S) (n : ℕ) (rows : List RunRow) :
    success X n rows ⊆ success S n rows := by
  intro j hj
  obtain ⟨hj,hr⟩ := mem_success.mp hj
  exact mem_success.mpr ⟨hj,fun _ h => (hr _ h).trans hx⟩

theorem PairCount.joint (h : PairCount f S n [v,p,q] p q t w z)
    (hwin : JointWins S f v p q n z C t w) (hx : X ⊆ S)
    (hbound : AliasBound f X D) (hr : Respects R f g)
    (hp : p.gaps*p.step ≤ D) (hq : q.gaps*q.step ≤ D)
    (hw : w+t+t ≤ p.gaps+1+(q.gaps+1)) (hR : D+D+D ≤ R) :
    JointWins X g v p q n z C t w := by
  rcases le_or_gt (success X n [v,p,q]).card z with hz | hz
  · exact Or.inl hz
  obtain ⟨m,hm,h₁,h₂,h₃⟩ := h.raise hx hz
  have hm' := (mem_success.mp hm).2
  have ht := hbound.triple (hm' p (by simp)) (hm' q (by simp)) hp hq h₁ h₂ hw h₃ hR
  have hs : ∀ j, Span (p.sites j ∪ q.sites j) R := ht.rows
    (p := p) (q := q) (m := m) subset_union_left subset_union_right
  have he : sparse f p q n t t w = sparse g p q n t t w := by
    ext j
    obtain ⟨h₁,h₂,h₃⟩ := hr.three (hs j)
    simp only [sparse,mem_filter,h₁,h₂,h₃]
  rcases hwin with hs' | hs'
  · exact Or.inl ((card_le_card (starts_sub hx _ _)).trans hs')
  · exact Or.inr (he ▸ hs')

theorem PairCount.overlap (h : PairCount f S n [p,q] p q t w z)
    (hwin : OverlapWins S f p q n z C t w) (hx : X ⊆ S)
    (hbound : AliasBound f X D) (hr : Respects R f g)
    (hp : p.gaps*p.step ≤ D)
    (hw : w+2 ≤ (p.gaps+1-t)+(q.gaps+1-t)) (hR : D+D+q.gaps*(3*D) ≤ R) :
    OverlapWins X g p q n z C t w := by
  rcases le_or_gt (success X n [p,q]).card z with hz | hz
  · exact Or.inl hz
  obtain ⟨m,hm,h₁,h₂,h₃⟩ := h.raise hx hz
  have hm' := (mem_success.mp hm).2
  have ht := hbound.double (hm' p (by simp)) (hm' q (by simp)) hp h₁ h₂ hw h₃ hR
  have hs : ∀ j, Span (p.sites j ∪ q.sites j) R := ht.rows
    (p := p) (q := q) (m := m) subset_union_left subset_union_right
  have he : thin f p q n (p.gaps+1-t) (q.gaps+1-t) w =
      thin g p q n (p.gaps+1-t) (q.gaps+1-t) w := by
    ext j
    obtain ⟨h₁,h₂,h₃⟩ := hr.three (hs j)
    simp only [thin,mem_filter,h₁,h₂,h₃]
  rcases hwin with hs' | hs'
  · exact Or.inl ((card_le_card (starts_sub hx _ _)).trans hs')
  · exact Or.inr (he ▸ hs')

end
end Erdos1183.Terminal.Giant

namespace Erdos1183.Terminal.Run.Plan
open Finset Giant
open scoped Classical
noncomputable section

variable {γ δ : Type*} {f : ℤ → γ} {g : ℤ → δ}
variable {X S : Finset ℕ} {P : Plan} {σ : Scope} {D R : ℕ}

structure FullTests (P : Plan) (σ : Scope) (S : Finset ℕ) (f : ℤ → γ) : Prop where
  complete : P.Tests σ S f
  triple : ∀ v, P.Main v → ∀ n, σ.L ≤ n → n < σ.M →
    ∀ p q : RunRow, P.Allowed p.step → P.Allowed q.step →
      P.r v.gaps ≤ p.gaps + P.m v.gaps → P.r v.gaps ≤ q.gaps + P.m v.gaps →
      p.gaps ≤ v.gaps → q.gaps ≤ v.gaps →
      2*P.r v.gaps ≤ (p.sites 0 ∪ q.sites 0).card + P.m v.gaps →
      PairCount f S n [v,p,q] p q P.deficit (P.threshold v.gaps) (P.wins n v.gaps)
  double : ∀ v, P.Main v → ∀ n, σ.L ≤ n → n < σ.M →
    ∀ b e, P.ratio*P.d ≤ e →
      (success S n [v,⟨b,e,2*P.b⟩]).card ≤ P.wins n v.gaps ∨
      PairCount f S n [v,⟨b,e,2*P.b⟩] v ⟨b,e,2*P.b⟩ P.deficit
        (P.threshold v.gaps) (P.wins n v.gaps)

theorem Tests.sub (h : P.Tests σ S f) (hx : X ⊆ S) : P.Tests σ X f := by
  refine ⟨fun e he _ _ ha => h.cap e he (ha.trans hx),?_,?_⟩
  · intro v hv n hn hn' p q hp hq hr hr' hl hl' hs
    rcases h.joint v hv n hn hn' p q hp hq hr hr' hl hl' hs with hc | hs
    · exact Or.inl ((card_le_card (starts_sub hx _ _)).trans hc)
    · exact Or.inr hs
  · intro v hv n hn hn' b e he
    rcases h.overlap v hv n hn hn' b e he with hc | hs
    · exact Or.inl ((card_le_card (starts_sub hx _ _)).trans hc)
    · exact Or.inr hs

theorem FullTests.truncate (h : P.FullTests σ S f) (hx : X ⊆ S)
    (hfit : ∀ A, P.Length A → P.Fit σ A)
    (hbound : AliasBound f X D) (hr : Respects R f g)
    (hu : P.cap*(2*P.d) ≤ D) (h₁ : D+D+D ≤ R) (h₂ : D+D+2*P.b*(3*D) ≤ R) :
    P.Tests σ X g := by
  have hspan {A e} (he : P.Allowed e) (ha : A ≤ P.cap) : A*e ≤ D :=
    (Nat.mul_le_mul ha he.2.2.le).trans hu
  refine ⟨fun e he => (h.complete.sub hx).cap e he,?_,?_⟩
  · intro v hv n hn hn' p q hp hq hrp hrq hl hl' hs
    have hw := (hfit _ hv.2).union
    have hsize : (p.sites 0 ∪ q.sites 0).card ≤ p.gaps+1+(q.gaps+1) := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · unfold RunRow.sites row; exact card_image_le.trans (card_range _).le
      · unfold RunRow.sites row; exact card_image_le.trans (card_range _).le
    exact (h.triple v hv n hn hn' p q hp hq hrp hrq hl hl' hs).joint
      (h.complete.joint v hv n hn hn' p q hp hq hrp hrq hl hl' hs) hx hbound hr
      (hspan hp (hl.trans hv.2.2)) (hspan hq (hl'.trans hv.2.2)) (by omega) h₁
  · intro v hv n hn hn' b e he
    have hw := (hfit _ hv.2).meet
    rcases h.double v hv n hn hn' b e he with hs | hs
    · exact Or.inl ((card_le_card (starts_sub hx _ _)).trans hs)
    exact hs.overlap
      (h.complete.overlap v hv n hn hn' b e he) hx hbound hr
      (hspan hv.1 hv.2.2) ((Nat.le_add_right _ _).trans hw) h₂

end
end Erdos1183.Terminal.Run.Plan
