import Erdos1183.TerminalJointWins
import Erdos1183.WordMoving

/-! Transfer the full-height word tests to a local angular frame.
It suffices to bound the support diameter. Once one start succeeds,
every pair of nominal sites at any common start has exactly the same
displacement as the corresponding pair at that successful start. -/

namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {γ δ : Type*} {f : ℤ → γ} {g : ℤ → δ}
variable {R X n C b w j m x : ℕ} {A S : Finset ℕ} {p q v : RunRow}

def Respects (R : ℕ) (f : ℤ → γ) (g : ℤ → δ) :=
  ∀ x y : ℤ, |x-y| ≤ (R:ℤ) → (f x = f y ↔ g x = g y)

def Span (S : Finset ℕ) (R : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, |(x:ℤ)-y| ≤ (R:ℤ)

theorem Respects.count (h : Respects R f g) (hs : Span A R) :
    (A.image fun x : ℕ => f x).card = (A.image fun x : ℕ => g x).card := by
  let T := A.image (fun x : ℕ => (f x,g x))
  have h₁ : Set.InjOn (@Prod.fst γ δ) (T : Set (γ × δ)) := by
    intro z hz t ht he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact Prod.ext he ((h x y (hs _ hx _ hy)).mp he)
  have h₂ : Set.InjOn (@Prod.snd γ δ) (T : Set (γ × δ)) := by
    intro z hz t ht he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact Prod.ext ((h x y (hs _ hx _ hy)).mpr he) he
  have he := (card_image_of_injOn h₁).trans (card_image_of_injOn h₂).symm
  unfold T at he
  rwa [image_image,image_image] at he

theorem Span.sub (h : Span S R) (hs : A ⊆ S) : Span A R :=
  fun _ hx _ hy => h _ (hs hx) _ (hs hy)

theorem shifted (h : p.sites m ⊆ S) (hx : x ∈ p.sites j) :
    ∃ y ∈ S, x+m = y+j := by
  obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hx
  exact ⟨_,h (RunRow.mem_sites.mpr ⟨t,ht,rfl⟩),by omega⟩

theorem Span.rows (h : Span S R) (hp : p.sites m ⊆ S) (hq : q.sites m ⊆ S) (j : ℕ) :
    Span (p.sites j ∪ q.sites j) R := by
  have hh : ∀ z ∈ p.sites j ∪ q.sites j, ∃ y ∈ S, z+m=y+j :=
    fun _ hz => (mem_union.mp hz).elim (shifted hp) (shifted hq)
  intro x hx y hy
  obtain ⟨x',hx',hx''⟩ := hh _ hx
  obtain ⟨y',hy',hy''⟩ := hh _ hy
  rw [show (x:ℤ)-y = (x':ℤ)-y' by omega]
  exact h _ hx' _ hy'

theorem Respects.three (h : Respects R f g) (hs : Span (p.sites j ∪ q.sites j) R) :
    (letters f p j).card = (letters g p j).card ∧
    (letters f q j).card = (letters g q j).card ∧
    (letters f p j ∪ letters f q j).card = (letters g p j ∪ letters g q j).card := by
  simp only [letters_eq,← image_union]
  exact ⟨h.count (hs.sub subset_union_left),h.count (hs.sub subset_union_right),h.count hs⟩

theorem Respects.joint (h : Respects R f g) (hs : Span S R)
    (hw : JointWins S f v p q n X C b w) : JointWins S g v p q n X C b w := by
  rcases (success S n [v,p,q]).eq_empty_or_nonempty with he | ⟨m,hm⟩
  · left
    rw [he,card_empty]
    exact Nat.zero_le _
  have hrow := (mem_success.mp hm).2
  have hh := hs.rows (hrow p (by simp)) (hrow q (by simp))
  have he : sparse f p q n b b w = sparse g p q n b b w := by
    ext j
    obtain ⟨h₁,h₂,h₃⟩ := h.three (hh j)
    simp only [sparse,mem_filter,h₁,h₂,h₃]
  unfold JointWins at *
  rwa [he] at hw

theorem Respects.overlap (h : Respects R f g) (hs : Span S R)
    (hw : OverlapWins S f v p n X C b w) : OverlapWins S g v p n X C b w := by
  rcases (success S n [v,p]).eq_empty_or_nonempty with he | ⟨m,hm⟩
  · left
    rw [he,card_empty]
    exact Nat.zero_le _
  have hrow := (mem_success.mp hm).2
  have hh := hs.rows (hrow v (by simp)) (hrow p (by simp))
  have he : thin f v p n (v.gaps+1-b) (p.gaps+1-b) w =
      thin g v p n (v.gaps+1-b) (p.gaps+1-b) w := by
    ext j
    obtain ⟨h₁,h₂,h₃⟩ := h.three (hh j)
    simp only [thin,mem_filter,h₁,h₂,h₃]
  unfold OverlapWins at *
  rwa [he] at hw

end
end Erdos1183.Terminal.Giant

namespace Erdos1183.Word.Layout

open Erdos1183.Terminal.Giant

variable {U : Layout} {H c e R m : ℕ}

theorem shorter (hc : c ≤ H) (hd : R ≤ m*U.D c)
    (hr : c < H → m+1 < U.R c)
    (hg : c < H → U.P c ≠ 1 → (U.slot c).Separate (m+1)) :
    Respects R (U.W H e) (U.W c e) := by
  intro x y hxy
  rcases hc.eq_or_lt with rfl | hc
  · exact Iff.rfl
  rw [w_eq,w_eq]
  constructor
  · intro h
    have hh : |x-y| ≤ (m:ℤ)*U.D c := hxy.trans (by exact_mod_cast hd)
    exact ⟨no_jump (hr hc) (hg hc) hh (h.raw c (Nat.zero_le _) hc)
      (h.rough c (Nat.zero_le _) hc),
      fun i hi hj => h.raw i hi (hj.trans hc),fun i hi hj => h.rough i hi (hj.trans hc),
      fun i hi hj => h.fine i hi (hj.trans hc),fun i hi hj => h.val i hi (hj.trans hc)⟩
  · intro h
    have h' : Agree U H c 0 e x y := Agree.of_quot h.top hc.le
    refine ⟨h'.top,?_,?_,?_,?_⟩
    · intro i hi hj
      exact (lt_or_ge i c).elim (h.raw i hi) (fun h₁ => h'.raw i h₁ hj)
    · intro i hi hj
      exact (lt_or_ge i c).elim (h.rough i hi) (fun h₁ => h'.rough i h₁ hj)
    · intro i hi hj
      exact (lt_or_ge i c).elim (h.fine i hi) (fun h₁ => h'.fine i h₁ hj)
    · intro i hi hj
      exact (lt_or_ge i c).elim (h.val i hi) (fun h₁ => h'.val i h₁ hj)

end Erdos1183.Word.Layout
