import Erdos1183.TerminalAnchorRates
import Erdos1183.CleanIncidence

/-! Four previously seen times on every start give a finite cover by
prescribed hits. Conversely, a sufficiently large family of accepted
starts supplies the ordered low-overlap sample. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Word.Layout.Rows
open scoped Classical
noncomputable section

variable {P : World} {i n d t q : ℕ} {J S A : Finset ℕ}

def repeats (P : World) (i n d : ℕ) {q : ℕ} (x : Fin q → ℕ) (y : ℕ) :=
  (univ : Finset (Fin n)).filter fun r =>
    ∃ k : Fin q, ∃ u : Fin n, P.Sight (exacted (epoch P.B i)) (group i)
      (y+r.val*d) (x k+u.val*d)

namespace FixedAt
variable (h : FixedAt P i d t J) (f : Fees P i)
include h f

theorem four (hl : n ≤ length P i d) (hn : n ≤ pad i) (hq : q ≤ 2^(4*i)) (x : Fin q → ℕ)
    (hc : ∀ y ∈ J, 4 ≤ (repeats P i n d x y).card) : Cheap i d n J.card := by
  let T := Fin 4 → Fin n × Fin q × Fin n
  let test : T → ℕ → Prop := fun v y =>
    StrictMono (fun r => (v r).1) ∧ ∀ r, P.Sight (exacted (epoch P.B i)) (group i)
      (y+(v r).1.val*d) (x (v r).2.1+(v r).2.2.val*d)
  have hv : ∀ y ∈ J, ∃ v ∈ (univ : Finset T), test v y := by
    intro y hy
    obtain ⟨u,hu,hs⟩ := choose_sites (hc _ hy)
    choose a b hb using fun r => (mem_filter.mp (hs r)).2
    exact ⟨fun r => (u r,a r,b r),mem_univ _,hu,hb⟩
  let D := slow P i d * coeff i d
  let M := fourCost P.book i n * d
  have hlen : 2^n*2^bits i ≤ D := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hl)).trans h.sized.lower
  have hd := lt_of_lt_of_le (by positivity : 0 < 2^n*2^bits i) hlen
  have hcount : J.card ≤ tagCount n q * (M / D) := by
    have hv' : (univ : Finset T).card = tagCount n q := by
      simp [tagCount,T]
    rw [← hv']
    refine cover_count _ test hv ?_
    intro v _ Y hs hy he
    obtain ⟨y,hy'⟩ := hy
    refine (Nat.le_div_iff_mul_le hd).mpr ?_
    have hh := (h.sub hs).refined f (he y hy').1 (by
      intro _ ha _ hb r
      obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
      simp only [Fast.Channel.word,add_assoc]
      exact ((he a ha').2 r).2.trans ((he b hb').2 r).2.symm)
    unfold D
    rw [mul_comm (slow _ _ _),← mul_assoc]
    exact hh
  apply paid
  calc
    _ = J.card * (2^n*2^bits i) := by ring
    _ ≤ (tagCount n q * (M / D)) * D := Nat.mul_le_mul hcount hlen
    _ ≤ tagCount n q * M := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := by
      unfold M
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (f.four _ hn _ hq)

end FixedAt
end
end Erdos1183.Terminal.Run.Anchor
