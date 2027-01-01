import Erdos1183.TreeAssembly
import Erdos1183.Rank
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Terminal interface from per-instance networks to one colour word
uniform over all weighted finite posets, then to the original problem. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
  {N N₀ B offset : ℕ} {w : ℕ → Bool} {f : ℕ → ℝ} {H K C : ℝ}

structure RootCertificate (P : Node α) (wt : α → ℕ) (f : ℕ → ℝ) (H K : ℝ) where
  V : Type
  finite : Fintype V
  graph : Network wt V
  root : V
  first : graph.state root = P
  cross : V → ℝ
  paid : graph.Paid f K cross
  budget : letI := finite
           ∀ D : Flow V, D.root = root → D.edge = graph.edge →
             D.total cross ≤ H * graph.n root

/-- The same defect function and constants serve both colours and every
instance allowed by the rank reduction. -/
def Certified (N : ℕ) (w : ℕ → Bool) (f : ℕ → ℝ) (H K : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α] [DecidableEq α]
    (wt : α → ℕ) (offset : ℕ) (b : Bool),
    (∀ x, 0 < wt x) → (Node.root α offset).Feasible wt w b N →
      Nonempty (RootCertificate (Node.root α offset) wt f H K)

def GoodWord (N : ℕ) (H K C : ℝ) : Prop :=
  ∃ w f, (∀ z, 0 ≤ f z) ∧ (∑ z ∈ range (N+1), f z) ≤ C * (N+1 : ℕ) ∧
    Certified N w f H K

theorem intervalCost_le (hf : ∀ z, 0 ≤ f z) {W : ℕ} (h : offset+W ≤ N) :
    intervalCost f W offset ≤ ∑ z ∈ range (N+1), f z := by
  let I := (range (W+1)).image (offset + ·)
  have hs : I ⊆ range (N+1) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [mem_range] at *
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _))
  dsimp [I]
  rw [sum_image]
  · exact le_rfl
  · exact fun _ _ _ _ => Nat.add_left_cancel

theorem RootCertificate.estimate {wt : α → ℕ}
    (p : RootCertificate (Node.root α offset) wt f H K)
    (hwt : ∀ x, 0 < wt x) (hf : ∀ z, 0 ≤ f z) (hK : 0 ≤ K) :
    ((ideals α).card : ℝ) ≤ (H + 5*K) * (weight wt univ + 1 : ℕ) +
      2*K*intervalCost f (weight wt univ) offset := by
  let _ := p.finite
  exact p.paid.ideals p.root p.first hwt hf hK p.budget

theorem Certified.word (p : Certified N w f H K) (hf : ∀ z, 0 ≤ f z)
    (hs : (∑ z ∈ range (N+1), f z) ≤ C * (N+1 : ℕ)) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hb : H+5*K+2*K*C ≤ B) : WordBound N w (B*(N+1)) := by
  intro α _ _ wt offset b hwt hfit hm
  obtain ⟨P⟩ := p α wt offset b hwt (Node.root_feasible hfit hm)
  have hn : ((weight wt univ + 1 : ℕ) : ℝ) ≤ (N+1 : ℕ) :=
    Nat.cast_le.mpr (by omega)
  have he := P.estimate hwt hf hK
  have hu := (intervalCost_le hf hfit).trans hs
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hn (show 0 ≤ H+5*K by positivity))
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*K by positivity))
  rw [← mul_assoc,← add_mul] at h1
  exact_mod_cast he.trans (h1.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))

theorem GoodWord.word (p : GoodWord N H K C) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hb : H+5*K+2*K*C ≤ B) : ∃ w, WordBound N w (B*(N+1)) := by
  obtain ⟨w,f,hf,hs,hcert⟩ := p
  exact ⟨w,hcert.word hf hs hK hH hb⟩

theorem restrict_word {n k K : ℕ} (hw : WordBound N w k) (hn : n ≤ N) (hk : k ≤ K) :
    WordBound n w K :=
  fun α _ _ wt offset b hwt hfit hmono => (hw α wt offset b hwt (hfit.trans hn) hmono).trans hk

theorem linear_words (hK : 0 ≤ K) (hH : 0 ≤ H) (h : ∀ N ≥ N₀, GoodWord N H K C) :
    LinearWords := by
  obtain ⟨B,hb⟩ := exists_nat_gt (H+5*K+2*K*C)
  refine ⟨B*(N₀+1),fun n => ?_⟩
  obtain ⟨w,hw⟩ := (h (n+N₀) (Nat.le_add_left _ _)).word hK hH hb.le
  refine ⟨w,restrict_word hw (Nat.le_add_right _ _) ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem linear_bound (hK : 0 ≤ K) (hH : 0 ≤ H) (h : ∀ N ≥ N₀, GoodWord N H K C) :
    ∃ B : ℕ, ∀ n, Erdos1183.f n ≤ B*(n+1) :=
  linear_of_words (linear_words hK hH h)

end Erdos1183.Tree

