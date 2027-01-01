import Erdos1183.TreeEcho

/-! Witnesses on the same two fixed copies agree on their coarse
displacement when the node lies below the recipe cutoff. The resulting
offset can be used at any other compatible angular scale. -/

namespace Erdos1183.Tree.Sweep
open Finset Terminal.Giant Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {M : ℤ} {V : Erdos1183.Angle.Channel M}
    {N a b x y d z w J : ℕ} {X : Finset ℕ}

def paired (V : Erdos1183.Angle.Channel M) (J a b N x : ℕ) :=
  x ∈ interval a N ∧ ∃ y ∈ interval b N, Match V J (Threshold.cutoff V) x y

def radius (V : Erdos1183.Angle.Channel M) (J : ℕ) :=
  (1+2*(J:ℤ))*Threshold.cutoff V

theorem offset_near (hn : N ≤ Threshold.cutoff V) (h : paired V J a b N x) :
    ∃ d z w : ℕ, V.Seen d (reading z w) ∧ |(x:ℤ)-z| ≤ J*(d:ℤ) ∧
      |(reading z w).offset - ((b:ℤ)-a)| ≤ radius V J := by
  obtain ⟨hx,y,hy,d,hd,z,w,hh,h₁,h₂⟩ := h
  refine ⟨d,z,w,hh,h₁,?_⟩
  have ht := mul_le_mul_of_nonneg_left (by exact_mod_cast hd : (d:ℤ) ≤ Threshold.cutoff V)
    (Int.natCast_nonneg J)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have := mem_range.mp hi
  have := mem_range.mp hj
  change |(w:ℤ)-z-((b:ℤ)-a)| ≤ _
  rw [radius,add_mul,one_mul,mul_assoc]
  rw [abs_le] at h₁ h₂ ⊢
  omega

theorem same_offset (hm : 4*(1+2*(J:ℤ)) ≤ M) (hn : N ≤ Threshold.cutoff V)
    (hx : X.Nonempty) (ht : ∀ x ∈ X, paired V J a b N x) :
    ∃ W : ℤ, ∀ x ∈ X, ∃ d z w : ℕ, V.Seen d (reading z w) ∧
      |(x:ℤ)-z| ≤ J*(d:ℤ) ∧ |(reading z w).offset - W| ≤ V.D := by
  obtain ⟨x₀,h₀⟩ := hx
  obtain ⟨d₀,z₀,w₀,hs,_,hw⟩ := offset_near hn (ht _ h₀)
  have he : 4*radius V J ≤ M*Threshold.cutoff V := by
    rw [radius,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg _)
  have hh := Threshold.inside (V := V) (by omega) he
  refine ⟨(V.D:ℤ)*V.changeOf (reading z₀ w₀),?_⟩
  intro x hy
  obtain ⟨d,z,w,hs',hx',hw'⟩ := offset_near hn (ht x hy)
  refine ⟨d,z,w,hs',hx',?_⟩
  rw [hs.unique hs' hh hw hw']
  exact Erdos1183.Angle.Channel.Seen.tail_bound

end
end Erdos1183.Tree.Sweep
