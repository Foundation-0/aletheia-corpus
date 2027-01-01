import Erdos1183.TreeProtocol
import Erdos1183.TreeSourceStep
import Erdos1183.TreeProject

/-! Certificates for the source ideals under a physical match.
Each anchor includes a large source family, a matching ideal, and
an equality at the actual common horizontal level. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal Terminal.Giant Incoming Row Slot Word
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}
    {d Q h u b k e j x y m a c i z l t : ℕ} {v w : RunRow}
    {M : ℤ} {V : Channel M}

structure Anchor (P : Node α) (wt : α → ℕ) (Q h b u j d x : ℕ) where
  Z : Finset ↥P.carry
  I : Finset ↥P.carry
  licensed : Licensed (P.carrywt wt) d Q h (2*b) u Z
  mem : I ∈ source (P.carrywt wt) d Q h Z
  site : P.base + weight (P.carrywt wt) I + j = x

namespace Anchor
variable (H : Anchor P wt Q h b u j d x)

omit [Fintype α] in
theorem ideal : IsIdeal H.I := (mem_source.mp H.mem).1

theorem trace : extend H.I ∈ traces P.carry := extend_ideal H.ideal

theorem copy (hj : j ∈ P.levels wt) : P.Copy wt (extend H.I) x := by
  refine ⟨j,Node.level_lt hj,?_⟩
  rw [Node.start,extend_weight]
  exact H.site

omit [Fintype α] in
theorem from_named (hv : Named P wt Q h b u k v) (hx : x ∈ v.sites j) :
    ∃ d ≥ v.step, Nonempty (Anchor P wt Q h b u j d x) := by
  obtain ⟨_,⟨d,hd,Z,hz,hx⟩,he⟩ := hv.access hx
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
  exact ⟨d,hd,⟨⟨Z,I,hz,hi,he⟩⟩⟩

omit [Fintype α] in
theorem from_full (hv : Full (P.carrywt wt) Q h b u (P.length wt) k v.step a v.gaps)
    (he : v.base=P.base+a) (hx : x ∈ v.sites j) :
    Nonempty (Anchor P wt Q h b u j v.step x) := by
  have ht : v = physical P.base a v.step v.gaps := by
    cases v
    simpa only [physical,RunRow.mk.injEq,and_true] using he
  rw [ht] at hx
  obtain ⟨y,hy,he⟩ := physical_mem.mp hx
  obtain ⟨Z,hz,hl⟩ := hv.listed
  obtain ⟨I,hi,rfl⟩ := mem_image.mp (hl hy)
  exact ⟨⟨Z,I,hz,hi,he⟩⟩

end Anchor

theorem Slow.reverse (hs : Slow V m a (reading x y)) : Slow V m a (reading y x) := by
  refine ⟨⟨hs.agree.symm,?_⟩,?_⟩
  · intro he
    exact hs.clear (by
      unfold reading Erdos1183.Angle.Pair.g at he ⊢
      dsimp at he ⊢
      rwa [← neg_sub,dvd_neg])
  · have he : |V.speed (reading y x)| = |V.speed (reading x y)| := abs_sub_comm _ _
    rw [he]
    exact hs.step


structure Connection (P : Node α) (wt : α → ℕ) (Q h b u k : ℕ)
    (V : Channel M) (Y : ℕ) where
  j : ℕ
  d : ℕ
  e : ℕ
  x : ℕ
  y : ℕ
  level : j ∈ P.levels wt
  pos : 0 < d
  second_pos : 0 < e
  first : Anchor P wt Q h b u j d x
  second : Anchor P wt Q h b u j e y
  slow : Slow V Y (P.length wt) (reading x y)
  transfer : Threshold.cutoff V ≤ d ∨
    ∃ z t : ℕ, ∃ c : ℤ, c ≠ 0 ∧ |c| ≤ k ∧ (z:ℤ)-x=c*d ∧ Alias V (reading z t) ∧
      |(reading x y).offset - (reading z t).offset| ≤ 2*(k:ℤ)*Threshold.cutoff V

variable {Y : ℕ}

theorem connection (hv : Named P wt Q h b u k v) (hj : j ∈ P.levels wt)
    (hx : x ∈ v.sites j) (hy : y ∈ v.sites j) (hs : Slow V Y (P.length wt) (reading x y))
    (ht : Threshold.cutoff V ≤ v.step) : Nonempty (Connection P wt Q h b u k V Y) := by
  obtain ⟨d,hd,⟨L⟩⟩ := Anchor.from_named hv hx
  obtain ⟨e,he,⟨R⟩⟩ := Anchor.from_named hv hy
  have hp : 0 < v.step := (Nat.zero_le _).trans_lt hv.step
  exact ⟨⟨j,d,e,x,y,hj,hp.trans_le hd,hp.trans_le he,L,R,hs,.inl (ht.trans hd)⟩⟩

theorem connected (hp : Coupled P wt Q h b u k v w) (hj : j ∈ P.levels wt)
    (hx : x ∈ v.sites j) (hy : y ∈ w.sites j) (hz : z ∈ v.sites j) (ht : t ∈ w.sites j)
    (hn : x ≠ z) (hm : y ≠ t)
    (hs : Slow V Y (P.length wt) (reading x y)) (hs' : Slow V Y (P.length wt) (reading z t)) :
    Nonempty (Connection P wt Q h b u k V Y) := by
  obtain ⟨a,c,ha,hc,hv,hw⟩ := hp.linked
  obtain ⟨L⟩ := Anchor.from_full hv ha hx
  obtain ⟨R⟩ := Anchor.from_full hw hc hy
  have h₁ : 0 < v.step := (Nat.zero_le _).trans_lt hp.first.step
  have h₂ : 0 < w.step := (Nat.zero_le _).trans_lt hp.second.step
  by_cases hv' : Threshold.cutoff V ≤ v.step
  · exact ⟨⟨j,_,_,_,_,hj,h₁,h₂,L,R,hs,.inl hv'⟩⟩
  by_cases hw' : Threshold.cutoff V ≤ w.step
  · exact ⟨⟨j,_,_,_,_,hj,h₂,h₁,R,L,hs.reverse,.inl hw'⟩⟩
  obtain ⟨b,hb,hbk,he⟩ := stride hx hz hn hv.cap
  refine ⟨⟨j,_,_,_,_,hj,h₁,h₂,L,R,hs,.inr ⟨z,t,b,hb,hbk,he,hs'.toAlias,?_⟩⟩⟩
  have he₁ := (row_bounds hx hz hn).2.trans (mul_le_mul
    (show (v.gaps:ℤ) ≤ k by exact_mod_cast hv.cap)
    (show (v.step:ℤ) ≤ Threshold.cutoff V by omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have he₂ := (row_bounds hy ht hm).2.trans (mul_le_mul
    (show (w.gaps:ℤ) ≤ k by exact_mod_cast hw.cap)
    (show (w.step:ℤ) ≤ Threshold.cutoff V by omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  change |((y:ℤ)-x)-((t:ℤ)-z)| ≤ _
  rw [mul_assoc,abs_le]
  rw [abs_le] at he₁ he₂
  omega

end Erdos1183.Tree.Remote


