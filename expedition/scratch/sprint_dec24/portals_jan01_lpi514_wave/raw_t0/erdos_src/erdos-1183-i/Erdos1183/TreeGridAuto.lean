import Erdos1183.TreeDirections

/-! One horizontal start with few full-key labels excludes all
injective subgrids of the carried rank set. The only other grid
condition is the progression cap. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Conic Terminal.Run Growth Growth.Design Remote Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι γ : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H Q K V C D k M T A b B c j n d x a : ℕ}
    {v : Kit H} {S : Finset ℕ} {u : BandPlan H R.B R.F.c P}

theorem collide [Fintype γ] {δ : Type} {key : ℤ → δ} {Z : ℤ}
    (U : Erdos1183.Angle.Frame γ Z key)
    (hb : Broad M n Z) (hk : 2^32*(K+1)^9 ≤ M) (ht : M ≤ T) (hd : 0 < d)
    (hr : Rectangle S a d x T T)
    {Y : Finset δ} (hf : ∀ y ∈ S, key y ∈ Y) (hh : Y.card ≤ (K+1)*M/32) : Collision M d x := by
  have hK : K ≤ M := le_trans (Nat.le_succ K) <|
    (Nat.le_self_pow (by decide : (9:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans hk)
  have hm : M/2 ≤ M := Nat.div_le_self _ _
  by_contra hc
  have he : ∀ i j, i < j → j ≤ K →
      Disjoint (column a x d (M/2) i) (column a x d (M/2) j) := by
    intro i j hij hj
    refine disjoint_left.mpr ?_
    intro z hi hz
    obtain ⟨q,hq,h₁⟩ := mem_row.mp hi
    obtain ⟨p,hp,h₂⟩ := mem_row.mp hz
    exact hc ⟨q,hq.trans hm,i,by omega,p,hp.trans hm,j,by omega,.inr hij.ne,by omega⟩
  have hl : ∀ i ≤ K, (M/2+2)/2 ≤ (Conic.symbols key a x d (M/2) i).card := by
    intro i _
    have h := row_count (a:=a+i*x) hb U hd hm
    unfold Conic.symbols column
    omega
  have hu : ((range (K+1)).biUnion (Conic.symbols key a x d (M/2))).card ≤ (K+1)*M/32 := by
    refine (card_le_card ?_).trans hh
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact hf _ (hr i (hi'.trans (hK.trans ht)) (row_sub (hm.trans ht) hz))
  exact (enough_volume (Nat.succ_pos K) hk).not_ge
    ((volume hb U (arcStep_pos (Nat.succ_pos K)) hK hm he hl).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _))

namespace BandPlan.View
variable (t : View R u v m S s)
include t

theorem cap_shift (hp : R.Pending e₀ L s)
    (ht : ∀ i ≥ P.lower, P.GridTests i K V (v.book.W m u.e) S)
    (hK : 0 < K) : ∀ d, 0 < d → RowBound (s.P.shifts R.wt) d P.cap := by
  intro d hd a n hr
  by_cases hl : n ≤ P.cap
  · exact hl
  have hb := u.valid.room.trans (le_of_not_ge hl)
  have hf : 2^P.lower ≤ d := by
    by_contra! he
    have ha := hr row_first
    apply he.not_ge
    refine t.tiny a ha d hd (s.P.base+a) ?_
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
    have hx : a+j*d ∈ s.P.shifts R.wt := hr (mem_row.mpr ⟨j,hj.trans hb,rfl⟩)
    have hh := (mem_filter.mp (hp.reached.feasible.homogeneous (place hx))).2
    have hj' : j*d < s.P.length R.wt := by
      exact (Nat.mul_lt_mul_of_le_of_lt (by omega : j ≤ 2*P.b) he
        (Nat.mul_pos (by decide) u.valid.positive)).trans_le (u.tiny.trans_eq t.length)
    rw [← Nat.add_assoc] at hh
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_range.mpr hj',rfl⟩,hh⟩
  have hk : (P.plan (Nat.log 2 d)).Allowed d :=
    ⟨hd,(band_log hd).1.trans (Nat.le_mul_of_pos_left _ u.valid.pos),(band_log hd).2⟩
  exact (ht _ (Nat.le_log_of_pow_le (by decide) hf)).cap d hk 1 d
    (le_trans hK (le_max_left _ _)) (one_mul d)
    (row_shift (b := s.P.base) (fun _ hx => t.actual (place hx)) hr)

theorem grid (hp : R.Pending e₀ L s)
    (ht : ∀ i ≥ P.lower, P.GridTests i K V (v.book.W m u.e) S) (hK : 0 < K)
    (hb : M ≤ P.f) (hk : 2^32*(k+1)^9 ≤ M) (hu : M ≤ T)
    (hh : Few v.book m u.e s.P R.wt ((k+1)*M/32)) :
    GridTests (s.P.shifts R.wt) M T P.cap := by
  refine ⟨t.cap_shift hp ht hK,?_⟩
  intro a d x hd _ hr
  obtain ⟨j,_,hj⟩ := hh
  let A := s.P.base+j
  let X := (s.P.shifts R.wt).image (A+·)
  have hR : v.book.Ready m u.e (P.F^200) (P.F^48) :=
    v.ready _ (Nat.pow_pos P.positive)
      (u.valid.twice.trans (Nat.le_self_pow (by decide) _))
      u.reach ((P.power (by decide : 48 ≤ 200)).trans u.reach)
  have hc := u.valid.broad
  have hm : Broad M P.F ((P.F^200:ℕ):ℤ) :=
    ⟨hc.big,(Nat.mul_le_mul_left _ (Nat.succ_le_succ hb)).trans hc.span,hc.room⟩
  have hl : Rectangle X (A+a) d x T T := by
    intro i hi
    rw [Nat.add_assoc]
    exact row_shift (fun _ hy => mem_image_of_mem _ hy) (hr i hi)
  refine collide hR.frame hm hk hu hd hl ?_ hj
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨r,hr,?_⟩
  unfold Remote.labels A
  congr 1
  omega

end BandPlan.View
end
end Erdos1183.Tree.Compare


