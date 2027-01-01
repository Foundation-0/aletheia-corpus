import Erdos1183.TerminalResidue

/-! The modular sweep repeatedly removes a nonempty zero-sum group of
at most Q maximal items. Less than Q maxima remain at termination. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {P R X Y Z : Finset α} {x y : α}
variable {wt : α → ℕ} {e Q N k g : ℕ}

/-- Downward closure in the order induced on P. -/
structure DownIn (P R : Finset α) : Prop where
  sub : R ⊆ P
  closed : ∀ ⦃x y⦄, x ∈ P → y ∈ R → x ≤ y → x ∈ R

omit [DecidableEq α] in
theorem DownIn.refl (P : Finset α) : DownIn P P :=
  ⟨Subset.refl _,fun _ _ hx _ _ => hx⟩

omit [DecidableEq α] in
theorem DownIn.trans (h : DownIn P X) (h' : DownIn X R) : DownIn P R :=
  ⟨h'.sub.trans h.sub,fun _ _ hx hy hxy => h'.closed (h.closed hx (h'.sub hy) hxy) hy hxy⟩

noncomputable def rim (P : Finset α) : Finset α :=
  P.filter fun x => ∀ y ∈ P, x ≤ y → x = y


@[simp] theorem mem_rim : x ∈ rim P ↔ x ∈ P ∧ ∀ y ∈ P, x ≤ y → x = y :=
  mem_filter


theorem rim_sub : rim P ⊆ P := filter_subset _ _


theorem rim_cover (hy : y ∈ P) : ∃ x ∈ rim P, y ≤ x := by
  obtain ⟨x,hx⟩ := exists_maximal (show (above P y).Nonempty from
    ⟨y,mem_above.mpr ⟨hy,le_rfl⟩⟩)
  obtain ⟨hx',hyx⟩ := mem_above.mp hx.1
  refine ⟨x,mem_rim.mpr ⟨hx',?_⟩,hyx⟩
  intro z hz hxz
  exact le_antisymm hxz (hx.2 (mem_above.mpr ⟨hz,hyx.trans hxz⟩) hxz)

theorem remove_rim (h : Z ⊆ rim P) : DownIn P (P \ Z) := by
  refine ⟨sdiff_subset,?_⟩
  intro x y hx hy hxy
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro hz
  have he := (mem_rim.mp (h hz)).2 y hy hxy
  exact hy' (he ▸ hz)

omit [DecidableEq α] [PartialOrder α] in
theorem weight_cap (hQ : 0 < Q) (hZ : Z.card ≤ Q) (h : ∀ x ∈ Z, Q*wt x ≤ N) :
    weight wt Z ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ hQ
  calc
    Q * weight wt Z = ∑ x ∈ Z, Q * wt x := by rw [weight,Finset.mul_sum]
    _ ≤ ∑ _x ∈ Z, N := sum_le_sum h
    _ = Z.card * N := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ Q*N := Nat.mul_le_mul_right _ hZ

structure Sweep (wt : α → ℕ) (e N : ℕ) (P R : Finset α) (k : ℕ) : Prop where
  down : DownIn P R
  total : weight wt P = weight wt R + k*e
  cover : ∀ j ≤ k + N, ∃ X l b, DownIn P X ∧
    weight wt X = weight wt R + l*e ∧ l ≤ k ∧ b ≤ N ∧ j = l+b

omit [DecidableEq α] in
theorem Sweep.zero (wt : α → ℕ) (e N : ℕ) (P : Finset α) : Sweep wt e N P P 0 := by
  refine ⟨DownIn.refl _,by simp,?_⟩
  intro j hj
  exact ⟨P,0,j,DownIn.refl _,by simp,le_rfl,by omega,by simp⟩

omit [DecidableEq α] in
theorem Sweep.prepend (hd : DownIn P X) {m : ℕ} (hw : weight wt P = weight wt X + m*e)
    (hm : m ≤ N) (h : Sweep wt e N X R k) : Sweep wt e N P R (k+m) := by
  have ht : weight wt P = weight wt R + (k+m)*e := by
    rw [hw,h.total,Nat.add_mul,Nat.add_assoc]
  refine ⟨hd.trans h.down,ht,?_⟩
  intro j hj
  by_cases hn : j ≤ k+N
  · obtain ⟨S,l,b,hS,hw',hl,hb,he⟩ := h.cover j hn
    exact ⟨S,l,b,hd.trans hS,hw',by omega,hb,he⟩
  · exact ⟨P,k+m,j-(k+m),DownIn.refl _,ht,le_rfl,by omega,by omega⟩

theorem modular_sweep (P : Finset α) (he : 0 < e) (hQ : 0 < Q)
    (hd : ∀ x ∈ P, e ∣ Q * wt x) (hc : ∀ x ∈ P, Q*wt x ≤ N*e) :
    ∃ R k, Sweep wt e N P R k ∧ (rim R).card < Q := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : (rim P).card < Q
    · exact ⟨P,0,Sweep.zero _ _ _ _,h⟩
    obtain ⟨Z,hZ,hn,hs,hu⟩ := zero_group hQ
      (fun x hx => hd x (rim_sub hx)) (Nat.le_of_not_gt h)
    have hsub := hZ.trans rim_sub
    have hm := weight_cap hQ hs (fun x hx => hc x (hsub hx))
    obtain ⟨m,hweight⟩ := hu
    rw [Nat.mul_comm e m] at hweight
    rw [hweight] at hm
    have hm' := Nat.le_of_mul_le_mul_right hm he
    have hs' : P \ Z ⊂ P := by
      obtain ⟨z,hz⟩ := hn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hsub hz))).2 hz⟩
    obtain ⟨R,k,hk,hk'⟩ := ih _ hs'
      (fun x hx => hd x (sdiff_subset hx)) (fun x hx => hc x (sdiff_subset hx))
    have hw := (weight_sdiff_add wt hsub).symm
    rw [hweight] at hw
    exact ⟨R,k+m,hk.prepend (remove_rim hZ) hw hm',hk'⟩


omit [DecidableEq α] in
theorem Sweep.reverse_cover (h : Sweep wt e N P R k) (j : ℕ) (hj : j ≤ k+N) :
    ∃ X l b, DownIn P X ∧ weight wt P = weight wt X + l*e ∧
      l ≤ k ∧ b ≤ N ∧ j = l+b := by
  obtain ⟨X,l,b,hx,hw,hl,hb,hj'⟩ := h.cover (k+N-j) (by omega)
  refine ⟨X,k-l,N-b,hx,?_,by omega,by omega,by omega⟩
  rw [h.total,hw,Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hl]

theorem Sweep.displacement (h : Sweep wt e N P R k) (he : 0 < e) (hr : (rim R).card < Q)
    {T : ℕ} (hpost : ∀ y ∈ Y, T * e ≤ Q * weight wt (above P y))
    (hdegree : ∀ x ∈ P, (below Y x).card ≤ g) :
    (Y.card - Q*g)*T ≤ Q*g*k := by
  let U := (rim R).biUnion (below Y)
  let Z := Y \ U
  have hz : Z ⊆ Y := sdiff_subset
  have hu : U.card ≤ Q*g := by
    calc
      U.card ≤ ∑ x ∈ rim R, (below Y x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ rim R, g := sum_le_sum fun x hx => hdegree x (h.down.sub (rim_sub hx))
      _ = (rim R).card * g := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ Q*g := Nat.mul_le_mul_right _ hr.le
  have hsize : Y.card - Q*g ≤ Z.card := by
    have hm := card_sdiff_add_card_inter Y U
    have hc : (Y ∩ U).card ≤ U.card := card_le_card inter_subset_right
    dsimp [Z]
    omega
  have hav : ∀ y ∈ Z, above P y ⊆ above (P \ R) y := by
    intro y hy x hx
    obtain ⟨hx,hxy⟩ := mem_above.mp hx
    refine mem_above.mpr ⟨mem_sdiff.mpr ⟨hx,?_⟩,hxy⟩
    intro hR
    obtain ⟨z,hz',hxz⟩ := rim_cover hR
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
      ⟨z,hz',mem_below.mpr ⟨hz hy,hxy.trans hxz⟩⟩)
  have hw : weight wt (P \ R) = k*e := by
    have := weight_sdiff_add wt h.down.sub
    rw [h.total] at this
    omega
  have hsum : (∑ y ∈ Z, weight wt (above P y)) ≤ g*(k*e) := by
    calc
      (∑ y ∈ Z, weight wt (above P y)) ≤ ∑ y ∈ Z, weight wt (above (P \ R) y) :=
        sum_le_sum fun _ hy => weight_mono wt (hav _ hy)
      _ ≤ ∑ y ∈ Y, weight wt (above (P \ R) y) := sum_le_sum_of_subset hz
      _ = ∑ x ∈ P \ R, (below Y x).card * wt x := post_weight _ _ _
      _ ≤ ∑ x ∈ P \ R, g * wt x := sum_le_sum fun x hx =>
        Nat.mul_le_mul_right _ (hdegree x (sdiff_subset hx))
      _ = g*(k*e) := by rw [← Finset.mul_sum,← hw,weight]
  apply Nat.le_of_mul_le_mul_right _ he
  calc
    (Y.card - Q*g)*T*e = (Y.card - Q*g)*(T*e) := Nat.mul_assoc _ _ _
    _ ≤ Z.card * (T*e) := Nat.mul_le_mul_right _ hsize
    _ = ∑ _y ∈ Z, T*e := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ y ∈ Z, Q * weight wt (above P y) :=
      sum_le_sum (fun y hy => hpost y (hz hy))
    _ = Q * ∑ y ∈ Z, weight wt (above P y) := (Finset.mul_sum _ _ _).symm
    _ ≤ Q * (g*(k*e)) := Nat.mul_le_mul_left _ hsum
    _ = Q*g*k*e := by simp only [Nat.mul_assoc]

end Erdos1183.Terminal
