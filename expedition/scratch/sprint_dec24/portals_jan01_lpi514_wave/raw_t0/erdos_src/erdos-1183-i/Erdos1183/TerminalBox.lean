import Erdos1183.TerminalAnchor
import Erdos1183.TreeCoupling

/-! A moving box with an independent progression available at every
ideal. Freeing an antichain defines a smaller box independent of it. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ} {a e d R Q T : ℕ}
variable {B U C V I J H X Y : Finset α} {x y : α}

structure Valid (B U : Finset α) : Prop where
  lo : IsIdeal B
  hi : IsIdeal U
  sub : B ⊆ U

def Anchor (wt : α → ℕ) (S : Finset ℕ) (B U : Finset α) (a e R : ℕ) : Prop :=
  ∀ I ∈ box B U, row (a + weight wt I) e R ⊆ S

omit [DecidableEq α] in
theorem Valid.lower (h : Valid B U) : B ∈ box B U :=
  mem_box.mpr ⟨h.lo,Subset.refl _,h.sub⟩

omit [DecidableEq α] in
theorem Valid.upper (h : Valid B U) : U ∈ box B U :=
  mem_box.mpr ⟨h.hi,h.sub,Subset.refl _⟩

omit [DecidableEq α] in
theorem box_sub (hl : B ⊆ C) (hu : V ⊆ U) : box C V ⊆ box B U := by
  intro I hi
  obtain ⟨h,hc,hv⟩ := mem_box.mp hi
  exact mem_box.mpr ⟨h,hl.trans hc,hv.trans hu⟩

omit [DecidableEq α] in
theorem Anchor.restrict (h : Anchor wt S B U a e R) (hl : B ⊆ C) (hu : V ⊆ U) :
    Anchor wt S C V a e R :=
  fun I hi => h I (box_sub hl hu hi)

theorem Valid.add_down (h : Valid B U) (hx : DownIn (U \ B) X) : B ∪ X ∈ box B U := by
  refine mem_box.mpr ⟨?_,subset_union_left,union_subset h.sub (hx.sub.trans sdiff_subset)⟩
  intro x y hxy hy
  by_cases hxb : x ∈ B
  · exact mem_union.mpr (Or.inl hxb)
  rcases mem_union.mp hy with hy | hy
  · exact (hxb (h.lo hxy hy)).elim
  have hxu := h.hi hxy (mem_sdiff.mp (hx.sub hy)).1
  exact mem_union.mpr (Or.inr (hx.closed (mem_sdiff.mpr ⟨hxu,hxb⟩) hy hxy))

omit [PartialOrder α] [Fintype α] in
theorem weight_union (wt : α → ℕ) (hd : Disjoint I J) :
    weight wt (I ∪ J) = weight wt I + weight wt J := sum_union hd

theorem Anchor.light (h : Anchor wt S B U a e R) (hv : Valid B U) (he : 0 < e)
    (hd : ∀ x ∈ U \ B, e ∣ wt x) (hw : ∀ x ∈ U \ B, wt x ≤ R*e) :
    ∃ k, weight wt (U \ B) = k*e ∧ row (a + weight wt B) e (k+R) ⊆ S := by
  apply fill_light (U \ B) he hd hw
  intro X hx
  have hu := h _ (hv.add_down hx)
  have hdis : Disjoint B X :=
    disjoint_left.mpr fun x hb hx' => (mem_sdiff.mp (hx.sub hx')).2 hb
  rwa [weight_union _ hdis,← Nat.add_assoc] at hu

noncomputable def upSet (H : Finset α) : Finset α :=
  univ.filter fun x => ∃ y ∈ H, y ≤ x

omit [DecidableEq α] in
@[simp] theorem mem_upSet : x ∈ upSet H ↔ ∃ y ∈ H, y ≤ x := by
  simp [upSet]

omit [DecidableEq α] in
theorem sub_upSet : H ⊆ upSet H :=
  fun x hx => mem_upSet.mpr ⟨x,hx,le_rfl⟩

noncomputable def floorBox (B H : Finset α) : Finset α :=
  B ∪ predSet H

noncomputable def ceilBox (U H : Finset α) : Finset α :=
  U \ upSet H

theorem floor_sub : B ⊆ floorBox B H := subset_union_left
theorem ceil_sub : ceilBox U H ⊆ U := sdiff_subset

theorem Valid.free (h : Valid B U) (ha : Anti H) (hs : H ⊆ U \ B) :
    Valid (floorBox B H) (ceilBox U H) := by
  refine ⟨h.lo.union ?_,?_,?_⟩
  · intro x y hxy hy
    obtain ⟨z,hz,hyz⟩ := mem_predSet.mp hy
    exact mem_predSet.mpr ⟨z,hz,hxy.trans_lt hyz⟩
  · intro x y hxy hy
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨h.hi hxy hy,?_⟩
    intro hx
    obtain ⟨z,hz,hzx⟩ := mem_upSet.mp hx
    exact hy' (mem_upSet.mpr ⟨z,hz,hzx.trans hxy⟩)
  · intro x hx
    rcases mem_union.mp hx with hb | hp
    · refine mem_sdiff.mpr ⟨h.sub hb,?_⟩
      intro hx
      obtain ⟨y,hy,hyx⟩ := mem_upSet.mp hx
      exact (mem_sdiff.mp (hs hy)).2 (h.lo hyx hb)
    · obtain ⟨y,hy,hxy⟩ := mem_predSet.mp hp
      refine mem_sdiff.mpr ⟨h.hi hxy.le (mem_sdiff.mp (hs hy)).1,?_⟩
      intro hx
      obtain ⟨z,hz,hzx⟩ := mem_upSet.mp hx
      exact (hzx.trans_lt hxy).ne (ha hz hy (hzx.trans hxy.le))

theorem free_disj (hi : I ∈ box (floorBox B H) (ceilBox U H)) : Disjoint I H :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((mem_box.mp hi).2.2 hx)).2 (sub_upSet hy)

theorem free_add (hs : H ⊆ U \ B) (hi : I ∈ box (floorBox B H) (ceilBox U H))
    (hx : X ⊆ H) : I ∪ X ∈ box B U := by
  obtain ⟨hj,hl,hu⟩ := mem_box.mp hi
  refine mem_box.mpr ⟨?_,floor_sub.trans (hl.trans subset_union_left),
    union_subset (hu.trans ceil_sub) (hx.trans (hs.trans sdiff_subset))⟩
  intro x y hxy hy
  rcases mem_union.mp hy with hy | hy
  · exact mem_union.mpr (Or.inl (hj hxy hy))
  · rcases hxy.eq_or_lt with h | h
    · exact mem_union.mpr (Or.inr (h.symm ▸ hy))
    · exact mem_union.mpr (Or.inl (hl (mem_union.mpr (Or.inr
        (mem_predSet.mpr ⟨y,hx hy,h⟩)))))

theorem free_cube (hi : I ∈ box (floorBox B H) (ceilBox U H)) (hf : Flat wt d H) :
    Cube wt d I H := by
  refine ⟨(mem_box.mp hi).1,free_disj hi,?_,hf.equal⟩
  intro x y hxy hy
  exact (mem_box.mp hi).2.1 (mem_union.mpr (Or.inr (mem_predSet.mpr ⟨y,hy,hxy⟩)))


theorem Apart.stays (ha : Apart X H) (hx : X ⊆ U \ B) :
    X ⊆ ceilBox U H \ floorBox B H := by
  intro x h
  obtain ⟨hu,hb⟩ := mem_sdiff.mp (hx h)
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,?_⟩,?_⟩
  · intro hx'
    obtain ⟨y,hy,hyx⟩ := mem_upSet.mp hx'
    exact ha h hy (Or.inr hyx)
  · intro hx'
    rcases mem_union.mp hx' with h' | h'
    · exact hb h'
    obtain ⟨y,hy,hxy⟩ := mem_predSet.mp h'
    exact ha h hy (Or.inl hxy.le)

theorem Peaks.residual (hp : Peaks wt d I H) (hi : I ∈ box B U) (hs : H ⊆ U \ B) :
    I \ H ∈ box (floorBox B H) (ceilBox U H) := by
  obtain ⟨_,hl,hu⟩ := mem_box.mp hi
  refine mem_box.mpr ⟨hp.remove,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_sdiff.mpr ⟨hl hx,fun hy => (mem_sdiff.mp (hs hy)).2 hx⟩
    obtain ⟨y,hy,hxy⟩ := mem_predSet.mp hx
    exact hp.cube.base hxy hy
  · intro x hx
    obtain ⟨hxi,hxh⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hu hxi,?_⟩
    intro h
    obtain ⟨y,hy,hyx⟩ := mem_upSet.mp h
    exact hxh (hp.maximal hy hxi hyx ▸ hy)

theorem initial_anchor (h : ∀ I ∈ box B U, weight wt I ∈ S)
    (hs : H ⊆ U \ B) (hf : Flat wt d H) :
    Anchor wt S (floorBox B H) (ceilBox U H) 0 d H.card := by
  intro I hi z hz
  rw [Nat.zero_add] at hz
  obtain ⟨i,hi',rfl⟩ := mem_row.mp hz
  obtain ⟨X,hx,hx'⟩ := exists_subset_card_eq hi'
  have hm := h _ (free_add hs hi hx)
  rw [weight_union _ ((free_disj hi).mono_right hx),(hf.sub hx).weight_eq,hx'] at hm
  exact hm

theorem Anchor.column (h : Anchor wt S B U a e R)
    (hs : H ⊆ U \ B) (hf : Flat wt d H) {q : ℕ} (heq : d = q * e) (hr : q ≤ R) :
    Anchor wt S (floorBox B H) (ceilBox U H) a e (H.card*q + R) := by
  intro I hi
  apply row_columns hr
  intro i hi'
  obtain ⟨X,hx,hx'⟩ := exists_subset_card_eq hi'
  have hm := h _ (free_add hs hi hx)
  rw [weight_union _ ((free_disj hi).mono_right hx),(hf.sub hx).weight_eq,hx',heq,
    ← Nat.add_assoc,← Nat.mul_assoc] at hm
  exact hm

theorem Anchor.refined (h : Anchor wt S B U a e R)
    (hs : H ⊆ U \ B) {u : ℕ} (he : 0 < e) (hQ : 0 < Q) (hu : e ∣ Q*u)
    (hH : H.card = Q) (hw : ∀ x ∈ H, wt x ≡ u [MOD e])
    (ht : ∀ x ∈ H, wt x ≤ T*e) (hr : Q*T ≤ R) :
    Anchor wt S (floorBox B H) (ceilBox U H)
      (a + Q*T*e) (Nat.gcd e u) ((R-Q*T)*(e/Nat.gcd e u)) := by
  intro I hi
  have hdiv := Nat.div_mul_cancel (Nat.gcd_dvd_left e u)
  rw [Nat.add_right_comm a]
  refine row_refine he hQ hu hdiv.symm hH hw ht hr ?_
  intro X hx
  have hm := h _ (free_add hs hi hx)
  rw [weight_union _ ((free_disj hi).mono_right hx),← Nat.add_assoc] at hm
  exact hm

omit [DecidableEq α] in
theorem Anchor.cap (h : Anchor wt S B U a e R) (hv : Valid B U)
    {A : ℕ} (hc : RowBound S e A) : R ≤ A :=
  hc (h B hv.lower)

end Erdos1183.Terminal
