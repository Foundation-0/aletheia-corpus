import Erdos1183.TerminalRows

/-! A recursive loss bound for ideals not covered by a long cube.
Fixing a heavy position, or two comparable positions, costs two
weight units and makes at most three branches. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {F E : Finset (Finset α)} {X Y : Finset α} {x y : α}
variable {wt : α → ℕ} {e A s t : ℕ}

def Varies (F : Finset (Finset α)) (X : Finset α) : Prop :=
  ∀ I ∈ F, ∀ J ∈ F, ∀ ⦃x⦄, x ∈ I → x ∉ J → x ∈ X

def Gap (wt : α → ℕ) (e : ℕ) (X : Finset α) : Prop :=
  ∀ x ∈ X, wt x = e ∨ 2 * e ≤ wt x

omit [DecidableEq α] [PartialOrder α] [Fintype α] in
theorem Gap.sub (h : Gap wt e X) (hY : Y ⊆ X) : Gap wt e Y :=
  fun x hx => h x (hY hx)

omit [DecidableEq α] [PartialOrder α] [Fintype α] in
theorem Varies.sub (h : Varies F X) (hE : E ⊆ F) : Varies E X :=
  fun _ hi _ hj => h _ (hE hi) _ (hE hj)

omit [PartialOrder α] [Fintype α] in
theorem Varies.card (h : Varies F X) : F.card ≤ 2 ^ X.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun I => I ∩ X) ?_ ?_
  · intro I _
    exact mem_powerset.mpr inter_subset_right
  · intro I hi J hj heq
    change I ∩ X = J ∩ X at heq
    ext x
    constructor
    · intro hx
      by_contra hn
      have hx' := mem_inter.mpr ⟨hx,h I hi J hj hx hn⟩
      exact hn (mem_inter.mp (heq ▸ hx' : x ∈ J ∩ X)).1
    · intro hx
      by_contra hn
      have hx' := mem_inter.mpr ⟨hx,h J hj I hi hx hn⟩
      exact hn (mem_inter.mp (heq.symm ▸ hx' : x ∈ I ∩ X)).1

/-- The set of genuine movers in a family. -/
noncomputable def movers (F : Finset (Finset α)) : Finset α :=
  hull (· ∈ F) \ core (· ∈ F)

omit [PartialOrder α] in
theorem varies_movers (F : Finset (Finset α)) : Varies F (movers F) := by
  intro I hi J hj x hx hn
  exact mem_sdiff.mpr ⟨subset_hull (F := (· ∈ F)) hi hx,
    fun h => hn (core_subset (F := (· ∈ F)) hj h)⟩

omit [PartialOrder α] in
theorem Varies.movers_sub (h : Varies F X) : movers F ⊆ X := by
  intro x hx
  obtain ⟨hu,hc⟩ := mem_sdiff.mp hx
  obtain ⟨I,hi,hxi⟩ := mem_hull.mp hu
  obtain ⟨J,hj,hxj⟩ := not_forall.mp (mt mem_core.mpr hc) |>.imp fun _ => not_imp.mp
  exact h I hi J hj hxi hxj

theorem flat_movers_cube (hf : ∀ I ∈ F, IsIdeal I) (h : Flat wt e (movers F)) :
    Cube wt e (core (· ∈ F)) (movers F) := by
  refine ⟨core_ideal hf,disjoint_left.mpr ?_,?_,h.equal⟩
  · intro x hx hx'
    exact (mem_sdiff.mp hx').2 hx
  · intro x y hxy hy
    have hu := hull_ideal hf hxy.le (mem_sdiff.mp hy).1
    by_contra hn
    exact hxy.ne (h.anti (mem_sdiff.mpr ⟨hu,hn⟩) hy hxy.le)

theorem flat_movers_covered (hf : ∀ I ∈ F, IsIdeal I) (h : Flat wt e (movers F))
    (hs : s ≤ (movers F).card) {I : Finset α} (hi : I ∈ F) : Covered wt e s I := by
  refine ⟨_,_,flat_movers_cube hf h,hs,core_subset hi,?_⟩
  intro x hx
  by_cases h : x ∈ core (· ∈ F)
  · exact mem_union.mpr (Or.inl h)
  · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨subset_hull hi hx,h⟩))

omit [Fintype α] in
theorem Gap.pair (hg : Gap wt e X) (hn : ¬ Flat wt e X) :
    ∃ x ∈ X, ∃ y ∈ X, x ≤ y ∧ 2 * e ≤ weight wt {x,y} := by
  by_contra hh
  have he : ∀ x ∈ X, wt x = e := by
    intro x hx
    refine (hg x hx).resolve_right ?_
    intro h
    exact hh ⟨x,hx,x,hx,le_rfl,by simpa [weight] using h⟩
  refine hn ⟨he,?_⟩
  intro x y hx hy hle
  by_contra hne
  exact hh ⟨x,hx,y,hy,hle,by simp [weight,hne,he x hx,he y hy,Nat.two_mul]⟩


omit [DecidableEq α] [PartialOrder α] [Fintype α] in
theorem one_of_three {β : Type*} [DecidableEq β] (A B C : Finset β)
    (P : Finset β → Prop) (ha : P A) (hb : P B) (hc : P C) :
    ∃ E, P E ∧ (A ∪ B ∪ C).card ≤ 3 * E.card := by
  have h₁ := card_union_le A B
  have h₂ := card_union_le (A ∪ B) C
  by_cases h : (A ∪ B ∪ C).card ≤ 3 * A.card
  · exact ⟨A,ha,h⟩
  by_cases h' : (A ∪ B ∪ C).card ≤ 3 * B.card
  · exact ⟨B,hb,h'⟩
  exact ⟨C,hc,by omega⟩

omit [Fintype α] in
theorem Varies.third (hv : Varies F X) (hf : ∀ I ∈ F, IsIdeal I)
    (hle : x ≤ y) :
    ∃ E ⊆ F, Varies E (X \ {x,y}) ∧ F.card ≤ 3 * E.card := by
  let A := F.filter (y ∈ ·)
  let B := F.filter (fun I => x ∈ I ∧ y ∉ I)
  let C := F.filter (x ∉ ·)
  have hc : F ⊆ A ∪ B ∪ C := by
    intro I hi
    by_cases hy : y ∈ I
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,hy⟩))))
    by_cases hx : x ∈ I
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,hx,hy⟩))))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,hx⟩))
  let P := fun E => E ⊆ F ∧ Varies E (X \ {x,y})
  have hp : ∀ E ⊆ F, (∀ I ∈ E, ∀ J ∈ E, x ∈ I → x ∈ J) →
      (∀ I ∈ E, ∀ J ∈ E, y ∈ I → y ∈ J) → P E := by
    intro E hE hx hy
    refine ⟨hE,?_⟩
    intro I hi J hj z hz hn
    refine mem_sdiff.mpr ⟨hv I (hE hi) J (hE hj) hz hn,?_⟩
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact hn (hx _ hi _ hj hz)
    · obtain rfl := mem_singleton.mp h
      exact hn (hy _ hi _ hj hz)
  have hA : P A := hp A (filter_subset _ _)
    (fun _ _ _ hj _ => hf _ (mem_filter.mp hj).1 hle (mem_filter.mp hj).2)
    (fun _ _ _ hj _ => (mem_filter.mp hj).2)
  have hB : P B := hp B (filter_subset _ _)
    (fun _ _ _ hj _ => (mem_filter.mp hj).2.1)
    (fun _ hi _ _ hy => ((mem_filter.mp hi).2.2 hy).elim)
  have hC : P C := hp C (filter_subset _ _)
    (fun _ hi _ _ hx => ((mem_filter.mp hi).2 hx).elim)
    (fun _ hi _ _ hy => ((mem_filter.mp hi).2 (hf _ (mem_filter.mp hi).1 hle hy)).elim)
  obtain ⟨E,⟨he,he'⟩,hcard⟩ := one_of_three A B C P hA hB hC
  exact ⟨E,he,he',(card_le_card hc).trans hcard⟩


omit [PartialOrder α] [Fintype α] in
theorem weight_sdiff_add (wt : α → ℕ) (hY : Y ⊆ X) :
    weight wt (X \ Y) + weight wt Y = weight wt X := by
  rw [weight,weight,weight,← sum_union sdiff_disjoint,sdiff_union_of_subset hY]

omit [DecidableEq α] [Fintype α] in
theorem Flat.weight_eq (h : Flat wt e X) : weight wt X = X.card * e := by
  rw [weight,sum_congr rfl h.equal,sum_const,Nat.nsmul_eq_mul]

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
private theorem shrink_cost {u v : ℕ} (hA : 2 ≤ A) (hu : u ≤ 3*v)
    (hs : 2 ^ (4*A+s) < u^5) : 2 ^ (4*(A-2)+s) < v^5 := by
  by_contra! hv
  apply Nat.not_le_of_gt hs
  calc
    u^5 ≤ (3*v)^5 := Nat.pow_le_pow_left hu _
    _ = 3^5*v^5 := Nat.mul_pow _ _ _
    _ ≤ 2^8 * 2^(4*(A-2)+s) := Nat.mul_le_mul (by decide) hv
    _ = 2^(4*A+s) := by rw [← Nat.pow_add, show 8+(4*(A-2)+s) = 4*A+s by omega]

/-- Near-full count gives a genuinely large cube containing a member.
Its free items are in the original variable set X. -/
theorem dense_cube (he : 0 < e) (hf : ∀ I ∈ F, IsIdeal I)
    (hv : Varies F X) (hg : Gap wt e X) (hw : weight wt X ≤ A * e)
    (hs : 2 ^ (4*A+s) < F.card^5) :
    ∃ I G, Cube wt e I G ∧ G ⊆ X ∧ s < G.card ∧ ∃ J ∈ F, I ⊆ J ∧ J ⊆ I ∪ G := by
  induction A using Nat.strong_induction_on generalizing F X with
  | ind A ih =>
    by_cases h : Flat wt e X
    · have hx := hv.movers_sub
      have hm := h.sub hx
      have hmle : (movers F).card ≤ A := by
        apply Nat.le_of_mul_le_mul_right _ he
        rw [← hm.weight_eq]
        exact (weight_mono wt hx).trans hw
      have hbig : s < (movers F).card := by
        by_contra! hsmall
        apply Nat.not_le_of_gt hs
        calc
          F.card^5 ≤ (2^(movers F).card)^5 := Nat.pow_le_pow_left (varies_movers F).card _
          _ = 2^((movers F).card*5) := (Nat.pow_mul _ _ _).symm
          _ ≤ 2^(4*A+s) := Nat.pow_le_pow_right (by decide) (by omega)
      have hne : F.Nonempty := by
        by_contra hn
        simp [not_nonempty_iff_eq_empty.mp hn] at hs
      obtain ⟨J,hJ⟩ := hne
      refine ⟨_,_,flat_movers_cube hf hm,hx,hbig,J,hJ,core_subset hJ,?_⟩
      intro x hx
      by_cases h : x ∈ core (· ∈ F)
      · exact mem_union.mpr (Or.inl h)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨subset_hull hJ hx,h⟩))
    obtain ⟨x,hx,y,hy,hxy,hw'⟩ := hg.pair h
    obtain ⟨E,hE,hv',hc⟩ := hv.third hf hxy
    have hsub : {x,y} ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
    have hm := weight_sdiff_add wt hsub
    have hA : 2 ≤ A := Nat.le_of_mul_le_mul_right (by omega : 2 * e ≤ A * e) he
    have hw'' : weight wt (X \ {x,y}) ≤ (A-2)*e := by
      have hmul : A * e = (A-2)*e+2*e := by rw [← Nat.add_mul,Nat.sub_add_cancel hA]
      omega
    obtain ⟨I,G,hc',hG,hs',J,hJ,lo,hi⟩ := ih (A-2) (by omega)
      (fun I hi => hf I (hE hi)) hv' (hg.sub sdiff_subset) hw'' (shrink_cost hA hc hs)
    exact ⟨I,G,hc',hG.trans sdiff_subset,hs',J,hE hJ,lo,hi⟩


theorem dense_cube_loss (he : 0 < e) (hf : ∀ I ∈ F, IsIdeal I)
    (hv : Varies F X) (hg : Gap wt e X) (hw : weight wt X ≤ A * e)
    (ht : 5*t ≤ A) (hd : 2^(A-t) < F.card) :
    ∃ I G, Cube wt e I G ∧ G ⊆ X ∧ A < G.card + 5*t ∧
      weight wt (X \ G) ≤ 5*t*e ∧ ∃ J ∈ F, I ⊆ J ∧ J ⊆ I ∪ G := by
  have hs : 2^(4*A+(A-5*t)) < F.card^5 := by
    rw [show 4*A+(A-5*t) = (A-t)*5 by omega, Nat.pow_mul]
    exact Nat.pow_lt_pow_left hd (by decide)
  obtain ⟨I,G,hc,hG,hs',hh⟩ := dense_cube he hf hv hg hw hs
  have hk := weight_sdiff_add wt hG
  rw [hc.flat.weight_eq] at hk
  have hl := Nat.mul_le_mul_right e (show A ≤ G.card + 5*t by omega)
  rw [Nat.add_mul] at hl
  exact ⟨I,G,hc,hG,by omega,by omega,hh⟩

theorem discard_bound (he : 0 < e) (hf : ∀ I ∈ F, IsIdeal I)
    (hv : Varies F X) (hg : Gap wt e X) (hw : weight wt X ≤ A * e)
    (ht : 5*t ≤ A) (hs : s ≤ A + 1 - 5*t)
    (hn : ∀ J ∈ F, ¬ Covered wt e s J) : F.card ≤ 2^(A-t) := by
  by_contra! hd
  obtain ⟨I,G,hc,-,hb,-,J,hJ,hlo,hhi⟩ := dense_cube_loss he hf hv hg hw ht hd
  exact hn J hJ ⟨I,G,hc,by omega,hlo,hhi⟩

/-- Discard at most 2^(A-z) ideals over all near-terminal records.
The hypotheses concern original ideals. Recorded changes of status
must lie outside the final variable set X i. -/
theorem record_discard {ι : Type*} (R : Finset ι) (B : ι → Finset (Finset α))
    (X : ι → Finset α) (d : ι → ℕ) (ok : ℕ → Prop)
    (ho : ∀ i ∈ R, 0 < d i ∧ ok (d i))
    (hb : ∀ i ∈ R, Varies (B i) (X i) ∧ Gap wt (d i) (X i) ∧ weight wt (X i) ≤ A * d i)
    (hf : ∀ I ∈ F, IsIdeal I) (hcov : ∀ I ∈ F, ∃ i ∈ R, I ∈ B i)
    {z p : ℕ} (hr : R.card ≤ 2^p) (ht : 5*(z+p) ≤ A) (hs : s ≤ A+1-5*(z+p)) :
    (F.filter fun J => ¬ ∃ e, ok e ∧ Covered wt e s J).card ≤ 2^(A-z) := by
  let bad := F.filter fun J => ¬ ∃ e, ok e ∧ Covered wt e s J
  have hu : bad ⊆ R.biUnion (fun i => bad ∩ B i) := by
    intro I hi
    obtain ⟨i,hi',hm⟩ := hcov I (mem_filter.mp hi).1
    exact mem_biUnion.mpr ⟨i,hi',mem_inter.mpr ⟨hi,hm⟩⟩
  have hrec : ∀ i ∈ R, (bad ∩ B i).card ≤ 2^(A-(z+p)) := by
    intro i hi
    obtain ⟨hv,hg,hw⟩ := hb i hi
    refine discard_bound (ho i hi).1 ?_ (hv.sub inter_subset_right) hg hw ht hs ?_
    · intro I hI
      exact hf I (mem_filter.mp (mem_inter.mp hI).1).1
    · intro I hI h
      exact (mem_filter.mp (mem_inter.mp hI).1).2 ⟨d i,(ho i hi).2,h⟩
  calc
    bad.card ≤ (R.biUnion fun i => bad ∩ B i).card := card_le_card hu
    _ ≤ ∑ i ∈ R, (bad ∩ B i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ R, 2^(A-(z+p)) := sum_le_sum hrec
    _ = R.card * 2^(A-(z+p)) := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ 2^p * 2^(A-(z+p)) := Nat.mul_le_mul_right _ hr
    _ = 2^(A-z) := by rw [← Nat.pow_add,show p + (A - (z + p)) = A-z by omega]

end Erdos1183.Terminal
