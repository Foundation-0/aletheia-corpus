import Foundations.PovedaFactor

/-! Smallness in the actual tower extension. The whole roster of
representatives with bounded codomain lies below the next cut.
Its labels cover the corresponding image by the tower embedding. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Foundation
variable (w : Founded M κ g)

include w in
theorem small_order (l : κ < δ) (sc : SupercompactIn M δ) :
    space M κ ∈ rankIn M δ ∧ Tower.order M κ ∈ rankIn M δ := by
  have m := w.model.1
  have hk := rankIn_iff.mpr ⟨m.rank_mem w.card.2.1.1,(rankIn_le _ _).trans_lt l⟩
  have p := Cross.subset_in hk w.forcing.order.conditions
    (show space M κ ⊆ rankIn M κ from sep_subset)
  exact ⟨p,Cross.subset_in ((Magidor.cut m sc).product p p) w.forcing.order.order w.forcing.order.domain⟩

include w in
theorem small_roster (l : κ < δ) (sc : SupercompactIn M δ) (hb : B ∈ rankIn M δ) :
    roster M κ B ∈ rankIn M δ := by
  have m := w.model.1
  have d := Magidor.cut m sc
  have hk := rankIn_iff.mpr ⟨m.rank_mem w.card.2.1.1,(rankIn_le _ _).trans_lt l⟩
  have a : Samples M κ ∈ rankIn M δ := by
    unfold Samples
    rw [Cross.same d hk]
    exact countable_in d hk
  have z := d.power _ (d.product a hb)
  rw [Simulation.power_eq (d.product a hb)] at z
  exact Cross.subset_in (d.product hk z) (roster_mem m w.card (low hb)) (by
    unfold roster filterPairs; exact sep_subset)

theorem value_list (hb : B ∈ M) (t : B.IsTransitive) (n : B.Nonempty)
    (hd : D ∈ M) (s : D ⊆ w.map B) :
    Limit.Packing.Lists (extension M g) (roster M κ B) D := by
  let S := roster M κ B
  let R := diagram M κ g B
  let V := extension M g
  let F := filterPairs (prod S D) (Label V S R)
  have m := w.forcing.zf w.gen
  have r := w.toRun.diagram_mem hb
  have a := w.forcing.ground w.gen (roster_mem w.model.1 w.card hb)
  have d := w.forcing.ground w.gen hd
  have h : F ∈ V := by
    have q : InModel V ![S,R] := by intro i; fin_cases i; exact a; exact r
    let j := fun i : Fin 2 => some (some (some i))
    apply table_mem m (m.product a d) _ q _
      (fun W u => Label W (u (j 0)) (u (j 1)) (u (some none)) (u none))
    · unfold Foundation.Label Foundation.Labels
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  refine ⟨_,h,?_,?_⟩
  · intro x y z p q
    obtain ⟨k,e⟩ := pair_filterPairs.mp p
    obtain ⟨l,f⟩ := pair_filterPairs.mp q
    exact Label.unique m (pair_mem_prod.mp k).1 (m.trans _ d (pair_mem_prod.mp k).2)
      (m.trans _ d (pair_mem_prod.mp l).2) e f
  intro x hx
  obtain ⟨f,k,rfl⟩ := w.from_bound hb n (s hx)
  have y := k.mem w.model.1 w.card
  exact ⟨_,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y,hx⟩,(w.label hb t n k).2⟩⟩

theorem not_covered (unb : UnboundedSupercompacts M) (l : κ < δ)
    (sc : SupercompactIn M δ) (hb : B ∈ rankIn M δ) (t : B.IsTransitive) :
    ¬ δ.toZFSet ⊆ w.map B := by
  intro sub
  have m := w.model
  have b := w.forcing
  have v := b.zfc w.gen m.2
  obtain ⟨hp,hr⟩ := small_order w l sc
  have sv := supercompact_preserved b w.gen unb sc
    (max_lt (rankIn_iff.mp hp).2 (rankIn_iff.mp hr).2)
  have h := b.ground w.gen (low (small_roster w l sc hb))
  have r := rankIn_iff.mpr ⟨h,(rankIn_iff.mp (small_roster w l sc hb)).2⟩
  have n : B.Nonempty := by
    have c : Expressible (fun _ (v : Fin 1 → Z) => ∃ x ∈ v 0, x = x) := by firstOrder
    obtain ⟨x,hx,_⟩ := (c.transfer w.elem m.1.trans w.trans ![B]
      (by intro i; fin_cases i; exact low hb)).mpr
        ⟨_,sub (Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1),rfl⟩
    exact ⟨_,hx⟩
  have q := value_list w (low hb) t n sc.2.1.1 sub
  have ne : (roster M κ B).Nonempty := by
    obtain ⟨_,y,_⟩ := q.choose_spec.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1)
    exact ⟨_,y⟩
  obtain ⟨β,u,F,hf,f⟩ := Sealing.small_onto v sv r ne
  have p : Limit.Packing.Lists (extension M g) β.toZFSet (roster M κ B) :=
    ⟨_,hf,isFunc_unique f.1,f.2⟩
  have hd := sv.2.1.1
  have hβ := v.1.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr u)
  exact (p.chain q v.1 hβ h hd).contra v.1 sv.2.1 u

end
end UniversalDet.Foundations.Poveda
