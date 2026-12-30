module

public import AbcConjecture.Foundations.Tiling.FormalSums.FrobeniusInequality

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums
open Flat (V1)

theorem unit_T {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → E2) (z : Fin 2 → M) :
    (WeightedPlacedTensor.unit M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem tot_unit {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → E2) (z) : (WeightedPlacedTensor.unit M y).tot z = 0 := by
  simp [WeightedPlacedTensor.tot, WeightedPlacedTensor.unit]

theorem tot_mul (a b : WeightedPlacedTensor) (z) : (a.mul b).tot z = a.tot (fun v => z (.inl v)) + b.tot fun v => z (.inr v) := by
  have : (a.mul b).tot z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.w0 + b.w0) :=
    congrArg (· + (a.w0 + b.w0)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [WeightedPlacedTensor.tot]
  ring

theorem ex_unit (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : E2) :
    (WeightedPlacedTensor.unit M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (WeightedPlacedTensor.unit M ![p, q]).T ≠ 0 := fun h => by
    have := (unit_T _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [WeightedPlacedTensor.ex, ite_eq_right h0, WeightedPlacedTensor.value_unit_eq_V1_mul_log_card, V1_pair]

namespace Sm
variable {H : Hid} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def copies (J : Type) [Fintype J] (X : Sm H K) : Sm H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section copies
variable {J J' : Type} [Fintype J] [Fintype J'] (X : Sm H K)

omit [Fintype K] in
theorem copies_res (e : J → J') (he : Function.Injective e) : (copies J X).Res (copies J' X) := by
  classical
  exact .of_maps (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem copies_option_res : (copies (Option J) X).Res (X ⊞ copies J X) := by
  classical
  refine .of_maps (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem res_copies_option : (X ⊞ copies J X).Res (copies (Option J) X) := by
  classical
  refine .of_maps (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem ex_copies [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (copies J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : WeightedPlacedTensor := (WeightedPlacedTensor.unit J ![0, !₂[0, h]]).mul (X.toWeightedTensor h s)
  let r : (∀ v, ((copies J X).toWeightedTensor h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (Leg.tuple (x .o).2 (x .z).2 (x .t) fun l => x (.hid l))
  have key : ((copies J X).toWeightedTensor h s).Img b ∧ b.Img ((copies J X).toWeightedTensor h s) := by
    refine img_of_embed r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.hid l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.hid l))]
    · refine Eq.trans ?_ (congrArg (· * _) (unit_T _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨Leg.tuple (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.hid l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := Leg.exists_tuple x
      rw [tot_tuple, tot_mul]
      exact ((congrArg₂ (· + ·) (tot_unit _ _) (tot_tuple X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.ex_le F hG) (key.2.ex_le F hG)).trans ?_
  rw [WeightedPlacedTensor.ex_mul, ex_unit, dist_zero_up hh]
end copies

theorem ex_dbl_le_mul [Nonempty K] (P : Sm H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.dbl K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : WeightedPlacedTensor := (P.toWeightedTensor h h).mul (WeightedPlacedTensor.unit K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.dbl K).toWeightedTensor h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (Leg.tuple (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.hid l)) ![(x .z).2, x .t]
  have key : ((P.dbl K).toWeightedTensor h s).Img b := by
    refine img_of_pull r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.hid l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (unit_T _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := Leg.exists_tuple x
      rw [tot_tuple, tot_mul]
      exact ((congrArg₂ (· + ·) (tot_tuple P h h a c.1.1 c.1.2 x) (tot_unit _ _)).trans (add_zero _)).ge
  refine (key.ex_le F hG).trans_eq ?_
  rw [WeightedPlacedTensor.ex_mul, ex_unit, dist_up hs]

open Classical in
@[reducible] def full (H : Hid) (K : Type) [Fintype K] : Sm H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem le_ex_full [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (full H K).ex F h s G := by
  classical
  have key : (WeightedPlacedTensor.unit K ![0, !₂[0, s]]).Img ((full H K).toWeightedTensor h s) := by
    refine img_of_pull (fun x : Fin 2 → K => Leg.tuple (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (unit_T _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (tot_unit _ _).trans_le (tot_blank (full H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.ex_le F hG)
  rw [ex_unit, dist_zero_up hs]

open Classical in
@[reducible] def pt (H : Hid) (k₀ : K) (g : ℝ) : Sm H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem ex_pt (k₀ : K) (g : ℝ) (hG : 0 < G) : (pt H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : WeightedPlacedTensor := (WeightedPlacedTensor.unit (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, WeightedPlacedTensor.up, WeightedPlacedTensor.unit]
  have hx : ((pt H k₀ g).toWeightedTensor h s).T (Leg.tuple () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.Img ((pt H k₀ g).toWeightedTensor h s) ∧ ((pt H k₀ g).toWeightedTensor h s).Img b := by
    refine img_of_embed (fun _ => Leg.tuple () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := Leg.exists_tuple x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [tot_blank]
      simp [b, WeightedPlacedTensor.tot, WeightedPlacedTensor.up, WeightedPlacedTensor.unit]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.ex_le F hG) (key.1.ex_le F hG)).trans ?_
  rw [WeightedPlacedTensor.ex, ite_eq_right h0, WeightedPlacedTensor.value_up_eq_add, WeightedPlacedTensor.value_unit_eq_V1_mul_log_card]
  simp

theorem ex_le_of_subsingleton (P : Sm H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (img_of_pull (a := P.toWeightedTensor h s) (b := P.toWeightedTensor h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).ex_le F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.hid l) rfl]

end Sm
end AbcFoundations.Tiling.FormalSums
