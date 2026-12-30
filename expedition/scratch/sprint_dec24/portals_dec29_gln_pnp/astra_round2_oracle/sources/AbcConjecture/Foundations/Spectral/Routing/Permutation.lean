module

public import AbcConjecture.Foundations.Spectral.PreorderDuality
public import AbcConjecture.Foundations.Spectral.Routing.UnitTensorImage
import AbcConjecture.Foundations.Spectral.Routing.TreeMetricCuts

@[expose] public section

open Finset

namespace AbcFoundations.Spectral.ExpanderRouting

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def along (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem along_intRestriction_wireSystem (π : Equiv.Perm V) :
    IsIntegerRestriction (along π Y) (wireSystem (fun v b => cond b (π v) v) fun _ => Y) := by
  refine IsIntegerRestriction.sub (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, wireSystem, ite_zero_mul_ite_zero, mul_one, along]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases hv : π v = v
  · simp [hv]
  · simp [hv, Ne.symm hv]

omit [DecidableEq V] [Fintype Y] in
theorem tensorPow_along (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : pw n (along π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = along π W x := by
  rw [pw, along]
  simp only [along, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem card_cut_perm (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at hv ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem along_tLe_edges {O : ThresholdClass} (h : ¬ NonTree O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (hexp : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    TensorLeModOne O (along π (Fin (2 ^ β))) (edges en (Fin (2 ^ 4))) := by
  refine TensorLeModOne.of_points integral_edges edges_ne_zero fun F hF => ?_
  refine (F.res (along_intRestriction_wireSystem π).res id).trans (le_trans ?_ (F.res wireSystem_intRestriction_edges.res id))
  have key := d_le_of_cuts h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have hlog : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.wireSystem, hlog, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (card_cut_perm π S)
    have h2 := hexp S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end AbcFoundations.Spectral.ExpanderRouting
