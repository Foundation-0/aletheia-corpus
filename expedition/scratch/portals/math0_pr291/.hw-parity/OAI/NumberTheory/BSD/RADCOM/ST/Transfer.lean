module

public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transfer log-window densities down finite quotients. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chebot

open Filter MeasureTheory Topology
open scoped Classical

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

def hits (f : Nat.Primes → G) (g : G) (p : Nat.Primes) : ℝ :=
  ∑ x : G, if x⁻¹ * f p * x = g then pWeight p else 0

lemma hits_nonneg (f : Nat.Primes → G) (g : G) (p) : 0 ≤ hits f g p :=
  Finset.sum_nonneg fun _ _ => by split <;> simp [(pWeight_pos p).le]

lemma total (f : Nat.Primes → G) (p) :
    ∑ g, hits f g p = Fintype.card G * pWeight p := by
  unfold hits
  rw [Finset.sum_comm]
  simp

/-- Choose one representative per fiber. -/
private def split (r : H →* G) (hr : Function.Surjective r) : H ≃ G × r.ker where
  toFun h := (r h, ⟨h * (hr (r h)).choose⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (hr _).choose_spec, mul_inv_cancel]⟩)
  invFun y := y.2.val * (hr y.1).choose
  left_inv h := inv_mul_cancel_right _ _
  right_inv := by
    rintro ⟨g,k⟩
    have e : r (k.val * (hr g).choose) = g := by
      rw [map_mul, MonoidHom.mem_ker.mp k.prop, one_mul, (hr g).choose_spec]
    exact Prod.ext e (Subtype.ext (by dsimp; rw [e, mul_inv_cancel_right]))

variable {f : Nat.Primes → G} {t : Nat.Primes → H}

private lemma fibers (r : H →* G) (hr : Function.Surjective r)
    (comm : ∀ p, r (t p) = f p) (g : G) (p : Nat.Primes) :
    ∑ k : r.ker, hits t ((split r hr).symm (g,k)) p =
      (Nat.card r.ker : ℝ) * hits f g p := by
  let e := split r hr
  have ev (x : H) : (e x).1 = r x := rfl
  unfold hits
  rw [Finset.sum_comm]
  have reduce (y : H) :
      (∑ k : r.ker, if y = e.symm (g,k) then pWeight p else 0) =
      if r y = g then pWeight p else 0 := by
    simp_rw [← Equiv.apply_eq_iff_eq e, Equiv.apply_symm_apply,
      Prod.ext_iff, ev]
    simp [ite_and]
  change (∑ x : H, ∑ k : r.ker, if x⁻¹ * t p * x = e.symm (g,k) then pWeight p else 0) = _
  simp_rw [reduce, map_mul, map_inv, comm]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Nat.card_eq_fintype_card, Finset.mul_sum]
  have he (g : G) (k : r.ker) : r (e.symm (g,k)) = g := by rw [← ev, e.apply_symm_apply]
  simp [he]

/-- At most one missing element in a fiber costs at most one unit of density. -/
lemma approximate (r : H →* G) (hr : Function.Surjective r) (bad : H → Prop)
    (comm : ∀ p, r (t p) = f p)
    (unique : ∀ h k, bad h → bad k → r h = r k → h = k)
    (good : ∀ h, ¬ bad h → LogDensity (hits t h) 1)
    (g : G) :
    ∃ (m : ℝ) (w : Nat.Primes → ℝ), (Nat.card r.ker : ℝ) - 1 ≤ m ∧
      LogDensity w m ∧ ∀ p, w p ≤ (Nat.card r.ker : ℝ) * hits f g p := by
  let lift (k : r.ker) := (split r hr).symm (g,k)
  let S := Finset.univ.filter (fun k => ¬bad (lift k))
  refine ⟨_,_,?_,LogDensity.sum (t := S) (fun k hk => good _ (Finset.mem_filter.mp hk).2),?_⟩
  · have small : (Finset.univ.filter fun k => bad (lift k)).card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {a b} ha hb => ?_
      have proj (k : r.ker) : r (lift k) = g := by
        exact congrArg Prod.fst ((split r hr).apply_symm_apply (g,k))
      have eq := unique _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        ((proj a).trans (proj b).symm)
      exact (Prod.mk.inj ((split r hr).symm.injective eq)).2
    have size := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun k => bad (lift k))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, sub_le_iff_le_add, Nat.card_eq_fintype_card]
    rw [Finset.card_univ] at size
    exact_mod_cast (show Fintype.card r.ker ≤ S.card + 1 by unfold S; omega)
  · intro p
    rw [← fibers r hr comm g p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      hits_nonneg _ _ _

/-- The lower bounds on each class sum to the total mass. Thus none
can be strict, even if they were obtained from different quotients. -/
lemma exact_density (pnt : LogDensity pWeight 1)
    (h : ∀ g : G, ∀ N : ℕ, ∃ (k m : ℝ) (w : Nat.Primes → ℝ),
      N < k ∧ k - 1 ≤ m ∧ LogDensity w m ∧ ∀ p, w p ≤ k * hits f g p)
    (g : G) : LogDensity (hits f g) 1 := by
  intro s hm hb h0
  rw [mul_one]
  let v := volume.real s
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  let A (i : G) (x : ℝ) := ∑ p ∈ logWindow x s, hits f i p
  have lower (i : G) (d : ℝ) (hd : d < v) : ∀ᶠ x in atTop, d < A i x := by
    obtain ⟨N,hN⟩ := exists_nat_gt (v / (v - d))
    obtain ⟨k,m,w,hk,hl,hw,he⟩ := h i N
    have kp : 0 < k := (Nat.cast_nonneg N).trans_lt hk
    have lt := (div_lt_iff₀ (sub_pos.mpr hd)).mp (hN.trans hk)
    have b : k * d < v * m := by nlinarith only [lt, mul_le_mul_of_nonneg_left hl hv]
    filter_upwards [(hw hm hb h0).eventually (lt_mem_nhds b)] with x hx
    apply (mul_lt_mul_iff_right₀ kp).mp
    apply lt_of_lt_of_le hx
    unfold A
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => he p)
  refine tendsto_order.mpr ⟨lower g, fun b hb' => ?_⟩
  let n : ℝ := Fintype.card G
  have hp : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have sum : Tendsto (fun x => ∑ i, A i x) atTop (𝓝 (n * v)) := by
    have u := (pnt hm hb h0).const_mul n
    rw [mul_one] at u
    refine u.congr fun x => ?_
    unfold A
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (total f _).symm
  let d := v - (b-v)/n
  have hd : d < v := sub_lt_self _ (div_pos (sub_pos.mpr hb') hp)
  have eq : n * d = n * v - (b-v) := by
    unfold d
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  have ht : n * v < n * d + (b - d) := by rw [eq]; linarith
  filter_upwards [sum.eventually (gt_mem_nhds ht), eventually_all.mpr fun i => lower i d hd]
    with x hx hi
  change A g x < b
  by_contra! hge
  have he : ∑ i : G, (d + if g = i then b - d else 0) ≤ ∑ i, A i x := by
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · subst i; linarith
    · simpa using (hi i).le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)] at he
  exact hx.not_ge he

end OAI.NumberTheory.BSD.RADCOM.Chebot
