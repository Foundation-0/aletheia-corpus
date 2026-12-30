module

public import AbcConjecture.Foundations.Spectral.PlacedFunctional
import AbcConjecture.Foundations.Spectral.Degeneration.TensorPower
import AbcConjecture.Foundations.Spectral.Degeneration.Tables

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem IsDegen.tensorPow_degeneration_eq_sum (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, IsDegen A e S T → pw n S = ∑ j, tensorImage (B j) (pw n T) := by
  refine ⟨Tell.deg A, fun n => ⟨fun j v a b => (if v = o then (Tell.lag j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (Tell.node j), fun j v hv a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right hv, ha, Polynomial.eval_C, one_mul]
  · simp only [Tell.tensorPow_eq_sum_interpolation h n x, Finset.sum_apply, Tell.tableImage_scalar]

theorem PFun.degen {P : Type} (F : PFun P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : IsDegen A e S T) (y : V → P) : F.val (at' S y) ≤ F.val (at' T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.onePlace S y fun u => hV.elim u, F.onePlace T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.nonneg _
  obtain ⟨D, hD⟩ := IsDegen.tensorPow_degeneration_eq_sum A e o
  refine Tell.le_of_mul_le_add_log D (F.g_nonneg y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.sum_le (fun j => tensorImage (B j) (pw n T)) y (s := F.val (at' (pw n T) y))
    (fun j _ => F.res ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ tensorPow_ne_zero hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def labelExtension₂ {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem tell_relation [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        IsDegen A e (labelExtension₂ S q c T) (kr T (unitOn (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨Tell.onUnit (insert q S) (Tell.tab _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v hv a b => ite_eq_right hv, fun T hT x i hi => ?_⟩
  rw [Tell.sum_onUnit (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [labelExtension₂, h0]
  · rw [Tell.coeff_sum_table hq hs c x (hT _ h0) rfl hi]
    simp only [labelExtension₂, ite_mul, one_mul, zero_mul]

private def tellTo {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem tell_step {P : Type} (F : PFun P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : tellTo S q c T ≠ 0) :
    F.val (at' (tellTo S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (at' T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := tell_relation (Fintype.card M) S hS q hq fun v a => e (c v a)
  have hdeg := F.degen (hA T fun x hx u hu v hv => congrArg e (hc x hx u hu v hv)) y
  have hres : Res (kr (tellTo S q c T) (unitOn (A := M) S)) (labelExtension₂ S q (fun v a => e (c v a)) T) := by
    refine Res.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v hv => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem hv hq)]
    simp only [kr, tellTo, unitOn, labelExtension₂, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.res hres y
  have h2 := F.mul_le T (unitOn (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (unitOn_ne_zero S), F.unitOn_eq] at h1
  rw [F.unitOn_eq, Fintype.card_fin] at h2
  exact h1.trans (hdeg.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem tensorPow_tellTo {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : pw n (tellTo S q c T) z =
      tellTo S q (fun v a i => c v (a i)) (pw n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [tellTo, pw, Fintype.prod_ite_zero, funext_iff, h]

private theorem log_order_le {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem tell_new {P : Type} (F : PFun P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : tellTo S q c T ≠ 0) :
    F.val (at' (tellTo S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (at' T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine Tell.le_of_mul_le_add (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : Res (pw n (tellTo S q c T)) (tellTo S q (fun v a i => c v (a i)) (pw n T)) :=
    Res.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (tensorPow_tellTo S q c T n)
  have hcn : ∀ x, pw n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v hv => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hv
  have h1 := tell_step F (pw n T) y hS hcn hq (hres.ne_zero (tensorPow_ne_zero h0 n))
  have h2 := F.res hres y
  have h3 := mul_le_mul_of_nonneg_left (log_order_le (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_nonneg fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem PFun.party_val_label_extension_le {P : Type} (F : PFun P) {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (at' (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (at' T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (at' (tellTo S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.g_mono fun _ ⟨v, hv⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, hv⟩
  have hcost := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : tellTo S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg _) hcost
  by_cases hq : q ∈ S
  · refine (F.res (Res.sub (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right hcost)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [tellTo, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := tell_new F T y hS hc hq h0
    linarith

end AbcFoundations
