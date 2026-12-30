module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.RandomExtension
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Defs
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.Statements

@[expose] public section

namespace SpectralPoints
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X] [Fintype Y]
  {φ : BundledTensor K V → ℝ}

lemma Sp.pointwise_mul_le (h : Sp φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (tn F) ≤ 2 ^ a)
    (hb : φ (tn G) ≤ 2 ^ b) : φ (tn fun x => F x * G x) ≤ 2 ^ (a + b) := by
  refine (h.sub (T := kr F G) (fun _ s => (s, s)) fun _ => rfl).trans ?_
  rw [h.mul', Real.rpow_add two_pos]; exact mul_le_mul ha hb (h.nonneg _) (by positivity)
lemma Sp.eq_le (h : Sp φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (tn fun x => ind (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa only [sum_ind] using h.rank hr u v (fun s i => ind (f s = i)) fun s i => ind (i = g s)

open Classical in
lemma cuts (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn g0 gs gt
  rcases ({p : V × V | g p.1 p.2 ≠ 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]; exact (map_zero L).ge
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have θ0 : 0 < g a b := (g0 ..).lt_of_ne' h1
  have tr : ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gt ..)
  have ge : ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (gs .. ▸ p) q).ne'
  have := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => by split_ifs with q; exacts [sub_nonneg.2 (ge q.1 q.2), by simp [g0]])
    (fun u v => by simp only [gs u v, and_comm]) fun u v w => by
      have := gt u v w; have := g0 u v; have := g0 v w; have := g0 u w
      have := @tr a u v; have := @ge u w
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  · refine (add_nonneg this (mul_nonneg θ0.le (hL fun u => 0 < g a u))).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  · rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      rw [e, if_neg fun q => (θ0.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · simpa [θ0, tr θ0 (gs .. ▸ θ0)] using q (x := (a, b)) (by simpa using h1)

noncomputable def ν' (T : (V → Y) → K) (U : BundledTensor K V) : ℝ :=
  (sInf {J | SumOf (fun S => Res S T) J U.f} : ℕ)
lemma ν'_mem {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : BundledTensor K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ SumOf (fun S => Res S T) J U.f := by
  classical
  refine ⟨_, rfl, Nat.sInf_mem (s := {J | SumOf (fun S => Res S T) J U.f})
    ⟨_, SumOf.of (P := fun S => Res S T) (fun y x => if x = y then U.f y else 0) (fun y => ?_) rfl
      (by ext x; simp)⟩⟩
  convert delta_res U.f y T t ht
lemma ν'_le {T : (V → Y) → K} {J} {U : BundledTensor K V} (h : SumOf (fun S => Res S T) J U.f) :
    ν' T U ≤ J := Nat.cast_le.2 (Nat.sInf_le h)
lemma ν'_gauge {T : (V → Y) → K} {t} (ht : T t ≠ 0) : Gauge (ν' T) where
  mono S U := by
    rintro ⟨A, hA⟩
    obtain ⟨J, e, t, h, hT⟩ := ν'_mem ht U
    rw [e]
    refine ν'_le ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * t i y,
      fun i => Res.trans ⟨A, fun _ => rfl⟩ (h i), funext fun x => ?_⟩
    simp only [hA, hT, Finset.sum_apply, mul_sum]; exact sum_comm
  add X _ F G := by
    obtain ⟨J, e, h⟩ := ν'_mem ht (tn F); obtain ⟨J', e', h'⟩ := ν'_mem ht (tn G)
    rw [e, e', ← Nat.cast_add]; exact ν'_le (h.add h')
  zero X _ := le_antisymm (by simpa using ν'_le (J := 0) ⟨default, fun i => i.elim0, by simp⟩)
    (Nat.cast_nonneg _)

theorem dual (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, Sp φ → φ (tn S) ≤ φ (tn T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ SumOf (fun R => Res R (pw m T)) J (pw m S) := by
  by_contra h
  have ne : ∀ m, pw m T (fun v _ => t v) ≠ 0 := fun m => by simp [pw, ht]
  let p : ℕ → BundledTensor K V → ℝ := fun m => ((2:ℝ) ^ m)⁻¹ • fun W => ν' (pw m T) (tn (pw m S) * W)
  have hp : ∀ m, p m ∈ {ψ | Gauge ψ} := fun m =>
    gauge_cone.smul _ (gauge_cone.tr _ (ν'_gauge (ne m)) _) _ (by positivity)
  have h1 : ∀ m, 1 ≤ p (m + 1) 1 := fun m => by
    obtain ⟨J, e, hW⟩ := ν'_mem (ne (m + 1)) (tn (pw (m + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [gauge_cone.one _ (ν'_gauge (ne _)), e, le_inv_mul_iff₀ (by positivity), mul_one]
    exact le_of_not_ge fun hc => h ⟨m + 1, J, by omega, by exact_mod_cast hc, hW⟩
  have step : ∀ m (W : BundledTensor K V), ν' (pw (m + 1) T) (tn (pw (m + 1) S) * (tn T * W)) ≤
      ν' (pw m T) (tn (pw m S) * (tn S * W)) := fun m W => by
    refine ((ν'_gauge (ne _)).sub (S := kr _ (kr T W.f)) (T := kr T (kr (pw m S) (kr S W.f)))
      (fun _ s => (s.2.1, Fin.tail s.1, s.1 0, s.2.2)) fun x => by
        simp only [kr, pw, Fin.prod_univ_succ, Fin.tail]; ring).trans ?_
    obtain ⟨J, e, t, ht, hW⟩ := ν'_mem (ne m) (tn (pw m S) * (tn S * W))
    rw [e]
    refine ν'_le ⟨fun i => kr T (t i), fun i => ((Res.refl _).mul (ht i)).trans (Res.sub'
      (fun _ z => Fin.cons z.1 z.2) fun x => by simp [pw, kr, Fin.prod_univ_succ]),
      funext fun x => ?_⟩
    have := congrFun hW fun v => (x v).2
    simp only [Finset.sum_apply, kr, ← mul_sum] at this ⊢
    rw [← this]; rfl
  obtain ⟨f, hf, f1, hR⟩ := gauge_cone.lim {r | ∃ W, r = (2, tn T * W, 1, tn S * W)}
      (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [(hp 0).nonneg 1]
    refine ⟨_, gauge_cone.sum p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have a1 : ∀ m ∈ range N, 2 * p (m + 1) (tn T * W) ≤ p m (tn S * W) := fun m _ => by
      simp only [p, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show (2:ℝ) * (2 ^ (m + 1))⁻¹ = (2 ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (step m W) (by positivity)
    have a2 := sum_le_sum a1
    have a3 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN; nlinarith
    have a4 := mul_le_mul_of_nonneg_left a3 ((hp 0).nonneg (tn T * W))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [(hp N).nonneg (tn S * W)]
  obtain ⟨φ, hφ, G⟩ := Gauge.sp hf f1 {(2, tn T, 1, tn S)} (by rintro _ rfl W; exact hR _ ⟨W, rfl⟩)
  have := G _ rfl
  simp only at this
  linarith [H φ hφ, hφ.one_le T t ht]

omit [Fintype X] in
lemma Res.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, Res (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    Res (∑ t, S t) T := by
  choose A hA using h
  refine Res.trans ⟨fun v x z => A z.1 v x z.2, fun x => ?_⟩ (Res.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma' fun t (y : V → Z t) => (∏ v, A t v (x v) (y v)) * T fun v => g v ⟨t, y v⟩]
  refine Fintype.sum_of_injective (fun q v => ⟨q.1, q.2 v⟩) ?_ _ _
    (fun z hz => by_contra fun hc => hz ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl : t = t' := congrArg Sigma.fst (congrFun e default)
    exact congrArg _ (funext fun v => by simpa using congrFun e v)
  · have := H z (right_ne_zero_of_mul hc)
    exact ⟨⟨_, fun v => cast (congrArg Z (this v)) (z v).2⟩,
      funext fun v => Sigma.ext (this v).symm (cast_heq ..)⟩

end SpectralPoints
