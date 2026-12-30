import ZilberPink.Siegel.IdealDenominators.IdealTraceForm

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.IntegralMatrixEigenvalues
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

structure IsScaledTraceProjector (H : Submodule ℝ (Matrix n n ℝ)) (N : ℝ) (e : Matrix (n × n) (n × n) ℝ) : Prop where
  mem : ∀ x, ap e x ∈ H
  id : ∀ x ∈ H, ap e x = N • x
  sym : ∀ x y, (ap e x * y).trace = (x * ap e y).trace

theorem le_of_sq {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) : a ≤ c := by
  rcases ha.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  · rwa [← h0]

variable {st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} {b : n × n → Matrix n n ℝ}

theorem Inv.proj (I : Inv st b) {H : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} {e : Matrix (n × n) (n × n) ℝ}
    (he : IsScaledTraceProjector H N e) (hst : ∀ x ∈ H, st x ∈ H) (x : Matrix n n ℝ) :
    (ap e x * st (ap e x)).trace ≤ N ^ 2 * (x * st x).trace := by
  refine le_of_sq (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
  have h1 : (ap e x * st (ap e x)).trace = N * (x * st (ap e x)).trace := by
    rw [he.sym, he.id _ (hst _ (he.mem x)), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (I.cs _ _) (sq_nonneg _)

theorem Inv.br (I : Inv st b) (a x : Matrix n n ℝ) :
    ((a * x - x * a) * st (a * x - x * a)).trace ≤ 4 * (a * st a).trace * (x * st x).trace := by
  have h1 := I.sub a x
  have h2 := I.sub x a
  have h3 := I.nn (a * x + x * a)
  generalize a * x = u at *
  generalize x * a = w at *
  simp only [map_sub, map_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add] at *
  linarith

theorem Inv.par (a c : ℝ) (x y : Matrix n n ℝ) :
    ((a • x - c • y) * st (a • x - c • y)).trace + ((c • x + a • y) * st (c • x + a • y)).trace =
      (a ^ 2 + c ^ 2) * ((x * st x).trace + (y * st y).trace) := by
  simp only [map_sub, map_add, map_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem Inv.kill_le (I : Inv st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : IsScaledTraceProjector M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (x y : Matrix n n ℝ) :
    (ad x * ad y * p).trace ^ 2 ≤
      (4 * Fintype.card (n × n)) ^ 2 * ((x * st x).trace * (y * st y).trace) := by
  rw [I.tr]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h : ∀ q : n × n, (ap (ad x * ad y * p) (b q) * st (b q)).trace ^ 2 ≤
      16 * ((x * st x).trace * (y * st y).trace) := by
    intro q
    refine (I.cs _ _).trans ?_
    rw [I.one, mul_one, ap_mul, ap_mul, ap_ad, ap_ad]
    have h1 := I.proj hp hst (b q)
    rw [I.one] at h1
    have h2 := I.br y (ap p (b q))
    have h3 := I.nn x
    have h4 := I.nn y
    refine (I.br _ _).trans ?_
    have h5 : ((y * ap p (b q) - ap p (b q) * y) * st (y * ap p (b q) - ap p (b q) * y)).trace ≤
      4 * (y * st y).trace := h2.trans (by nlinarith)
    nlinarith
  have h' := Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => h q
  rw [nsmul_eq_mul, Finset.card_univ] at h'
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem Inv.kill_def (I : Inv st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : IsScaledTraceProjector M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (hbr : ∀ a ∈ M, ∀ z ∈ M, a * z - z * a ∈ M)
    (hperf : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (x : Matrix n n ℝ) (hx : x ∈ M) (h : (ad x * ad (st x) * p).trace = 0) : x = 0 := by
  have h1 : ∀ y, (ap (ad x * ad (st x) * p) y * st y).trace =
      (ap (ad (st x) * p) y * st (ap (ad (st x) * p) y)).trace := by
    intro y
    rw [ap_mul, ap_mul, ap_mul, ap_ad, ap_ad]
    have hz := hp.mem y
    have hw := hbr x hx _ (hbr _ (hst x hx) _ hz)
    have e1 : ∀ w ∈ M, (w * st y).trace = (w * st (ap p y)).trace := by
      intro w hw
      rw [I.sym w y, I.sym w (ap p y), hp.sym, hp.id _ (hst w hw), one_smul]
    rw [e1 _ hw]
    generalize ap p y = z
    rw [map_sub, I.mul, I.mul, I.inv]
    generalize st x * z - z * st x = u
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm x (u * st z), Matrix.mul_assoc]
  rw [I.tr] at h
  simp only [h1] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => I.nn _] at h
  have h2 : ad (st x) * p = 0 := I.span _ fun q => I.eq0 _ (h q (Finset.mem_univ _))
  refine I.eq0 x ?_
  rw [Matrix.trace_mul_comm]
  refine hperf _ (fun z hz z' _ => ?_) x hx
  have h3 : st x * z - z * st x = 0 := by
    have := ap_zero z
    rwa [← h2, ap_mul, hp.id z hz, one_smul, ap_ad] at this
  rw [← trace_commutator_mul₂, h3, Matrix.zero_mul, Matrix.trace_zero]

theorem Inv.core (I : Inv st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} (hN : N ≠ 0)
    {e p T : Matrix (n × n) (n × n) ℝ} (he : IsScaledTraceProjector H N e) (hp : IsScaledTraceProjector M 1 p)
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (hbr : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (hperf : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (hT : ∀ r q, T r q = (ad (ap e (single q.1 q.2 1)) * ad (ap e (single r.2 r.1 1)) * p).trace) :
    (∀ x, ap T x ∈ M) ∧ (∀ x, ap T (x - ap p x) = 0) ∧ (∀ x ∈ M, ap T x = 0 → x = 0) ∧
      ∀ x, (ap T x * st (ap T x)).trace ≤ (4 * Fintype.card (n × n) * N ^ 2) ^ 2 * (x * st x).trace := by
  have hK : ∀ x y, (ap T x * y).trace = (ad (ap e x) * ad (ap e y) * p).trace :=
    trace_bilin (LinearMap.mk₂ ℝ (fun x y => (ad (ap e x) * ad (ap e y) * p).trace)
      (fun _ _ _ => by simp only [map_add, ad_add, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul, Matrix.smul_mul, Matrix.trace_smul])
      (fun _ _ _ => by simp only [map_add, ad_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]))
      T hT
  have hc : ∀ x, ∀ z ∈ M, ap e (x - ap p x) * z - z * ap e (x - ap p x) = 0 := by
    intro x z hz
    refine I.eq0 _ ?_
    have h1 := hbr _ (hle hz) _ (hM _ (hbr _ (he.mem (x - ap p x)) z hz))
    rw [trace_commutator_mul₂, he.sym, he.id _ (hle h1), Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul x,
      Matrix.trace_sub, hp.sym, hp.id _ h1, one_smul, sub_self, smul_zero]
  have h1 : ∀ x, ap T x ∈ M := by
    intro x
    have h2 : ap T x - ap p (ap T x) = 0 := by
      refine I.eq0 _ ?_
      generalize st (ap T x - ap p (ap T x)) = y
      have h3 : ad (ap e (y - ap p y)) * p = 0 := ap_ext fun Y => by
        rw [ap_mul, ap_ad, ap_zero, hc _ _ (hp.mem Y)]
      rw [Matrix.sub_mul, Matrix.trace_sub, hp.sym, ← Matrix.trace_sub, ← Matrix.mul_sub, hK, Matrix.mul_assoc,
        h3, Matrix.mul_zero, Matrix.trace_zero]
    rw [sub_eq_zero.1 h2]
    exact hp.mem _
  refine ⟨h1, fun x => ?_, fun x hx h => ?_, fun x => ?_⟩
  · refine I.eq0 _ ?_
    generalize st (ap T (x - ap p x)) = y
    have h3 : ad (ap e (x - ap p x)) * ad (ap e y) * p = 0 := ap_ext fun Y => by
      rw [ap_mul, ap_mul, ap_ad, ap_ad, ap_zero, hc _ _ (hbr _ (he.mem y) _ (hp.mem Y))]
    rw [hK, h3, Matrix.trace_zero]
  · refine I.kill_def hp hM (fun a ha => hbr a (hle ha)) hperf x hx ?_
    have h2 := hK x (st x)
    rw [h, Matrix.zero_mul, Matrix.trace_zero, he.id x (hle hx), he.id _ (hle (hM x hx)), ad_smul, ad_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hN)).resolve_left hN
  · refine le_of_sq (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
    conv_lhs => rw [hK]
    refine (I.kill_le hp hM _ _).trans ?_
    have h2 := I.proj he hH x
    have h3 := I.proj he hH (st (ap T x))
    rw [I.inv, Matrix.trace_mul_comm (st (ap T x))] at h3
    have h4 := mul_le_mul h2 h3 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _))
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring

theorem Inv.den (I : Inv st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N N₀ : ℕ} (hN : 0 < N)
    {v v₀ : Matrix (n × n) (n × n) ℤ} (he : IsScaledTraceProjector H N (v.map (Int.castRingHom ℝ)))
    (hp : IsScaledTraceProjector M 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)))
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (hbr : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (hperf : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2 * ((4 * Fintype.card (n × n) + 1) * N ^ 2)) ^ Fintype.card (n × n) ∧
      ∀ A : Matrix n n ℤ, ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℝ) ∈ M ∧ ∀ z ∈ M,
        (((D : ℝ) • A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ)) * z).trace = 0 := by
  set f := Int.castRingHom ℝ with hf
  set p := (N₀ : ℝ)⁻¹ • v₀.map f with hpd
  set e := v.map f with hed
  have hs : ∀ i j : n, (single i j (1 : ℤ)).map f = single i j (1 : ℝ) := fun i j => by
    rw [Matrix.map_single, map_one]
  have hint : ∀ r q : n × n, ∃ y : ℤ,
      (y : ℝ) = (ad (ap e (single q.1 q.2 1)) * ad (ap e (single r.2 r.1 1)) * p).trace := by
    intro r q
    have hS : (ad (ap v (single q.1 q.2 1)) * ad (ap v (single r.2 r.1 1))).map f =
        ad (ap e (single q.1 q.2 1)) * ad (ap e (single r.2 r.1 1)) := by
      rw [Matrix.map_mul, ad_map, ad_map, ap_map, ap_map, hs, hs]
    rw [← hS]
    refine trace_int _ p (((ad (ap v (single q.1 q.2 1)) * ad (ap v (single r.2 r.1 1)) * v₀).trace : ℤ) / N₀)
      ?_ ?_
    · change p * (Matrix.map _ f * p) = Matrix.map _ f * p
      rw [hS]
      refine ap_ext fun Y => ?_
      rw [ap_mul, hp.id, one_smul]
      rw [ap_mul, ap_mul, ap_ad, ap_ad]
      exact hbr _ (he.mem _) _ (hbr _ (he.mem _) _ (hp.mem Y))
    · change (Matrix.map _ f * p).trace = _
      rw [hpd, Matrix.mul_smul, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace f]
      simp [hf, div_eq_inv_mul]
  choose T hT using hint
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2, t3, t4⟩ := I.core (T := (Matrix.of T).map f) (by linarith) he hp hH hM hle hbr hperf hT
  set T' := (Matrix.of T).map f with hT'
  have hm : (0 : ℝ) ≤ Fintype.card (n × n) := Nat.cast_nonneg _
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  obtain ⟨D, k, U, hD, hDle, hc, hk⟩ := fitting (Matrix.of T) ((4 * Fintype.card (n × n) + 1) * (N : ℝ) ^ 2)
    (by nlinarith) fun z hz => by
      refine le_trans (roots_le T' (fun x => (un x * st (un x)).trace) (4 * Fintype.card (n × n) * (N : ℝ) ^ 2)
        (by positivity) (fun x => I.nn _) (fun x hx => ?_) (fun a c x y => Inv.par a c (un x) (un y))
        (fun x => t4 (un x)) z hz) (by nlinarith)
      ext q
      exact congrFun (congrFun (I.eq0 _ hx) q.1) q.2
  refine ⟨D, hD, by exact_mod_cast hDle, fun A => ⟨ap (Matrix.of T * U) A, ?_, fun z hz => ?_⟩⟩
  · rw [ap_map, Matrix.map_mul, ap_mul]
    exact t1 _
  · have hinj : ∀ j : ℕ, ∀ x ∈ M, ap (T' ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro x _ h; rwa [pow_zero, ap_one] at h
      | succ j ih => intro x hx h; rw [pow_succ, ap_mul] at h; exact t3 x hx (ih _ (t1 x) h)
    have hc' : T' * U.map f = U.map f * T' := by rw [hT', ← Matrix.map_mul, hc, Matrix.map_mul]
    have hk' : T' ^ k * ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) = 0 := by
      have := congrArg f.mapMatrix hk
      rw [map_mul, map_pow, map_sub, map_mul, map_zsmul, map_one, map_zero, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ] at this
      exact this
    rw [ap_map, Matrix.map_mul]
    generalize A.map f = x
    have h1 : ap ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) (ap p x) = 0 := by
      refine hinj k _ ?_ (by rw [← ap_mul, hk', ap_zero])
      rw [ap_sub, ap_smul, ap_one, ap_mul]
      exact M.sub_mem (M.smul_mem _ (hp.mem x)) (t1 _)
    rw [ap_sub, ap_smul, ap_one, sub_eq_zero] at h1
    have h2 : ap (T' * U.map f) (x - ap p x) = 0 := by rw [hc', ap_mul, t2, map_zero]
    rw [map_sub, sub_eq_zero, ← h1] at h2
    rw [h2, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hp.sym,
      hp.id z hz, one_smul, sub_self, smul_zero]

end SiegelZilberPink.IntegralMatrixEigenvalues
