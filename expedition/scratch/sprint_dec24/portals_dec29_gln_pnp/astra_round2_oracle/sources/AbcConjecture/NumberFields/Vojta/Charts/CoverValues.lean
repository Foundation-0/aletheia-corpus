module
public import AbcConjecture.NumberFields.Vojta.Charts.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Charts.Bounds
open AbcVojtaHyperbolicity MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : Point K F)

theorem val_eq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem val_zero : z.val 0 = 0 := by rw [val_eq z (zero_mem _)]; exact map_zero z.φ

theorem val_one : z.val 1 = 1 := by rw [val_eq z (one_mem _)]; exact map_one z.φ

theorem val_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq z ha, val_eq z hb, val_eq z (add_mem ha hb), ← map_add]; rfl

theorem val_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq z ha, val_eq z hb, val_eq z (mul_mem ha hb), ← map_mul]; rfl

theorem val_pow {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, val_one]
  | succ n ih => rw [pow_succ, pow_succ, val_mul z (pow_mem ha n) ha, ih]

theorem val_natCast (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, val_zero]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, val_add z (natCast_mem _ n) (one_mem _), ih, val_one]

theorem val_sum {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, val_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add z (h a) (sum_mem fun i _ => h i), ih]

theorem val_prod {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, val_one]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, val_mul z (h a) (prod_mem fun i _ => h i), ih]

theorem val_inv {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← val_mul z ha ha', mul_inv_cancel₀ h0, val_one]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem val_aeval {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let ξA : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval ξA p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval ξA p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval ξA p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ ξA) = fun i => z.val (ξ i) := funext fun i => (val_eq z (hξ i)).symm
  rw [val_eq z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : Point P.K F)

theorem val_onChart (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    onChart P b p ∈ z.A ∧ z.val (onChart P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := val_aeval z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), val_mul z (hx i) (hxi b), (val_inv z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [onChart, h2, h3]

theorem partition_at {m k N : ℕ} {f : Fin N → P.K} (C : Cover P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.chart t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← val_natCast z C.den, ← C.partition b,
    val_sum z _ (fun t => onChart P b (C.r t * C.s t)) fun t => (val_onChart P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((val_onChart P z hx hxi b _).2).symm

theorem expand_at {m k N : ℕ} {f : Fin N → P.K} (C : Cover P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (hJ : ∀ t a l, P.logJacobian (C.u t a l) ∈ z.A)
    (t : Fin C.pieces) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.chart t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (C.c t i a) *
        ∏ l, z.val (P.logJacobian (C.u t a l)) := by
  have he : f i / P.x (C.chart t) ^ k = f i * (P.x (C.chart t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.chart t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (onChart P (C.chart t) (C.s t) * (f i / P.x (C.chart t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.chart t)) ^ k) := by
    rw [val_mul z (val_onChart P z hx hxi _ _).1 hm, (val_onChart P z hx hxi _ _).2, he,
      val_mul z (hf i) (pow_mem (hxi _) k), val_pow z (hxi _), (val_inv z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, onChart P (C.chart t) (C.c t i a) * ∏ l, P.logJacobian (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (C.c t i a) *
        ∏ l, z.val (P.logJacobian (C.u t a l)) := by
    rw [val_sum z _ (fun a => onChart P (C.chart t) (C.c t i a) * ∏ l, P.logJacobian (C.u t a l))
      fun a => mul_mem (val_onChart P z hx hxi _ _).1 (prod_mem fun l _ => hJ t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [val_mul z (val_onChart P z hx hxi _ _).1 (prod_mem fun l _ => hJ t a l), (val_onChart P z hx hxi _ _).2,
      val_prod z _ _ fun l => hJ t a l]
  rw [← hL, ← hR, C.expand t i]

theorem unit_at {m k N : ℕ} {f : Fin N → P.K} (C : Cover P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.pieces) (a : Fin C.terms) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.chart t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have hv := val_inv z (hu t a l i) (hui t a l i) hu0
  refine ⟨hv.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [val_mul z (val_onChart P z hx hxi _ _).1 (hu t a l i), (val_onChart P z hx hxi _ _).2,
      (val_onChart P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [val_mul z (val_onChart P z hx hxi _ _).1 (hui t a l i), (val_onChart P z hx hxi _ _).2,
      (val_onChart P z hx hxi _ _).2, map_mul, map_pow, hv.1] at h
    exact h

end Cover

end AbcNumberFields.V.Charts.Bounds
