import Conjectures.BapatGurvitsStability.Line
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Bapat–Gurvits stability: convexity of sums over the roots of a hyperbolic family

`Hyp θ E` says that the elementary symmetric functions of a family of real numbers
`θ w i` (`w : Fin 2 → ℝ`) are the homogeneous polynomials `E m` in `w`, of degree `m`.  This is the
situation of the roots of a ternary hyperbolic form.  We prove, without determinantal
representations:

* `Hyp.le_of_axes`: the largest root is sublinear (Gårding);
* `Hyp.sums`: the sums of `k` of the roots again form such a family;
* `Hyp.sum_le`: `∑ i, ψ (θ w i)` is convex along segments for a convex function `ψ`
  (Bauschke–Güler–Lewis–Sendov), by majorization.

This replaces the use of the Helton–Vinnikov theorem in the written proof.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- A family of real numbers whose elementary symmetric functions are homogeneous polynomials. -/
structure Hyp {ι : Type*} [Fintype ι] (θ : (Fin 2 → ℝ) → ι → ℝ)
    (E : ℕ → MvPolynomial (Fin 2) ℝ) : Prop where
  hom : ∀ m, (E m).IsHomogeneous m
  ev : ∀ m w, eval w (E m) = eval (θ w) (esymm ι ℝ m)

section Aux

variable {ι : Type*} [Fintype ι]

theorem prod_sub_eq_sum_esymm {R : Type*} [CommRing R] (Z : R) (t : ι → R) :
    ∏ i, (Z - t i) = ∑ m ∈ Finset.range (Fintype.card ι + 1),
      (-1) ^ m * (Z ^ (Fintype.card ι - m) * eval t (esymm ι R m)) := by
  have h := congrArg (Polynomial.eval Z)
    (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map t))
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_finsetSum, Multiset.map_map,
    Multiset.map_map] at h
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ] at h
  have h1 : (Multiset.map ((Polynomial.eval Z ∘ fun t => Polynomial.X - Polynomial.C t) ∘ t)
      Finset.univ.val).prod = ∏ i, (Z - t i) := by
    rw [Finset.prod_eq_multiset_prod]
    simp [Function.comp_def]
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : eval t (esymm ι R m) = (Multiset.map t Finset.univ.val).esymm m := by
    rw [← aeval_esymm_eq_multiset_esymm ι R, ← coe_aeval_eq_eval]; rfl
  rw [h2]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem esymm_homogeneous (m : ℕ) : (esymm ι ℝ m).IsHomogeneous m := by
  classical
  unfold esymm
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have := IsHomogeneous.prod t (fun i => (X i : MvPolynomial ι ℝ)) (fun _ => 1)
    fun i _ => isHomogeneous_X ℝ i
  simpa [Finset.mem_powersetCard_univ.1 ht] using this

theorem eval_ofReal {σ : Type*} (p : MvPolynomial σ ℝ) (w : σ → ℝ) :
    eval (fun j => (w j : ℂ)) (map (algebraMap ℝ ℂ) p) = ((eval w p : ℝ) : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) w p).symm

theorem eval_ofReal_esymm (m : ℕ) (t : ι → ℝ) :
    ((eval t (esymm ι ℝ m) : ℝ) : ℂ) = eval (fun i => (t i : ℂ)) (esymm ι ℂ m) := by
  rw [← eval_ofReal, map_esymm]

/-- A polynomial function that is homogeneous under real scaling is its homogeneous component. -/
theorem eval_homogeneousComponent_of_scaling {σ : Type*} (h : MvPolynomial σ ℝ) (m : ℕ)
    (hs : ∀ (c : ℝ) w, eval (fun j => c * w j) h = c ^ m * eval w h) (w : σ → ℝ) :
    eval w (homogeneousComponent m h) = eval w h := by
  classical
  set d := h.totalDegree
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (eval w (homogeneousComponent j h)) * Polynomial.X ^ j
  have hP : P = Polynomial.C (eval w h) * Polynomial.X ^ m := by
    refine Polynomial.funext fun c => ?_
    have h1 : eval (fun j => c * w j) h = ∑ j ∈ Finset.range (d + 1),
        c ^ j * eval w (homogeneousComponent j h) := by
      conv_lhs => rw [← sum_homogeneousComponent h, map_sum]
      exact Finset.sum_congr rfl fun j _ =>
        eval_smul_of_homogeneous (homogeneousComponent_isHomogeneous j h) c w
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_comm (eval w h), ← hs, h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 := congrArg (fun Q => Polynomial.coeff Q m) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_true] at h2
  by_cases hm : m ∈ Finset.range (d + 1)
  · simpa [hm] using h2
  · rw [homogeneousComponent_eq_zero m h (by
      simp only [Finset.mem_range, not_lt] at hm; omega)]
    simpa [hm] using h2

end Aux

section Garding

variable {ι : Type*} [Fintype ι] {θ : (Fin 2 → ℝ) → ι → ℝ} {E : ℕ → MvPolynomial (Fin 2) ℝ}

/-- The ternary complex form `∏ (z + α u + β v - θ_i (u, v))`. -/
noncomputable def form (ι : Type*) [Fintype ι] (E : ℕ → MvPolynomial (Fin 2) ℝ) (α β : ℝ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ m ∈ Finset.range (Fintype.card ι + 1),
    C ((-1) ^ m) * ((X 0 + C (α : ℂ) * X 1 + C (β : ℂ) * X 2) ^ (Fintype.card ι - m) *
      aeval ![(X 1 : MvPolynomial (Fin 3) ℂ), X 2] (map (algebraMap ℝ ℂ) (E m)))

theorem Hyp.form_homogeneous (h : Hyp θ E) (α β : ℝ) :
    (form ι E α β).IsHomogeneous (Fintype.card ι) := by
  unfold form
  refine IsHomogeneous.sum _ _ _ fun m hm => IsHomogeneous.C_mul ?_ _
  have h1 : (X 0 + C (α : ℂ) * X 1 + C (β : ℂ) * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    ((isHomogeneous_X ℂ 0).add (isHomogeneous_C_mul_X _ 1)).add (isHomogeneous_C_mul_X _ 2)
  have h2 := h1.pow (Fintype.card ι - m)
  have h3 : (aeval ![(X 1 : MvPolynomial (Fin 3) ℂ), X 2]
      (map (algebraMap ℝ ℂ) (E m))).IsHomogeneous m := by
    have := ((h.hom m).map (algebraMap ℝ ℂ)).aeval (n := 1)
      ![(X 1 : MvPolynomial (Fin 3) ℂ), X 2] (by
        intro j; fin_cases j
        · exact isHomogeneous_X ℂ 1
        · exact isHomogeneous_X ℂ 2)
    simpa using this
  have h4 := h2.mul h3
  have h5 : 1 * (Fintype.card ι - m) + m = Fintype.card ι := by
    have := Finset.mem_range.1 hm; omega
  rwa [h5] at h4

theorem Hyp.eval_form (E : ℕ → MvPolynomial (Fin 2) ℝ) (α β : ℝ) (z u v : ℂ) :
    eval ![z, u, v] (form ι E α β) = ∑ m ∈ Finset.range (Fintype.card ι + 1),
      (-1) ^ m * ((z + α * u + β * v) ^ (Fintype.card ι - m) *
        eval ![u, v] (map (algebraMap ℝ ℂ) (E m))) := by
  unfold form
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, map_add, eval_C, eval_X]
  congr 2
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  ext j; fin_cases j <;> simp

theorem Hyp.eval_form_real (h : Hyp θ E) (α β : ℝ) (z : ℂ) (u v : ℝ) :
    eval ![z, (u : ℂ), (v : ℂ)] (form ι E α β) =
      ∏ i, (z + α * u + β * v - (θ ![u, v] i : ℂ)) := by
  rw [Hyp.eval_form, prod_sub_eq_sum_esymm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← eval_ofReal_esymm, ← h.ev, ← eval_ofReal]
  congr 4
  ext j; fin_cases j <;> simp

theorem Hyp.eval_form_ray (h : Hyp θ E) (α β : ℝ) (z c : ℂ) (w : Fin 2 → ℝ) :
    eval ![z, c * w 0, c * w 1] (form ι E α β) =
      ∏ i, (z + c * (α * w 0 + β * w 1 - (θ w i : ℂ))) := by
  have h1 : ∀ i, z + c * (α * w 0 + β * w 1 - (θ w i : ℂ)) =
      (z + α * (c * w 0) + β * (c * w 1)) - c * (θ w i : ℂ) := fun i => by ring
  simp_rw [h1]
  rw [Hyp.eval_form, prod_sub_eq_sum_esymm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : eval ![c * (w 0 : ℂ), c * (w 1 : ℂ)] (map (algebraMap ℝ ℂ) (E m)) =
      c ^ m * eval (fun j => (w j : ℂ)) (map (algebraMap ℝ ℂ) (E m)) := by
    rw [← eval_smul_of_homogeneous ((h.hom m).map (algebraMap ℝ ℂ))]
    congr 2
    ext j; fin_cases j <;> simp
  have h3 : eval (fun i => c * (θ w i : ℂ)) (esymm ι ℂ m) =
      c ^ m * eval (fun i => (θ w i : ℂ)) (esymm ι ℂ m) := by
    refine eval_smul_of_homogeneous ?_ c _
    have := (esymm_homogeneous (ι := ι) m).map (algebraMap ℝ ℂ)
    rwa [map_esymm] at this
  rw [h2, h3, eval_ofReal, h.ev, eval_ofReal_esymm]

/-- The largest root is sublinear on the positive quadrant. -/
theorem Hyp.le_of_axes (h : Hyp θ E) {α β : ℝ} (hα : ∀ i, θ ![1, 0] i ≤ α)
    (hβ : ∀ i, θ ![0, 1] i ≤ β) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ι) :
    θ ![u, v] i ≤ u * α + v * β := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨ε, hε, hε2⟩ : ∃ ε > 0, u * (α + ε) + v * (β + ε) < θ ![u, v] i := by
    refine ⟨(θ ![u, v] i - (u * α + v * β)) / (2 * (u + v + 1)), by
      apply div_pos <;> linarith, ?_⟩
    have h1 : (u + v) * ((θ ![u, v] i - (u * α + v * β)) / (2 * (u + v + 1))) <
        θ ![u, v] i - (u * α + v * β) := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hI : ∀ (b : ℝ) (t : ℂ), 0 < b → 0 ≤ t.im → Complex.I + t * (b : ℂ) ≠ 0 := by
    intro b t hb ht hz
    have := congrArg Complex.im hz
    simp at this
    nlinarith [mul_nonneg ht hb.le]
  have key := nonvanishing_core (h.form_homogeneous (α + ε) (β + ε)) ?_ ?_ ?_ ?_ ?_
    (θ ![u, v] i - (u * (α + ε) + v * (β + ε))) u v (by linarith) hu hv
  · refine key ?_
    rw [h.eval_form_real]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    push_cast; ring
  · intro z hz u v
    rw [h.eval_form_real, Finset.prod_ne_zero_iff]
    intro i _ h0
    have := congrArg Complex.im h0
    simp at this
    exact hz.ne' this
  · intro t ht
    have := h.eval_form_ray (α + ε) (β + ε) Complex.I t ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, zero_add] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have := hI (β + ε - θ ![0, 1] i) t (by linarith [hβ i]) ht
    simpa using this
  · have := h.eval_form_ray (α + ε) (β + ε) 0 1 ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, zero_add, one_mul] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have : β + ε - θ ![0, 1] i ≠ 0 := by linarith [hβ i]
    exact_mod_cast this
  · intro t ht
    have := h.eval_form_ray (α + ε) (β + ε) Complex.I t ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, add_zero] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have := hI (α + ε - θ ![1, 0] i) t (by linarith [hα i]) ht
    simpa using this
  · have := h.eval_form_ray (α + ε) (β + ε) 0 1 ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, zero_add, add_zero, one_mul] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have : α + ε - θ ![1, 0] i ≠ 0 := by linarith [hα i]
    exact_mod_cast this

end Garding

section Sums

variable {n : ℕ} {θ : (Fin 2 → ℝ) → Fin n → ℝ} {E : ℕ → MvPolynomial (Fin 2) ℝ}

/-- The elementary symmetric function of the `k`-fold sums of the variables. -/
noncomputable def sumsEsymm (n k m : ℕ) : MvPolynomial (Fin n) ℝ :=
  aeval (fun S : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ S.1, (X i : MvPolynomial (Fin n) ℝ))
    (esymm {S : Finset (Fin n) // S.card = k} ℝ m)

theorem sumsEsymm_symmetric (n k m : ℕ) : (sumsEsymm n k m).IsSymmetric := by
  intro e
  unfold sumsEsymm
  let π : {S : Finset (Fin n) // S.card = k} ≃ {S : Finset (Fin n) // S.card = k} :=
    (Equiv.finsetCongr e).subtypeEquiv fun S => by simp
  rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : (fun S : {S : Finset (Fin n) // S.card = k} =>
      rename e (∑ i ∈ S.1, (X i : MvPolynomial (Fin n) ℝ))) =
      (fun S => ∑ i ∈ S.1, (X i : MvPolynomial (Fin n) ℝ)) ∘ π := by
    funext S
    simp [π, Finset.sum_map]
  rw [h1, ← aeval_rename, rename_esymm]

theorem eval_sumsEsymm (n k m : ℕ) (x : Fin n → ℝ) :
    eval x (sumsEsymm n k m) =
      eval (fun S : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ S.1, x i) (esymm _ ℝ m) := by
  unfold sumsEsymm
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, comp_aeval]
  simp

/-- The sums of `k` roots of a hyperbolic family form a hyperbolic family. -/
theorem Hyp.sums (h : Hyp θ E) (k : ℕ) :
    ∃ E', Hyp (fun w (S : {S : Finset (Fin n) // S.card = k}) => ∑ i ∈ S.1, θ w i) E' := by
  have hg : ∀ m, ∃ g : MvPolynomial (Fin n) ℝ,
      aeval (fun i : Fin n => esymm (Fin n) ℝ (i + 1)) g = sumsEsymm n k m := by
    intro m
    obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := Fin n) (n := n) ℝ (by simp)
      ⟨sumsEsymm n k m, sumsEsymm_symmetric n k m⟩
    exact ⟨g, by rw [← esymmAlgHom_apply, hg]⟩
  choose g hg using hg
  have hev : ∀ m (x : Fin n → ℝ),
      eval (fun i : Fin n => eval x (esymm (Fin n) ℝ (i + 1))) (g m) =
        eval x (sumsEsymm n k m) := by
    intro m x
    rw [← hg, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    simp only [RingHom.coe_coe]
    rw [← AlgHom.comp_apply, comp_aeval]
  let H : ℕ → MvPolynomial (Fin 2) ℝ := fun m => aeval (fun i : Fin n => E (i + 1)) (g m)
  have hH : ∀ m w, eval w (H m) = eval (fun i : Fin n => eval w (E (i + 1))) (g m) := by
    intro m w
    simp only [H]
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    simp only [RingHom.coe_coe]
    rw [← AlgHom.comp_apply, comp_aeval]
  have hH1 : ∀ m w, eval w (H m) = eval (θ w) (sumsEsymm n k m) := by
    intro m w
    rw [hH, ← hev]
    simp_rw [h.ev]
  have hscale : ∀ m (c : ℝ) w, eval (fun j => c * w j) (H m) = c ^ m * eval w (H m) := by
    intro m c w
    rw [hH1 m w, hH]
    have h1 : ∀ i : Fin n, eval (fun j => c * w j) (E (i + 1)) =
        eval (fun j => c * θ w j) (esymm (Fin n) ℝ (i + 1)) := by
      intro i
      rw [eval_smul_of_homogeneous (h.hom _), h.ev,
        eval_smul_of_homogeneous (esymm_homogeneous _)]
    simp_rw [h1]
    rw [hev, eval_sumsEsymm, eval_sumsEsymm, ← eval_smul_of_homogeneous (esymm_homogeneous _)]
    simp_rw [Finset.mul_sum]
  refine ⟨fun m => homogeneousComponent m (H m), fun m => homogeneousComponent_isHomogeneous _ _,
    fun m w => ?_⟩
  rw [eval_homogeneousComponent_of_scaling _ _ (hscale m), hH1, eval_sumsEsymm]

theorem sum_le_sum_tail {k : ℕ} (x : Fin n → ℝ) (hx : Monotone x) (j : Fin n)
    (hk : (Finset.Ici j).card = k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∑ i ∈ S, x i ≤ ∑ i ∈ Finset.Ici j, x i := by
  classical
  have h1 := Finset.sum_inter_add_sum_sdiff S (Finset.Ici j) x
  have h2 := Finset.sum_inter_add_sum_sdiff (Finset.Ici j) S x
  rw [Finset.inter_comm] at h2
  have h3 : (S \ Finset.Ici j).card = (Finset.Ici j \ S).card :=
    Finset.card_sdiff_comm (hS.trans hk.symm)
  have h4 : ∑ i ∈ S \ Finset.Ici j, x i ≤ (S \ Finset.Ici j).card • x j := by
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => hx ?_
    simp only [Finset.mem_sdiff, Finset.mem_Ici, not_le] at hi
    exact hi.2.le
  have h5 : (Finset.Ici j \ S).card • x j ≤ ∑ i ∈ Finset.Ici j \ S, x i := by
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => hx ?_
    simp only [Finset.mem_sdiff, Finset.mem_Ici] at hi
    exact hi.1
  rw [h3] at h4
  linarith

theorem abel_nonneg : ∀ (n : ℕ) (c δ : Fin (n + 1) → ℝ), Monotone c →
    (∀ j, 0 ≤ ∑ i ∈ Finset.Ici j, δ i) → c 0 * ∑ i, δ i ≤ ∑ i, c i * δ i := by
  intro n
  induction n with
  | zero => intro c δ _ _; simp
  | succ n ih =>
    intro c δ hc hδ
    have htail : ∀ j : Fin (n + 1), ∑ i ∈ Finset.Ici j.succ, δ i =
        ∑ i ∈ Finset.Ici j, δ i.succ := by
      intro j
      rw [← Fin.map_succEmb_Ici, Finset.sum_map]
      rfl
    have h1 := ih (fun i => c i.succ) (fun i => δ i.succ)
      (fun a b hab => hc (Fin.succ_le_succ_iff.2 hab)) (fun j => by rw [← htail]; exact hδ _)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => c i * δ i)]
    have h2 : 0 ≤ ∑ i : Fin (n + 1), δ i.succ := by
      have := hδ (Fin.succ 0)
      rw [htail] at this
      have h3 : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by ext; simp
      rwa [h3] at this
    have h3 : c 0 ≤ c (Fin.succ 0) := hc (Fin.zero_le _)
    nlinarith [mul_le_mul_of_nonneg_right h3 h2]

theorem eval_deg_one {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous 1) (u v : ℝ) :
    eval ![u, v] F = u * eval ![1, 0] F + v * eval ![0, 1] F := by
  have h1 := line_degree hF ![u, 0] ![0, 1]
  have h2 := eval_line F ![u, 0] ![0, 1] v
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h1.1)] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1.2] at h2
  have h3 : (line F ![u, 0] ![0, 1]).coeff 0 = u * eval ![1, 0] F := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_line]
    have := eval_smul_of_homogeneous hF u ![1, 0]
    rw [pow_one] at this
    rw [← this]
    congr 2
    ext j; fin_cases j <;> simp
  rw [h3] at h2
  have h4 : (fun j => (![u, 0] : Fin 2 → ℝ) j + v * (![0, 1] : Fin 2 → ℝ) j) = ![u, v] := by
    ext j; fin_cases j <;> simp
  rw [h4] at h2
  linarith

/-- Convexity along the segment from `(1, 0)` to `(0, 1)` of `∑ ψ (θ i)`; the convex function `ψ`
is given with a monotone subgradient `D` on a set `I` containing the roots. -/
theorem Hyp.sum_le (h : Hyp θ E) (hmono : ∀ w, Monotone (θ w)) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (ψ D : ℝ → ℝ) (I : Set ℝ)
    (hψ : ∀ a ∈ I, ∀ b ∈ I, ψ a + D a * (b - a) ≤ ψ b)
    (hD : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → D a ≤ D b) (hI : ∀ i, θ ![u, v] i ∈ I)
    (hI1 : ∀ i, θ ![1, 0] i ∈ I) (hI2 : ∀ i, θ ![0, 1] i ∈ I) :
    ∑ i, ψ (θ ![u, v] i) ≤ u * ∑ i, ψ (θ ![1, 0] i) + v * ∑ i, ψ (θ ![0, 1] i) := by
  have htot : ∑ i, θ ![u, v] i = u * ∑ i, θ ![1, 0] i + v * ∑ i, θ ![0, 1] i := by
    have h1 : ∀ w, ∑ i, θ w i = eval w (E 1) := by
      intro w; rw [h.ev, esymm_one]; simp
    rw [h1, h1, h1]
    exact eval_deg_one (h.hom 1) u v
  set δ : Fin n → ℝ := fun i => u * θ ![1, 0] i + v * θ ![0, 1] i - θ ![u, v] i with hδ
  have hδ0 : ∑ i, δ i = 0 := by
    simp only [hδ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htot]; ring
  have htail : ∀ j, 0 ≤ ∑ i ∈ Finset.Ici j, δ i := by
    intro j
    obtain ⟨E', hE'⟩ := h.sums (Finset.Ici j).card
    have := hE'.le_of_axes (α := ∑ i ∈ Finset.Ici j, θ ![1, 0] i)
      (β := ∑ i ∈ Finset.Ici j, θ ![0, 1] i)
      (fun S => sum_le_sum_tail _ (hmono _) j rfl _ S.2)
      (fun S => sum_le_sum_tail _ (hmono _) j rfl _ S.2) hu hv ⟨Finset.Ici j, rfl⟩
    simp only [hδ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only at this
    linarith
  have hsum : 0 ≤ ∑ i, D (θ ![u, v] i) * δ i := by
    cases n with
    | zero => simp
    | succ n =>
      have := abel_nonneg n (fun i => D (θ ![u, v] i)) δ
        (fun a b hab => hD _ (hI a) _ (hI b) (hmono _ hab)) htail
      rwa [hδ0, mul_zero] at this
  have hpt : ∀ i, ψ (θ ![u, v] i) + D (θ ![u, v] i) * δ i ≤
      u * ψ (θ ![1, 0] i) + v * ψ (θ ![0, 1] i) := by
    intro i
    have h1 := mul_le_mul_of_nonneg_left (hψ _ (hI i) _ (hI1 i)) hu
    have h2 := mul_le_mul_of_nonneg_left (hψ _ (hI i) _ (hI2 i)) hv
    have h3 : v = 1 - u := by linarith
    simp only [hδ]
    subst h3
    nlinarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  linarith

end Sums

end BapatGurvitsStability
