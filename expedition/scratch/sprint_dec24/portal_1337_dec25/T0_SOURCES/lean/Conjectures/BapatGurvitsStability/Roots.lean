import Conjectures.BapatGurvitsStability.Stable
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Bapat–Gurvits stability: the roots of a stable form in a coordinate direction

For `TPos d p` and a coordinate `i` we have `p (x + t e_i) = p (e_i) ∏ r, (t + θ_r x)` with real
numbers `θ_1 x ≤ ⋯ ≤ θ_d x` (`TPos.rts`).  For `x ≥ 0` they are at least `x i`.  The restriction of
`θ` to a plane is a hyperbolic family, so `∑ r, ψ (θ_r x)` is convex on segments for convex `ψ`
(`TPos.sum_rts_le`).  The first three derivatives of `p` in direction `e_i` are expressed by the
power sums of `1 / θ_r` (`TPos.derivs`).
-/

namespace BapatGurvitsStability

open MvPolynomial

theorem line_map {σ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial σ R)
    (x e : σ → R) :
    (line G x e).map f = line (map f G) (fun j => f (x j)) (fun j => f (e j)) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [line_C]
  | add p q hp hq => simp only [line_add, map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [line_mul, map_mul, Polynomial.map_mul, hp, line_X, map_X]
    simp

theorem derivs_prod {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (hθ : ∀ i ∈ s, θ i ≠ 0) :
    let f : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X + Polynomial.C (θ i))
    let a := ∑ i ∈ s, (θ i)⁻¹
    let g := ∑ i ∈ s, (θ i)⁻¹ ^ 2
    let c := ∑ i ∈ s, (θ i)⁻¹ ^ 3
    f.derivative.eval 0 = f.eval 0 * a ∧
    f.derivative.derivative.eval 0 = f.eval 0 * (a ^ 2 - g) ∧
    f.derivative.derivative.derivative.eval 0 = f.eval 0 * (a ^ 3 - 3 * a * g + 2 * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun j hj => hθ j (Finset.mem_insert_of_mem hj)
    have hi0 := hθ i (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, add_zero, zero_add, one_mul, h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

namespace TPos

variable {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}

theorem exists_rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) :
    ∃ θ : Fin d → ℝ, Monotone θ ∧
      line p x (Pi.single i 1) = Polynomial.C (eval (Pi.single i 1) p) *
        ∏ r, (Polynomial.X + Polynomial.C (θ r)) := by
  set P := map (algebraMap ℝ ℂ) p with hP
  have hmap : (line p x (Pi.single i 1)).map (algebraMap ℝ ℂ) =
      line P (fun j => (x j : ℂ)) (Pi.single i 1) := by
    rw [line_map, ← ofReal_single]; rfl
  set L := line P (fun j => (x j : ℂ)) (Pi.single i 1) with hL
  have hPh : P.IsHomogeneous d := h.hom.map _
  obtain ⟨hd, hc⟩ := line_degree hPh (fun j => (x j : ℂ)) (Pi.single i 1)
  have hleadr : eval (Pi.single i 1) P = ((eval (Pi.single i 1) p : ℝ) : ℂ) := by
    rw [← ofReal_single, hP, eval_ofReal]
  have hpos := h.pos _ (single_nonneg i) (single_pos i)
  have hlead : eval (Pi.single i 1) P ≠ 0 := by
    rw [hleadr]; exact_mod_cast hpos.ne'
  have hL0 : L ≠ 0 := by
    intro h0; rw [← hL, h0] at hc; exact hlead (by simpa using hc.symm)
  have hdeg : L.natDegree = d :=
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact hlead))
  have hsp : L.Splits := IsAlgClosed.splits L
  have hcard : L.roots.toList.length = d := by
    rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, hdeg]
  have hreal : ∀ a ∈ L.roots, a = (a.re : ℂ) := by
    intro a ha
    have h1 := (Polynomial.mem_roots hL0).1 ha
    rw [Polynomial.IsRoot, hL, eval_line] at h1
    have h2 := h.im_eq_zero x (Pi.single i 1) (single_nonneg i) (single_pos i) a (by
      rw [← ofReal_single] at h1; exact h1)
    exact Complex.ext (by simp) (by simp [h2])
  let θ0 : Fin d → ℝ := fun r => -(L.roots.toList[(Fin.cast hcard.symm r)]).re
  have hfac := hsp.eq_prod_roots
  have hprod : (L.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
      ∏ r, (Polynomial.X + Polynomial.C ((θ0 r : ℝ) : ℂ)) := by
    conv_lhs => rw [← Multiset.coe_toList L.roots]
    rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
    refine Fintype.prod_equiv (finCongr hcard) _ _ fun r => ?_
    have h1 := hreal _ (Multiset.mem_toList.1 (List.getElem_mem r.2))
    simp only [θ0, finCongr_apply, Complex.ofReal_neg, map_neg, ← sub_eq_add_neg]
    congr 2
  refine ⟨θ0 ∘ Tuple.sort θ0, Tuple.monotone_sort θ0, ?_⟩
  refine Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective ?_
  rw [hmap, hfac, hprod, Polynomial.leadingCoeff, hdeg, hc, hleadr, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_prod]
  congr 1
  rw [← Equiv.prod_comp (Tuple.sort θ0)]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp

/-- The numbers `θ_r` with `p (x + t e_i) = p (e_i) ∏ r, (t + θ_r)`, in increasing order. -/
noncomputable def rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) : Fin d → ℝ :=
  (h.exists_rts i x).choose

theorem rts_mono (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) : Monotone (h.rts i x) :=
  (h.exists_rts i x).choose_spec.1

theorem line_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) :
    line p x (Pi.single i 1) = Polynomial.C (eval (Pi.single i 1) p) *
        ∏ r, (Polynomial.X + Polynomial.C (h.rts i x r)) :=
  (h.exists_rts i x).choose_spec.2

theorem lead_pos (h : TPos d p) (i : Fin n) : 0 < eval (Pi.single i 1) p :=
  h.pos _ (single_nonneg i) (single_pos i)

theorem eval_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    eval (fun j => x j + t * (Pi.single i 1 : Fin n → ℝ) j) p =
      eval (Pi.single i 1) p * ∏ r, (t + h.rts i x r) := by
  rw [← eval_line, h.line_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp

/-- For `x ≥ 0` the roots are at least `x i`. -/
theorem le_rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (r : Fin d) :
    x i ≤ h.rts i x r := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := h.eval_eq i x (-(h.rts i x r))
  rw [Finset.prod_eq_zero (Finset.mem_univ r) (by ring), mul_zero] at h1
  refine (h.pos _ (fun j => ?_) ⟨i, ?_⟩).ne' h1
  · by_cases hj : j = i
    · subst hj; simp; linarith
    · simpa [Pi.single_eq_of_ne hj] using hx j
  · simpa using hcon

theorem prod_X_add_C_coeff_eq (θ : Fin d → ℝ) {m : ℕ} (hm : m ≤ d) :
    (∏ r, (Polynomial.X + Polynomial.C (θ r))).coeff (d - m) = eval θ (esymm (Fin d) ℝ m) := by
  have h1 := Multiset.prod_X_add_C_coeff (Finset.univ.val.map θ) (k := d - m) (by simp)
  rw [Multiset.map_map] at h1
  have h2 : eval θ (esymm (Fin d) ℝ m) = (Multiset.map θ Finset.univ.val).esymm m := by
    rw [← aeval_esymm_eq_multiset_esymm (Fin d) ℝ, ← coe_aeval_eq_eval]; rfl
  rw [h2, Finset.prod_eq_multiset_prod]
  have h3 : Multiset.card (Finset.univ.val.map θ) - (d - m) = m := by simp; omega
  rw [h3] at h1
  exact h1

/-- Scaling of the elementary symmetric functions of the roots. -/
theorem esymm_scale (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (c : ℝ) {m : ℕ} (hm : m ≤ d) :
    eval (h.rts i fun j => c * x j) (esymm (Fin d) ℝ m) =
      c ^ m * eval (h.rts i x) (esymm (Fin d) ℝ m) := by
  rw [← eval_smul_of_homogeneous (esymm_homogeneous m), ← prod_X_add_C_coeff_eq _ hm,
    ← prod_X_add_C_coeff_eq _ hm]
  refine congrArg (fun q : Polynomial ℝ => q.coeff (d - m)) (Polynomial.funext fun t => ?_)
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  refine mul_left_cancel₀ (h.lead_pos i).ne' ?_
  rw [← h.eval_eq]
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, zero_add, add_zero]
    rw [eval_smul_of_homogeneous h.hom]
    simp [mul_comm]
  · have h1 : (fun j => c * x j + t * (Pi.single i 1 : Fin n → ℝ) j) =
        fun j => c * (x j + (t / c) * (Pi.single i 1 : Fin n → ℝ) j) := by
      funext j; field_simp
    rw [h1, eval_smul_of_homogeneous h.hom, h.eval_eq]
    have h2 : ∏ r, (t + c * h.rts i x r) = c ^ d * ∏ r, (t / c + h.rts i x r) := by
      have : ∀ r, t + c * h.rts i x r = c * (t / c + h.rts i x r) := fun r => by field_simp
      simp_rw [this, Finset.prod_mul_distrib]
      simp
    rw [h2]; ring

/-- The roots on a plane form a hyperbolic family. -/
theorem exists_hyp (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) :
    ∃ E, Hyp (fun w : Fin 2 → ℝ => h.rts i fun j => w 0 * P j + w 1 * Q j) E := by
  let F0 : Polynomial (MvPolynomial (Fin 2) ℝ) :=
    line (map (C : ℝ →+* MvPolynomial (Fin 2) ℝ) p) (fun j => X 0 * C (P j) + X 1 * C (Q j))
      (fun j => C ((Pi.single i 1 : Fin n → ℝ) j))
  have hF0 : ∀ w : Fin 2 → ℝ, F0.map (eval w) =
      line p (fun j => w 0 * P j + w 1 * Q j) (Pi.single i 1) := by
    intro w
    simp only [F0]
    rw [line_map, map_map]
    have h1 : (eval w).comp (C : ℝ →+* MvPolynomial (Fin 2) ℝ) = RingHom.id ℝ := by
      ext r; simp
    rw [h1, map_id]
    simp
  let H : ℕ → MvPolynomial (Fin 2) ℝ := fun m =>
    if m ≤ d then C (eval (Pi.single i 1) p)⁻¹ * F0.coeff (d - m) else 0
  have hH : ∀ m w, eval w (H m) =
      eval (h.rts i fun j => w 0 * P j + w 1 * Q j) (esymm (Fin d) ℝ m) := by
    intro m w
    by_cases hm : m ≤ d
    · simp only [H, hm, ite_true, map_mul, eval_C]
      have h1 : eval w (F0.coeff (d - m)) = (F0.map (eval w)).coeff (d - m) := by
        rw [Polynomial.coeff_map]
      rw [h1, hF0, h.line_eq, Polynomial.coeff_C_mul, prod_X_add_C_coeff_eq _ hm]
      field_simp [(h.lead_pos i).ne']
    · simp only [H, hm, ite_false, map_zero]
      have : esymm (Fin d) ℝ m = 0 := by
        unfold esymm
        rw [Finset.powersetCard_eq_empty.2 (by simpa using hm)]
        simp
      rw [this, map_zero]
  refine ⟨fun m => homogeneousComponent m (H m), fun m => homogeneousComponent_isHomogeneous _ _,
    fun m w => ?_⟩
  rw [eval_homogeneousComponent_of_scaling, hH]
  intro c w
  rw [hH, hH]
  by_cases hm : m ≤ d
  · rw [← h.esymm_scale i _ c hm]
    congr 2
    funext j; ring_nf
  · have : esymm (Fin d) ℝ m = 0 := by
      unfold esymm
      rw [Finset.powersetCard_eq_empty.2 (by simpa using hm)]
      simp
    simp [this]

/-- Convexity on segments of a sum over the roots. -/
theorem sum_rts_le (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (ψ D : ℝ → ℝ) (I : Set ℝ)
    (hψ : ∀ a ∈ I, ∀ b ∈ I, ψ a + D a * (b - a) ≤ ψ b)
    (hD : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → D a ≤ D b)
    (hI : ∀ r, h.rts i (fun j => u * P j + v * Q j) r ∈ I)
    (hI1 : ∀ r, h.rts i P r ∈ I) (hI2 : ∀ r, h.rts i Q r ∈ I) :
    ∑ r, ψ (h.rts i (fun j => u * P j + v * Q j) r) ≤
      u * ∑ r, ψ (h.rts i P r) + v * ∑ r, ψ (h.rts i Q r) := by
  obtain ⟨E, hE⟩ := h.exists_hyp i P Q
  have h1 : (fun j => (![1, 0] : Fin 2 → ℝ) 0 * P j + (![1, 0] : Fin 2 → ℝ) 1 * Q j) = P := by
    funext j; simp
  have h2 : (fun j => (![0, 1] : Fin 2 → ℝ) 0 * P j + (![0, 1] : Fin 2 → ℝ) 1 * Q j) = Q := by
    funext j; simp
  have := hE.sum_le (fun w => h.rts_mono i _) hu hv huv ψ D I hψ hD
    (by simpa using hI) (by simpa [h1] using hI1) (by simpa [h2] using hI2)
  simpa [h1, h2] using this

/-- The derivatives of `p` in direction `e_i` in terms of the power sums of `1 / θ_r`. -/
theorem derivs (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hθ : ∀ r, h.rts i x r ≠ 0) :
    let a := ∑ r, (h.rts i x r)⁻¹
    let g := ∑ r, (h.rts i x r)⁻¹ ^ 2
    let c := ∑ r, (h.rts i x r)⁻¹ ^ 3
    eval x (pderiv i p) = eval x p * a ∧
    eval x (pderiv i (pderiv i p)) = eval x p * (a ^ 2 - g) ∧
    eval x (pderiv i (pderiv i (pderiv i p))) = eval x p * (a ^ 3 - 3 * a * g + 2 * c) := by
  have key := derivs_prod Finset.univ (h.rts i x) fun r _ => hθ r
  have hev : ∀ q : MvPolynomial (Fin n) ℝ, eval x q = (line q x (Pi.single i 1)).eval 0 := by
    intro q; rw [eval_line]; simp
  simp only at key ⊢
  obtain ⟨h1, h2, h3⟩ := key
  rw [hev (pderiv i p), hev (pderiv i (pderiv i p)), hev (pderiv i (pderiv i (pderiv i p))),
    hev p]
  simp only [← eval_derivative_line_single]
  rw [h.line_eq]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C]
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end TPos

end BapatGurvitsStability
