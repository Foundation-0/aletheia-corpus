import ZilberPink.Siegel.GaloisAction.ThetaSeries
import ZilberPink.Siegel.HeightBound.ThetaConstantSystems
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelGenusDoubling
open Matrix Complex SiegelZilberPink.ThetaGaloisAction SiegelZilberPink.SiegelHeightBound
variable {g : ℕ}

theorem dotProduct_four_shift_eq {a b c d p a' b' c' d' p' : Fin g → ℂ} (h : a + b + c + d + p + p = 0) (h' : a' + b' + c' + d' + p' + p' = 0) :
    (a + p) ⬝ᵥ (a' + p') + (b + p) ⬝ᵥ (b' + p') + (c + p) ⬝ᵥ (c' + p') + (d + p) ⬝ᵥ (d' + p') =
      a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' + d ⬝ᵥ d' := by
  have e1 := congrArg (· ⬝ᵥ p') h
  have e2 := congrArg (p ⬝ᵥ ·) h'
  simp only [add_dotProduct, dotProduct_add, zero_dotProduct, dotProduct_zero] at e1 e2 ⊢
  linear_combination e1 + e2

theorem ex_half : ex (1 / 2) = -1 := by
  rw [ex, ← exp_pi_mul_I]; congr 1; ring

theorem par_sum (s : Fin g → ℤ) (f : (Fin g → Fin 2) → ℂ) (α : Fin g → Fin 2) (h : ∀ j, s j % 2 = (α j : ℕ)) :
    ∑ m : SymplecticIndex g → Fin 2, f (m ∘ .inr) * ex (∑ j, ((m (.inl j) : ℕ) : ℂ) * ((s j - (m (.inr j) : ℕ)) / 2)) = 2 ^ g * f α := by
  have e : ∀ t : Fin g → ℂ, ∑ β : Fin g → Fin 2, ex (∑ j, ((β j : ℕ) : ℂ) * t j) = ∏ j, (1 + ex (t j)) := fun t => by
    have := Fintype.prod_sum fun (j : Fin g) (b : Fin 2) => ex (((b : ℕ) : ℂ) * t j)
    simpa [ex, Finset.mul_sum, exp_sum] using this.symm
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  change ∑ a : Fin g → Fin 2, ∑ β : Fin g → Fin 2, f a * ex (∑ j, ((β j : ℕ) : ℂ) * ((s j - (a j : ℕ)) / 2)) = _
  simp only [← Finset.mul_sum, e]
  rw [Finset.sum_eq_single α (fun a _ ne => ?_) (by simp), mul_comm, Finset.prod_congr (g := fun _ => (2 : ℂ)) rfl fun j _ => ?_]
  · simp
  · obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + (α j : ℕ) := ⟨s j / 2, by have := h j; omega⟩
    rw [ex_congr (b := 0) r (by rw [hr]; push_cast; ring), ex_zero]; norm_num
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + 1 + (a j : ℕ) := ⟨(s j - (a j : ℕ)) / 2, by have := h j; omega⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [ex_congr (b := 1 / 2) r (by rw [hr]; push_cast; ring), ex_half]; norm_num

abbrev Z4 (g : ℕ) := (((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ)) × (Fin g → ℤ)
theorem hasSum_term_mul_four {τ : Pt g} (h : τ ∈ siegel g) (a b c d : SymplecticIndex g → ℂ) :
    HasSum (fun n : Z4 g => term τ a n.1.1.1 * term τ b n.1.1.2 * term τ c n.1.2 * term τ d n.2)
      (thC τ a * thC τ b * thC τ c * thC τ d) :=
  have s := term_summable h
  have t := fun y => (s y).of_norm.hasSum
  have s2 := (s a).mul_norm (s b)
  have s3 := s2.mul_norm (s c)
  (((t a).mul (t b) s2.of_norm).mul (t c) s3.of_norm).mul (t d) (s3.mul_norm (s d)).of_norm

def E (τ : Pt g) (u b a : Fin g → ℂ) : ℂ := u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b + a ⬝ᵥ b / 2

theorem riemann_theta_quartic_relation {τ : Pt g} (h : τ ∈ siegel g) {a b c d y : SymplecticIndex g → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (thC τ a * thC τ b * thC τ c * thC τ d) = ∑ m : SymplecticIndex g → Fin 2, ex (om (J (Fin g) ℤ) y (cz (hf m)) / 2) *
      (thC τ (a + y + (2 : ℂ)⁻¹ • cz (hf m)) * thC τ (b + y + (2 : ℂ)⁻¹ • cz (hf m)) *
        thC τ (c + y + (2 : ℂ)⁻¹ • cz (hf m)) * thC τ (d + y + (2 : ℂ)⁻¹ • cz (hf m))) := by
  let q : Z4 g → Fin g → ℤ := fun k j => (k.1.1.1 j + k.1.1.2 j + k.1.2 j + k.2 j) / 2
  have iv : Function.Involutive fun k : Z4 g => ((((k.1.1.1 - q k, k.1.1.2 - q k), k.1.2 - q k), k.2 - q k) : Z4 g) :=
    fun k => by ext j <;> simp only [q, Pi.sub_apply] <;> omega
  refine ((iv.toPerm _).hasSum_iff.2 ((hasSum_term_mul_four h a b c d).mul_left (2 ^ g))).unique ?_
  refine HasSum.congr_fun (hasSum_sum fun m (_ : m ∈ Finset.univ) => (hasSum_term_mul_four h (a + y + (2 : ℂ)⁻¹ • cz (hf m))
    (b + y + (2 : ℂ)⁻¹ • cz (hf m)) (c + y + (2 : ℂ)⁻¹ • cz (hf m)) (d + y + (2 : ℂ)⁻¹ • cz (hf m))).mul_left
      (ex (om (J (Fin g) ℤ) y (cz (hf m)) / 2))) ?_
  rintro ⟨⟨⟨k, l⟩, n⟩, o⟩
  have e1 : a ∘ .inl + b ∘ .inl + c ∘ .inl + d ∘ .inl + y ∘ .inl + y ∘ .inl = 0 := congrArg (· ∘ Sum.inl) e
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  let A : (Fin g → Fin 2) → Fin g → ℂ := fun α j => (2 : ℂ)⁻¹ * ((α j : ℕ) : ℤ)
  let F : (Fin g → ℤ) → (SymplecticIndex g → ℂ) → (Fin g → ℂ) → ℂ := fun k x A =>
    E τ (cz k - (x ∘ .inr + y ∘ .inr + A)) (x ∘ .inl + y ∘ .inl) (x ∘ .inr + y ∘ .inr + A)
  let α : Fin g → Fin 2 := fun j => ⟨((k + l + n + o) j % 2).toNat, by omega⟩
  have hα : ∀ j, (k + l + n + o) j % 2 = (α j : ℕ) := fun j => by simp only [α]; omega
  refine Eq.trans (congrArg (2 ^ g * ·) ?_) ((par_sum (k + l + n + o) (fun α =>
    ex (F k a (A α) + F l b (A α) + F n c (A α) + F o d (A α) - A α ⬝ᵥ y ∘ .inl)) α hα).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_))
  · change term τ a (k - q _) * term τ b (l - q _) * term τ c (n - q _) * term τ d (o - q _) = _
    generalize hq : q (((k, l), n), o) = r
    have u : ∀ (k : Fin g → ℤ) (x : Fin g → ℂ), cz k - (x + y ∘ .inr + A α) = cz (k - r) - x + (cz r - y ∘ .inr - A α) :=
      fun k x => by rw [map_sub]; abel
    have e3 : cz (k - r) - a ∘ .inr + (cz (l - r) - b ∘ .inr) + (cz (n - r) - c ∘ .inr) + (cz (o - r) - d ∘ .inr) +
        (cz r - y ∘ .inr - A α) + (cz r - y ∘ .inr - A α) = 0 := by
      funext j
      have x : ((k j + l j + n j + o j : ℤ) : ℂ) = ((2 * r j + (α j : ℕ) : ℤ) : ℂ) := by
        rw [← hα, ← hq]; congr 1; simp only [q, Pi.add_apply]; omega
      have x2 := congrFun e2 j
      simp only [A, Pi.add_apply, Pi.sub_apply, cz_apply_eq_intCast, Pi.zero_apply] at x2 ⊢
      push_cast at x ⊢
      linear_combination x - x2
    have r1 := dotProduct_four_shift_eq e3 (by simpa only [mulVec_add, mulVec_zero] using congrArg (τ *ᵥ ·) e3)
    have r2 := dotProduct_four_shift_eq e3 e1
    have r3 := dotProduct_four_shift_eq e2 e1
    have r4 := congrArg (A α ⬝ᵥ ·) e1
    simp only [term, ← ex_add, F, E, u, mulVec_add, add_dotProduct _ (A α), dotProduct_add (A α), dotProduct_zero] at r4 ⊢
    congr 1
    linear_combination -r1 / 2 - r2 - r3 / 2 - r4 / 2
  · have x1 : ∀ x : SymplecticIndex g → ℂ, (x + y + (2 : ℂ)⁻¹ • cz (hf m)) ∘ .inl = x ∘ .inl + y ∘ .inl + A (m ∘ .inl) := fun _ => rfl
    have x2 : ∀ x : SymplecticIndex g → ℂ, (x + y + (2 : ℂ)⁻¹ • cz (hf m)) ∘ .inr = x ∘ .inr + y ∘ .inr + A (m ∘ .inr) := fun _ => rfl
    have x3 : om (J (Fin g) ℤ) y (cz (hf m)) / 2 = y ∘ .inr ⬝ᵥ A (m ∘ .inl) - A (m ∘ .inr) ⬝ᵥ y ∘ .inl := by
      simp only [om_J_eq_dotProduct, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Function.comp, cz_apply_eq_intCast, hf]; ring
    have x4 : ∑ j, ((m (.inl j) : ℕ) : ℂ) * ((((k + l + n + o) j : ℤ) - (m (.inr j) : ℕ)) / 2) =
        (cz k + cz l + cz n + cz o - A (m ∘ .inr) - A (m ∘ .inr)) ⬝ᵥ A (m ∘ .inl) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [A, Function.comp, cz_apply_eq_intCast, Pi.add_apply, Pi.sub_apply]; push_cast; ring
    have r := congrArg (· ⬝ᵥ A (m ∘ .inl)) e2
    simp only [term, ← ex_add, F, E, x1, x2, x3, x4, dotProduct_add _ _ (A (m ∘ .inl)), add_dotProduct _ _ (A (m ∘ .inl)),
      sub_dotProduct _ _ (A (m ∘ .inl)), zero_dotProduct] at r ⊢
    congr 1
    linear_combination r / 2

theorem thC_neg (τ : Pt g) (y : SymplecticIndex g → ℂ) : thC τ (-y) = thC τ y := by
  rw [thC, thC, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ .inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ .inr) := rfl
  simp only [term, e1, e2, Equiv.neg_apply, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]

theorem th_div (τ : Pt g) (a : SymplecticIntVec g) (N : ℚ) : (th τ fun i => (a i : ℚ) / N) = thC τ ((N : ℂ)⁻¹ • cz a) := by
  rw [th_eq]; congr 1; funext i; simp [cz_apply_eq_intCast, div_eq_inv_mul]
theorem om_cz_eq_sp (a b : SymplecticIntVec g) : om (J (Fin g) ℤ) (cz a) (cz b) = sp a b := by rw [om, mc_mulVec_cz, cz_dotProduct_cz, sp]
theorem th_per (τ : Pt g) (a n : SymplecticIntVec g) {N : ℤ} (h : N ≠ 0) : (th τ fun i => ((a + N • n) i : ℚ) / N) =
    ex (sg n / 2 + sp n a / (2 * N)) * th τ fun i => (a i : ℚ) / N := by
  have : (N : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [th_div, th_div, map_add, cz_zsmul, smul_add, Rat.cast_intCast, inv_smul_smul₀ this, complexTheta_add_intVector, ThetaGaloisAction.chi, cz_dotProduct_cz, om_smul_right₂,
    om_cz_eq_sp, ← ex_add]
  congr 2
  congr 1
  field_simp

theorem quarticRelationSystem_holds : SiegelNullsSystem := by
  intro g h h0 τ hτ
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, uC h τ a = thC τ ((2 * h : ℂ)⁻¹ • cz a) := fun a => (th_div τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : SymplecticIntVec g, (2 * h : ℂ)⁻¹ • cz (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • cz a + (2 : ℂ)⁻¹ • cz m := fun a m => by
    rw [map_add, cz_zsmul, smul_add, smul_smul]; congr 2; push_cast; field_simp
  refine ⟨⟨by simp [zC, ex_zero], fun a b => by simp only [zC, ← ex_add]; congr 1; push_cast; ring, ?_,
    fun a => by rw [u, u, map_neg, smul_neg, thC_neg], fun a n => ?_, fun _ => 0, fun a b c d y e => ?_⟩, fun a => ?_⟩
  · rw [zC, ← ex_half]; congr 1; push_cast; field_simp; norm_num
  · have := th_per τ a n (N := 2 * h) (by positivity)
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [uC, this, zC]
    congr 2; push_cast; field_simp; ring
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [riemann_theta_quartic_relation hτ (y := (2 * h : ℂ)⁻¹ • cz y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [bilinearForm_smul_left, om_cz_eq_sp, zC]; congr 1; push_cast; field_simp; ring
  · by_contra! z
    simp only [u, v] at z
    generalize (2 * h : ℂ)⁻¹ • cz a = x at z
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (complexTheta_ne_zero hτ)
    replace hp : thC τ p ≠ 0 := hp
    have an := fun p => ((entire_complexTheta hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
    rcases (an (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (an p) (fun t _ => by
      have := riemann_theta_quartic_relation hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
        (y := -(x + (p + t • -(x + x)))) (by abel)
      rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
      simpa only [z, thC_neg, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
        pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
    · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
    · exact hp (by simpa using w 0 trivial)

end SiegelZilberPink.SiegelGenusDoubling
