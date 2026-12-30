import PCurvature.Hull.Statement

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Topology NumberField Real Height

variable {F Λ : Type} [Field F] [NumberField F] {𝒰 : Filter ℕ} {a b : ℕ → F}

theorem norm_le_mulHeight (ι : F →+* ℂ) (x : F) : ‖ι x‖ ≤ mulHeight₁ x := by
  have h (v : InfinitePlace F) : max (v x) 1 ≤ max (v x) 1 ^ v.mult := le_self_pow₀ (le_max_right ..) v.mult_ne_zero
  have h1 (v : InfinitePlace F) : 1 ≤ max (v x) 1 ^ v.mult := (le_max_right ..).trans (h v)
  rw [NumberField.mulHeight₁_eq]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_finprod fun _ => le_max_right ..))
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk ι))]
  exact ((le_max_left ..).trans (h (.mk ι))).trans (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun v _ => h1 v))

namespace Small

theorem zero : Small 𝒰 (0 : ℕ → F) := by simp [Small, tendsto_const_nhds]
theorem one : Small 𝒰 (1 : ℕ → F) := by simp [Small, tendsto_const_nhds]
theorem neg (h : Small 𝒰 a) : Small 𝒰 (-a) := by simpa [Small, logHeight₁_neg] using h
theorem inv (h : Small 𝒰 a) : Small 𝒰 a⁻¹ := by simpa [Small, logHeight₁_inv] using h
theorem congr (h : Small 𝒰 a) (e : a =ᶠ[𝒰] b) : Small 𝒰 b := Tendsto.congr' (e.mono fun N e => by simp only [e]) h

theorem of_le {f : ℕ → ℝ} (h : Tendsto (fun N => f N / N) 𝒰 (𝓝 0)) (le : ∀ N, logHeight₁ (a N) ≤ f N) : Small 𝒰 a :=
  squeeze_zero (fun _ => by positivity) (fun N => by gcongr; exact le N) h

theorem mul (ha : Small 𝒰 a) (hb : Small 𝒰 b) : Small 𝒰 (a * b) :=
  of_le (by simpa [add_div] using Tendsto.add ha hb) fun N => logHeight₁_mul_le (a N) (b N)

theorem prod {a : Λ → ℕ → F} (s : Finset Λ) (h : ∀ l ∈ s, Small 𝒰 (a l)) : Small 𝒰 fun N => ∏ l ∈ s, a l N := by
  simpa [Finset.prod_fn] using s.prod_induction a (Small 𝒰) (fun _ _ => mul) one h

variable (top : 𝒰 ≤ atTop)
include top

theorem const (x : F) : Small 𝒰 fun _ => x := (tendsto_const_div_atTop_nhds_zero_nat _).mono_left top

theorem add (ha : Small 𝒰 a) (hb : Small 𝒰 b) : Small 𝒰 (a + b) :=
  of_le (by simpa [add_div] using (((tendsto_const_div_atTop_nhds_zero_nat (totalWeight F * log 2)).mono_left top).add ha).add hb)
    fun N => logHeight₁_add_le (a N) (b N)

theorem mulHeight_le (h : Small 𝒰 a) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in 𝒰, mulHeight₁ (a N) ≤ exp (ε * N) := by
  filter_upwards [Tendsto.eventually_le_const hε h, top (eventually_gt_atTop 0)] with N h (hN : 0 < N)
  exact le_exp_of_log_le ((div_le_iff₀ (by positivity)).1 h)

theorem norm_le (h : Small 𝒰 a) (ι : F →+* ℂ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in 𝒰, ‖ι (a N)‖ ≤ exp (ε * N) :=
  (h.mulHeight_le top hε).mono fun _ => (norm_le_mulHeight ι _).trans

theorem house_le (h : Small 𝒰 a) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in 𝒰, house (a N) ≤ exp (ε * N) :=
  (h.mulHeight_le top hε).mono fun _ h => (pi_norm_le_iff_of_nonneg (exp_pos _).le).2 fun ι => (norm_le_mulHeight ι _).trans h

theorem le_norm (h : Small 𝒰 a) (ι : F →+* ℂ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in 𝒰, a N ≠ 0 → exp (-ε * N) ≤ ‖ι (a N)‖ := by
  filter_upwards [h.inv.norm_le top ι hε] with N h h0
  rw [neg_mul, exp_neg]
  exact inv_le_of_inv_le₀ (by simpa) (by simpa using h)

omit top in
theorem exists_denominator [Fintype Λ] {a : Λ → ℕ → F} (h : ∀ l, Small 𝒰 (a l)) :
    ∃ d : ℕ → ℕ, (∀ N, d N ≠ 0) ∧ Small 𝒰 (fun N => (d N : F)) ∧ ∀ l N, IsIntegral ℤ (d N * a l N) := by
  choose d h0 le int using exists_nat_le_mulHeight₁ (K := F)
  refine ⟨fun N => ∏ l, d (a l N), fun N => Finset.prod_ne_zero_iff.2 fun _ _ => h0 _, ?_, fun l N => ?_⟩
  · push_cast
    refine prod _ fun l _ => of_le (f := fun N => totalWeight F * logHeight₁ (a l N))
      (by simpa [mul_div_assoc] using Tendsto.const_mul (totalWeight F : ℝ) (h l)) fun N => ?_
    have := logHeight₁_sum_le (Finset.range (d (a l N))) fun _ => (1 : F)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one, mul_zero, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (log_le_log (mod_cast (h0 _).bot_lt) (le _)) (by positivity))
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun l => d (a l N)) (Finset.mem_univ l)
    simp only [he, Nat.cast_mul, mul_right_comm _ (e : F)]
    exact (int _).mul (e : 𝓞 F).2

end Small

def smallRing (F : Type) [Field F] [NumberField F] (top : 𝒰 ≤ atTop) : Subring (ℕ → F) where
  carrier := {a | Small 𝒰 a}
  mul_mem' := Small.mul
  one_mem' := Small.one
  add_mem' := Small.add top
  zero_mem' := Small.zero
  neg_mem' := Small.neg

end PCurvatureTheory.Hull
