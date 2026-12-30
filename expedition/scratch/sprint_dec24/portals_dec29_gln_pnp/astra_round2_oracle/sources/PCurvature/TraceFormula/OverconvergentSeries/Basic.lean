import PCurvature.TraceFormula.OverconvergentSeries.GaussNorm

namespace PCurvatureTheory.Trace
open PowerSeries Finset
open scoped Polynomial
noncomputable section

variable {K ι : Type*} [NormedField K] {q : K[X]} {ε δ a b : ℝ} {f g : K⟦X⟧} {m n k : ℕ}

def numer (q : K[X]) (n : ℕ) (f : K⟦X⟧) : K[X] := trunc ((q.natDegree + 1) * n) ((q : K⟦X⟧) ^ n * f)

def proj (q : K[X]) (n : ℕ) : Module.End K K⟦X⟧ where
  toFun f := (q : K⟦X⟧)⁻¹ ^ n * (numer q n f : K⟦X⟧)
  map_add' f g := by simp [numer, mul_add]
  map_smul' c f := by simp [numer]

def basis (q : K[X]) (k : ℕ) : K⟦X⟧ := (q : K⟦X⟧)⁻¹ ^ (k / (q.natDegree + 1) + 1) * X ^ k

def coord (q : K[X]) (k : ℕ) : K⟦X⟧ →ₗ[K] K :=
  coeff k ∘ₗ LinearMap.mulLeft K ((q : K⟦X⟧) ^ (k / (q.natDegree + 1) + 1)) ∘ₗ (LinearMap.id - proj q (k / (q.natDegree + 1)))

theorem proj_apply : proj q n f = (q : K⟦X⟧)⁻¹ ^ n * (numer q n f : K⟦X⟧) := rfl

theorem coord_apply :
    coord q k f = coeff k ((q : K⟦X⟧) ^ (k / (q.natDegree + 1) + 1) * (f - proj q (k / (q.natDegree + 1)) f)) := rfl

theorem coeff_sub_numer : coeff k ((q : K⟦X⟧) ^ n * f - (numer q n f : K⟦X⟧)) =
    if k < (q.natDegree + 1) * n then 0 else coeff k ((q : K⟦X⟧) ^ n * f) := by
  rw [map_sub, numer, Polynomial.coeff_coe, coeff_trunc]
  split_ifs <;> simp

theorem coe_numer (h : f ∈ poles q n) : (numer q n f : K⟦X⟧) = (q : K⟦X⟧) ^ n * f := by
  refine (sub_eq_zero.1 (PowerSeries.ext fun k => ?_)).symm
  simpa only [coeff_sub_numer, map_zero, ite_eq_left_iff, not_lt] using h k

theorem mem_poles : f ∈ poles q n ↔ ∃ P : K[X], P.degree < ((q.natDegree + 1) * n : ℕ) ∧ (q : K⟦X⟧) ^ n * f = P :=
  ⟨fun h => ⟨numer q n f, degree_trunc_lt .., (coe_numer h).symm⟩, fun ⟨P, h, e⟩ k hk => by
    rw [e, Polynomial.coeff_coe, (Polynomial.degree_lt_iff_coeff_zero ..).1 h k hk]⟩

theorem mem_poles_of_eq (P : K[X]) (h : P.natDegree < (q.natDegree + 1) * n) (e : (q : K⟦X⟧) ^ n * f = P) : f ∈ poles q n :=
  fun k hk => by rw [e, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_le hk)]

theorem Unital.mem_poles (hq : Unital q) :
    f ∈ poles q n ↔ ∃ P : K[X], P.degree < ((q.natDegree + 1) * n : ℕ) ∧ f = (q : K⟦X⟧)⁻¹ ^ n * (P : K⟦X⟧) :=
  Trace.mem_poles.trans (exists_congr fun P => and_congr_right fun _ =>
    ⟨fun h => by rw [← h, hq.inv_cancel], fun h => by rw [h, hq.cancel]⟩)

@[simp] theorem poles_zero : poles q 0 = ⊥ :=
  eq_bot_iff.2 fun f h => (Submodule.mem_bot K).2 (ext fun k => by simpa using h k (by simp))

theorem mul_mem_poles_of_le (hf : ∀ k, (q.natDegree + 1) * m < k → coeff k ((q : K⟦X⟧) ^ m * f) = 0) (hg : g ∈ poles q n) :
    f * g ∈ poles q (m + n) := fun k hk => by
  rw [pow_add, mul_mul_mul_comm, coeff_mul]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_antidiagonal] at hi
  rw [mul_add] at hk
  by_cases h : (q.natDegree + 1) * m < i.1
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem mul_mem_poles (hf : f ∈ poles q m) (hg : g ∈ poles q n) : f * g ∈ poles q (m + n) :=
  mul_mem_poles_of_le (fun k hk => hf k hk.le) hg

theorem coe_mul_mem_poles {P : K[X]} (hP : P.natDegree ≤ m) (hg : g ∈ poles q n) : (P : K⟦X⟧) * g ∈ poles q (m + n) := by
  refine mul_mem_poles_of_le (fun k hk => ?_) hg
  rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_pow_le hP).trans_lt (by linarith))

theorem poles_mono (q : K[X]) : Monotone (poles q) := fun m n h f hf => by
  simpa [h] using coe_mul_mem_poles (P := 1) (m := n - m) (by simp) hf

theorem coe_mem_poles {P : K[X]} (hP : P.natDegree < n) : (P : K⟦X⟧) ∈ poles q n :=
  mem_poles_of_eq (q ^ n * P) ((Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_pow_le le_rfl).trans_lt (by linarith)) (by simp)

theorem Unital.inv_mem_poles (hq : Unital q) : (q : K⟦X⟧)⁻¹ ∈ poles q 1 :=
  mem_poles_of_eq 1 (by simp) (by simpa using hq.mul_inv)

theorem derivative_mem_poles (hf : f ∈ poles q n) : derivative f ∈ poles q (n + 1) := by
  rcases n with _ | n
  · simp [show f = 0 by simpa using hf]
  obtain ⟨P, hP, e⟩ := mem_poles.1 hf
  have hP := Polynomial.natDegree_le_of_degree_le hP.le
  have d (P : K[X]) : P.derivative.natDegree ≤ P.natDegree := P.natDegree_derivative_le.trans (Nat.sub_le ..)
  refine mem_poles_of_eq (q * P.derivative - Polynomial.C (n + 1 : K) * (q.derivative * P)) ?_ ?_
  · refine (Polynomial.natDegree_sub_le_of_le (Polynomial.natDegree_mul_le_of_le le_rfl ((d P).trans hP))
      ((Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le_of_le (d q) hP))).trans_lt ?_
    rw [max_self]
    linarith
  · simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, ← derivative_coe, ← e]
    simp
    ring

theorem Unital.proj_mem (hq : Unital q) (n : ℕ) (f : K⟦X⟧) : proj q n f ∈ poles q n :=
  hq.mem_poles.2 ⟨_, degree_trunc_lt .., rfl⟩

theorem Unital.proj_eq_self (hq : Unital q) (h : f ∈ poles q n) : proj q n f = f := by
  rw [proj_apply, coe_numer h, hq.inv_cancel]

theorem proj_eq_zero (h : X ^ ((q.natDegree + 1) * n) ∣ f) : proj q n f = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [proj_apply, numer, mul_left_comm, trunc_X_pow_self_mul, Polynomial.coe_zero, mul_zero]

theorem Unital.pow_mul_sub_proj (hq : Unital q) (n : ℕ) (f : K⟦X⟧) :
    (q : K⟦X⟧) ^ n * (f - proj q n f) = (q : K⟦X⟧) ^ n * f - (numer q n f : K⟦X⟧) := by
  rw [mul_sub, proj_apply, hq.cancel]

theorem Unital.dvd_sub_proj (hq : Unital q) (n : ℕ) (f : K⟦X⟧) : X ^ ((q.natDegree + 1) * n) ∣ f - proj q n f := by
  rw [← hq.inv_cancel n (f - _), hq.pow_mul_sub_proj]
  exact (X_pow_dvd_iff.2 fun k hk => by rw [coeff_sub_numer, ite_eq_left hk]).mul_left _

theorem Unital.proj_proj (hq : Unital q) (m n : ℕ) (f : K⟦X⟧) : proj q m (proj q n f) = proj q (min m n) f := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, eq_comm, ← sub_eq_zero, ← map_sub]
    exact proj_eq_zero ((pow_dvd_pow _ (Nat.mul_le_mul_left _ h)).trans (hq.dvd_sub_proj n f))
  · rw [min_eq_right h, hq.proj_eq_self (poles_mono q h (hq.proj_mem n f))]

theorem level_lt : k / (q.natDegree + 1) < n ↔ k < (q.natDegree + 1) * n := by
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), mul_comm]

theorem le_level : n ≤ k / (q.natDegree + 1) ↔ (q.natDegree + 1) * n ≤ k := by rw [← not_lt, level_lt, not_lt]

theorem Unital.basis_mem (hq : Unital q) (h : k < (q.natDegree + 1) * n) : basis q k ∈ poles q n := by
  refine poles_mono q (Nat.add_one_le_of_lt (level_lt.2 h)) fun l hl => ?_
  rw [basis, hq.cancel, coeff_X_pow, ite_eq_right ((level_lt.1 (Nat.lt_add_one _)).trans_le hl).ne']

theorem Unital.coord_eq_zero (hq : Unital q) (hf : f ∈ poles q n) (h : (q.natDegree + 1) * n ≤ k) : coord q k f = 0 := by
  simp [coord_apply, hq.proj_eq_self (poles_mono q (le_level.2 h) hf)]

theorem Unital.coord_basis (hq : Unital q) (k l : ℕ) : coord q k (basis q l) = if k = l then 1 else 0 := by
  rcases lt_or_ge (l / (q.natDegree + 1)) (k / (q.natDegree + 1)) with h | h
  · rw [hq.coord_eq_zero (hq.basis_mem (level_lt.1 h)) (Nat.mul_div_le ..), ite_eq_right (by rintro rfl; exact h.false)]
  rw [coord_apply, basis, proj_eq_zero ((pow_dvd_pow _ (le_level.1 h)).mul_left _), sub_zero]
  rcases h.eq_or_lt with h | h
  · rw [h, hq.cancel, coeff_X_pow]
  · have := Nat.lt_of_div_lt_div h
    rw [← mul_assoc, coeff_mul_X_pow', ite_eq_right this.not_ge, ite_eq_right this.ne]

theorem Unital.proj_eq_sum (hq : Unital q) (n : ℕ) (f : K⟦X⟧) :
    proj q n f = ∑ k ∈ range ((q.natDegree + 1) * n), coord q k f • basis q k := by
  induction n with
  | zero => simpa using hq.proj_mem 0 f
  | succ n ih =>
    have le := Nat.mul_le_mul_left (q.natDegree + 1) (Nat.le_add_right n 1)
    have e : proj q (n + 1) f = proj q n f + proj q (n + 1) (f - proj q n f) := by simp [hq.proj_proj]
    rw [e, ← sum_range_add_sum_Ico _ le, ← ih, add_right_inj, proj_apply, numer, trunc_apply, ← sum_Ico_consecutive _ (Nat.zero_le _) le,
      sum_eq_zero, zero_add, ← Polynomial.coeToPowerSeries.ringHom_apply (φ := ∑ _ ∈ _, _), map_sum, mul_sum]
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico, ← le_level, ← level_lt] at hk
      rw [coord_apply, basis, show k / (q.natDegree + 1) = n by omega, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, smul_eq_C_mul, mul_left_comm]
    · intro k hk
      rw [X_pow_dvd_iff.1 ((hq.dvd_sub_proj n f).mul_left _) k (mem_Ico.1 hk).2, map_zero]

theorem Unital.coord_proj (hq : Unital q) (k n : ℕ) (f : K⟦X⟧) :
    coord q k (proj q n f) = if k < (q.natDegree + 1) * n then coord q k f else 0 := by
  simp [hq.proj_eq_sum, hq.coord_basis]

theorem Unital.coeff_mul_proj (hq : Unital q) (h : k < n) (g f : K⟦X⟧) : coeff k (g * proj q n f) = coeff k (g * f) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← mul_sub]
  exact X_pow_dvd_iff.1 ((hq.dvd_sub_proj n f).mul_left _) k (h.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem Unital.coeff_proj (hq : Unital q) (h : k < n) (f : K⟦X⟧) : coeff k (proj q n f) = coeff k f := by
  simpa using hq.coeff_mul_proj h 1 f

theorem Unital.ext_coord (hq : Unital q) (h : ∀ k, coord q k f = coord q k g) : f = g := ext fun k => by
  rw [← hq.coeff_proj k.lt_succ_self f, ← hq.coeff_proj k.lt_succ_self g]
  simp only [hq.proj_eq_sum, h]

theorem Unital.mem_poles_iff_coord (hq : Unital q) : f ∈ poles q n ↔ ∀ k, (q.natDegree + 1) * n ≤ k → coord q k f = 0 := by
  refine ⟨fun h k => hq.coord_eq_zero h, fun h => ?_⟩
  rw [hq.ext_coord (f := f) (g := proj q n f) fun k => by simpa [hq.coord_proj] using h k]
  exact hq.proj_mem n f

theorem Unital.poles_eq_span (hq : Unital q) (n : ℕ) :
    poles q n = .span K (Set.range fun k : Fin ((q.natDegree + 1) * n) => basis q k) := by
  refine le_antisymm (fun f h => ?_) (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => hq.basis_mem k.2))
  rw [← hq.proj_eq_self h, hq.proj_eq_sum]
  exact sum_mem fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, mem_range.1 hk⟩, rfl⟩)

theorem Unital.finiteDimensional (hq : Unital q) (n : ℕ) : FiniteDimensional K (poles q n) :=
  hq.poles_eq_span n ▸ FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem Within.bd (h : Within q ε b f) : Bd b f := fun k => by simpa using h 0 k (by simp)

theorem Within.nonneg (h : Within q ε b f) : 0 ≤ b := h.bd.nonneg

theorem Within.mono (h : Within q ε a f) (hδ : δ ≤ ε) (hab : a ≤ b) : Within q δ b f := fun n k hk =>
  (h n k hk).trans (by have := h.nonneg.trans hab; gcongr)

theorem within_zero (hb : 0 ≤ b) : Within q ε b 0 := fun n k _ => by simp only [mul_zero, map_zero, norm_zero]; positivity

theorem Within.smul (h : Within q ε b f) (c : K) : Within q ε (‖c‖ * b) (c • f) := fun n k hk => by
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h n k hk) (norm_nonneg c)

theorem Within.neg (h : Within q ε b f) : Within q ε b (-f) := by simpa using h.smul (-1)

theorem within_iff_numer : Within q ε b f ↔ ∀ n : ℕ, Bd (b * Real.exp (-ε * n)) ((q : K⟦X⟧) ^ n * f - (numer q n f : K⟦X⟧)) := by
  refine ⟨fun h n k => ?_, fun h n k hk => by simpa only [coeff_sub_numer, ite_eq_right hk.not_gt] using h n k⟩
  have := h.nonneg
  rw [coeff_sub_numer]
  split_ifs with hk
  exacts [by rw [norm_zero]; positivity, h n k (not_lt.1 hk)]

variable [IsUltrametricDist K]

theorem Within.add (hf : Within q ε b f) (hg : Within q ε b g) : Within q ε b (f + g) := fun n k hk => by
  rw [mul_add, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf n k hk) (hg n k hk))

theorem Within.sub (hf : Within q ε b f) (hg : Within q ε b g) : Within q ε b (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem Within.sum {s : Finset ι} {f : ι → K⟦X⟧} (hb : 0 ≤ b) (h : ∀ i ∈ s, Within q ε b (f i)) : Within q ε b (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => Within.add) (within_zero hb) h

theorem Unital.bd_numer (hq : Unital q) (h : Bd b f) (n : ℕ) : Bd b (numer q n f : K⟦X⟧) := ((hq.bd_pow n).unit_mul h).trunc _

theorem Unital.bd_proj (hq : Unital q) (h : Bd b f) (n : ℕ) : Bd b (proj q n f) := (hq.bd_inv_pow n).unit_mul (hq.bd_numer h n)

theorem Unital.bd_basis (hq : Unital q) (k : ℕ) : Bd 1 (basis q k) := (hq.bd_inv_pow _).unit_mul (bd_X_pow k)

theorem Unital.norm_coord_le (hq : Unital q) (h : Bd b f) (k : ℕ) : ‖coord q k f‖ ≤ b :=
  (hq.bd_pow _).unit_mul (h.sub (hq.bd_proj h _)) k

theorem Unital.bd_iff_coord (hq : Unital q) : Bd b f ↔ ∀ k, ‖coord q k f‖ ≤ b := by
  refine ⟨hq.norm_coord_le, fun h k => ?_⟩
  rw [← hq.coeff_proj k.lt_succ_self, hq.proj_eq_sum]
  exact Bd.sum ((norm_nonneg _).trans (h 0)) (fun l _ => ((hq.bd_basis l).smul _).mono (by simpa using h l)) k

theorem Unital.within_iff_proj (hq : Unital q) : Within q ε b f ↔ ∀ n : ℕ, Bd (b * Real.exp (-ε * n)) (f - proj q n f) := by
  simp only [within_iff_numer, ← hq.pow_mul_sub_proj, hq.bd_pow_mul]

theorem Unital.within_iff_exists (hq : Unital q) : Within q ε b f ↔ ∀ n : ℕ, ∃ g ∈ poles q n, Bd (b * Real.exp (-ε * n)) (f - g) := by
  refine ⟨fun h n => ⟨_, hq.proj_mem n f, hq.within_iff_proj.1 h n⟩, fun h n k hk => ?_⟩
  obtain ⟨g, hg, h⟩ := h n
  simpa only [mul_sub, map_sub, hg k hk, sub_zero] using (hq.bd_pow n).unit_mul h k

theorem Unital.within_iff_coord (hq : Unital q) (hε : 0 ≤ ε) :
    Within q ε b f ↔ ∀ k, ‖coord q k f‖ ≤ b * Real.exp (-ε * (k / (q.natDegree + 1) : ℕ)) := by
  rw [hq.within_iff_proj]
  refine ⟨fun h k => (hq.bd_pow _).unit_mul (h _) k, fun h n => hq.bd_iff_coord.2 fun k => ?_⟩
  have hb : 0 ≤ b := by simpa using (norm_nonneg _).trans (h 0)
  rw [map_sub, hq.coord_proj]
  split_ifs with hk
  · rw [sub_self, norm_zero]; positivity
  · have := le_level.2 (not_lt.1 hk)
    rw [sub_zero]
    exact (h k).trans (by simp only [neg_mul]; gcongr)

theorem Unital.within_proj (hq : Unital q) (h : Within q ε b f) (n : ℕ) : Within q ε b (proj q n f) :=
  hq.within_iff_proj.2 fun m => (hq.bd_proj (hq.within_iff_proj.1 h m) n).congr (by simp [hq.proj_proj, min_comm])

end
end PCurvatureTheory.Trace
