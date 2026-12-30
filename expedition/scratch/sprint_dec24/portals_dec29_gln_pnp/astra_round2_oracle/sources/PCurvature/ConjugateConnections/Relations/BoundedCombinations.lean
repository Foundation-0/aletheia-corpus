import PCurvature.ConjugateConnections.GaussLemma.Main

namespace PCurvatureTheory.Conjugate.Relations
open Polynomial Matrix Module
open scoped PowerSeries

variable {K L μ κ : Type} [Field K] [Field L] [Fintype μ]

@[simp] theorem coe_sum (t : Finset κ) (p : κ → K[X]) : ((∑ j ∈ t, p j : K[X]) : K⟦X⟧) = ∑ j ∈ t, (p j : K⟦X⟧) :=
  map_sum coeToPowerSeries.ringHom p t

@[simp] theorem map_coe (σ : K →+* L) (p : K[X]) : PowerSeries.map σ (p : K⟦X⟧) = (p.map σ : L[X]) := by ext; simp

theorem map_mix (σ : K →+* L) (a : ℕ → ℕ) (n : ℕ) (f : K⟦X⟧) : PowerSeries.map σ (mix a n f) = mix a n (PowerSeries.map σ f) := by
  ext; simp [mix]

noncomputable def comb (h : μ → K[X]) (y : μ → K⟦X⟧) : K⟦X⟧ := ∑ j, (h j : K⟦X⟧) * y j

section
variable (g h : μ → K[X]) (y z : μ → K⟦X⟧) (p : K[X]) (f : K⟦X⟧)

theorem add_comb : comb (fun j => g j + h j) y = comb g y + comb h y := by simp [comb, add_mul, Finset.sum_add_distrib]
theorem sub_comb : comb (fun j => g j - h j) y = comb g y - comb h y := by simp [comb, sub_mul]
theorem mul_comb : comb (fun j => p * h j) y = p * comb h y := by simp [comb, Finset.mul_sum, mul_assoc]
theorem one_comb [DecidableEq μ] (j : μ) : comb ((1 : Matrix μ μ K[X]) j) y = y j := by simp [comb, one_apply, apply_ite]
theorem comb_sub : comb h (fun j => y j - z j) = comb h y - comb h z := by simp [comb, mul_sub]
theorem comb_mul : comb h (fun j => f * y j) = f * comb h y := by simp [comb, Finset.mul_sum, mul_left_comm]

theorem comb_comb (B : Matrix μ μ K[X]) : comb (fun k => ∑ j, h j * B j k) y = comb h fun j => comb (B j) y := by
  simp only [comb, coe_sum, coe_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem map_comb (σ : K →+* L) : PowerSeries.map σ (comb h y) = comb (fun j => (h j).map σ) fun j => PowerSeries.map σ (y j) := by
  simp only [comb, map_sum, map_mul, map_coe]

theorem derivative_comb {q : K[X]} {A : Matrix μ μ K[X]} {y : μ → K⟦X⟧} (hy : ∀ j, q * PowerSeries.derivative (y j) = comb (A j) y) :
    q * PowerSeries.derivative (comb h y) = q * comb (fun j => derivative (h j)) y + comb h fun j => comb (A j) y := by
  simp only [← hy]
  simp only [comb, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end

structure Sol (K μ : Type) [Field K] [Fintype μ] where
  q : K[X]
  A : Matrix μ μ K[X]
  y : μ → K⟦X⟧
  ne : q ≠ 0
  eq : ∀ j, q * PowerSeries.derivative (y j) = comb (A j) y

namespace Sol
variable (T : Sol K μ) {c c' n n' : ℕ} {f : K⟦X⟧}

noncomputable def deg : ℕ := max T.q.natDegree (Finset.univ.sup fun j : μ × μ => (T.A j.1 j.2).natDegree)

theorem deg_q : T.q.natDegree ≤ T.deg := le_max_left ..

theorem deg_A (j k : μ) : (T.A j k).natDegree ≤ T.deg :=
  le_max_of_le_right (Finset.le_sup (f := fun j : μ × μ => (T.A j.1 j.2).natDegree) (Finset.mem_univ (j, k)))

def level (c n : ℕ) : Submodule K K⟦X⟧ where
  carrier := {f | ∃ h : μ → K[X], (∀ j, (h j).natDegree ≤ c + T.deg * n) ∧ (T.q : K⟦X⟧) ^ n * f = comb h T.y}
  zero_mem' := ⟨0, by simp [comb]⟩
  add_mem' := fun ⟨g, hg, eg⟩ ⟨h, hh, eh⟩ => ⟨fun j => g j + h j, fun j => natDegree_add_le_of_degree_le (hg j) (hh j), by rw [mul_add, eg, eh, add_comb]⟩
  smul_mem' := fun a _ ⟨h, hh, eh⟩ => ⟨fun j => C a * h j, fun j => (natDegree_C_mul_le ..).trans (hh j), by
    rw [mul_comb, ← eh, coe_C, PowerSeries.smul_eq_C_mul, mul_left_comm]⟩

variable {T}

theorem level_mono (hf : f ∈ T.level c n) (hc : c ≤ c') (hn : n ≤ n') : f ∈ T.level c' n' := by
  obtain ⟨h, hh, e⟩ := hf
  obtain ⟨s, rfl⟩ := exists_add_of_le hn
  exact ⟨fun j => T.q ^ s * h j, fun j => (natDegree_mul_le_of_le (natDegree_pow_le_of_le s T.deg_q) (hh j)).trans (by linarith), by
    rw [mul_comb, ← e, coe_pow]; ring⟩

theorem mul_mem_level {p : K[X]} (hp : p.natDegree ≤ c') : f ∈ T.level c n → p * f ∈ T.level (c' + c) n := fun ⟨h, hh, e⟩ =>
  ⟨fun j => p * h j, fun j => (natDegree_mul_le_of_le hp (hh j)).trans (by omega), by rw [mul_comb, ← e, mul_left_comm]⟩

theorem derivative_mem_level : f ∈ T.level c n → PowerSeries.derivative f ∈ T.level c (n + 1) := fun ⟨h, hh, e⟩ => by
  have hd (p : K[X]) : (derivative p).natDegree ≤ p.natDegree := (natDegree_derivative_le p).trans (Nat.sub_le ..)
  refine ⟨fun k => T.q * derivative (h k) + ∑ j, h j * T.A j k - C (n : K) * derivative T.q * h k, fun k => ?_, ?_⟩
  · have := natDegree_sub_le_of_le (natDegree_add_le_of_le (natDegree_mul_le_of_le T.deg_q ((hd _).trans (hh k)))
      (natDegree_sum_le_of_forall_le .univ _ fun j _ => natDegree_mul_le_of_le (hh j) (T.deg_A j k)))
      (natDegree_mul_le_of_le (((natDegree_C_mul_le (n : K) _).trans (hd _)).trans T.deg_q) (hh k))
    exact this.trans (by rw [mul_add]; omega)
  · have := Fund.leibniz_pow (fun f : K⟦X⟧ => PowerSeries.derivative f) (by simp) T.q n
    rw [sub_comb, add_comb, mul_comb, mul_comb, comb_comb, ← derivative_comb _ T.eq, ← e, Derivation.leibniz]
    simp only [smul_eq_mul, coe_mul, coe_C, ← PowerSeries.derivative_coe]
    rw [map_natCast]
    linear_combination -f * this

theorem mix_mem_level [CharZero K] (hf : f ∈ T.level c n) (a : ℕ → ℕ) (s : ℕ) : mix a s f ∈ T.level c (n + s) := by
  let g (j : ℕ) : K⟦X⟧ := .mk fun k => (k + j).choose j * PowerSeries.coeff (k + j) f
  have hg j : g j ∈ T.level c (n + j) := by
    induction j with
    | zero => rwa [show g 0 = f by ext; simp [g]]
    | succ j ih =>
      rw [← Submodule.smul_mem_iff _ (Nat.cast_add_one_ne_zero (R := K) j)]
      suffices (j + 1 : K) • g (j + 1) = PowerSeries.derivative (g j) from this ▸ derivative_mem_level ih
      ext k
      have := congrArg (Nat.cast (R := K)) (Nat.choose_succ_right_eq (k + 1 + j) j)
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_succ] at this
      simp only [g, PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, show k + (j + 1) = k + 1 + j by omega, smul_eq_mul]
      linear_combination PowerSeries.coeff (k + 1 + j) f * this
  rw [show mix a s f = ∑ j ∈ .range s, (a j : K) • g j by ext; simp [mix, g, mul_assoc]]
  exact sum_mem fun j hj => Submodule.smul_mem _ _ (level_mono (hg j) le_rfl (by grind))

theorem finrank_level (T : Sol K μ) (c n : ℕ) :
    Module.Finite K (T.level c n) ∧ finrank K (T.level c n) ≤ Fintype.card μ * (c + T.deg * n + 1) := by
  let b (j : μ × Fin (c + T.deg * n + 1)) : K⟦X⟧ := PowerSeries.X ^ (j.2 : ℕ) * T.y j.1
  have h : ∀ f ∈ T.level c n, LinearMap.mulLeft K ((T.q : K⟦X⟧) ^ n) f ∈ Submodule.span K (Set.range b) := fun f ⟨h, hh, e⟩ => by
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun j => (h j.1).coeff j.2, ?_⟩
    rw [LinearMap.mulLeft_apply, e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [(h j).as_sum_range' _ (Nat.lt_succ_of_le (hh j)), Finset.sum_range]
    simp [b, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, PowerSeries.smul_eq_C_mul, mul_assoc]
  have hi : Function.Injective (LinearMap.restrict _ h) := fun f g e =>
    Subtype.ext (mul_left_cancel₀ (a := (T.q : K⟦X⟧) ^ n) (by simp [T.ne]) (congrArg Subtype.val e))
  have := Module.Finite.span_of_finite K (Set.finite_range b)
  exact ⟨.of_injective _ hi, (LinearMap.finrank_le_finrank_of_injective hi).trans ((finrank_range_le_card b).trans (by simp))⟩

end Sol

theorem coe_dvd {p : K[X]} {n : ℕ} (hp : p ≠ 0) (hn : p.natDegree ≤ n) : (p : K⟦X⟧) ∣ PowerSeries.X ^ n := by
  obtain ⟨u, e, hu⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  generalize p.rootMultiplicity 0 = k at e
  simp only [map_zero, sub_zero, X_dvd_iff] at e hu
  have : k ≤ p.natDegree := by simpa using natDegree_le_of_dvd ⟨u, e⟩ hp
  rw [e, coe_mul, (PowerSeries.isUnit_iff_constantCoeff.2 (by simpa)).mul_right_dvd, coe_pow, coe_X]
  exact pow_dvd_pow _ (by omega)

theorem cancel_dvd {p : K[X]} {n k W : ℕ} {f : K⟦X⟧} (hp : p ≠ 0) (hn : p.natDegree ≤ n) (hW : n + k ≤ W) (h : PowerSeries.X ^ W ∣ (p : K⟦X⟧) * f) :
    PowerSeries.X ^ k ∣ f :=
  (mul_dvd_mul_iff_left (a := (p : K⟦X⟧)) (by simpa)).1 <|
    (mul_dvd_mul_right (coe_dvd hp hn) _).trans (pow_add (PowerSeries.X : K⟦X⟧) n k ▸ (pow_dvd_pow _ hW).trans h)

end PCurvatureTheory.Conjugate.Relations
