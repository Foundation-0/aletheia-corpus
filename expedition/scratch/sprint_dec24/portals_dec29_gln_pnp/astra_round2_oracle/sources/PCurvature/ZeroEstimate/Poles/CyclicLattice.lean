import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Valuation.Basic

namespace PCurvatureTheory.Zero.Poles
variable {R M Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrderedCommGroupWithZero Γ]

def Leibniz (w : Valuation R Γ) (D : M →+ M) : Prop := ∀ c, ∃ c', w c' ≤ w c ∧ ∀ u, D (c • u) = c' • u + c • D u

variable {w : Valuation R Γ} {D : M →+ M} (hD : Leibniz w D) (ℓ : M →ₗ[R] R)
include hD

theorem Leibniz.iterate_smul (u : M) (n : ℕ) (c : R) :
    D^[n] (c • u) - c • D^[n] u ∈ AddSubmonoid.closure {x | ∃ c', w c' ≤ w c ∧ ∃ i < n, x = c' • D^[i] u} := by
  induction n generalizing c u with
  | zero => simp
  | succ n ih =>
    obtain ⟨c', hc, h⟩ := hD c
    rw [Function.iterate_succ_apply, h, iterate_map_add, add_sub_assoc, ← sub_add_cancel (D^[n] (c' • u)) (c' • D^[n] u)]
    refine add_mem (add_mem (AddSubmonoid.closure_mono ?_ (ih u c')) (AddSubmonoid.subset_closure ⟨c', hc, n, by omega, rfl⟩))
      (AddSubmonoid.closure_mono ?_ (ih (D u) c))
    · rintro _ ⟨a, ha, i, hi, rfl⟩; exact ⟨a, ha.trans hc, i, by omega, rfl⟩
    · rintro _ ⟨a, ha, i, hi, rfl⟩; exact ⟨a, ha, i + 1, by omega, rfl⟩

theorem Leibniz.sub_le {u : M} {n : ℕ} {γ : Γ} (h : ∀ i < n, w (ℓ (D^[i] u)) ≤ γ) (c : R) :
    w (ℓ (D^[n] (c • u)) - c * ℓ (D^[n] u)) ≤ w c * γ := by
  rw [← smul_eq_mul, ← map_smul, ← map_sub]
  refine AddSubmonoid.closure_induction (motive := fun x _ => w (ℓ x) ≤ w c * γ) ?_ (by simp) ?_ (hD.iterate_smul u n c)
  · rintro _ ⟨a, ha, i, hi, rfl⟩; simpa using mul_le_mul' ha (h i hi)
  · intro x y _ _ hx hy; rw [map_add]; exact w.map_add_le hx hy

theorem Leibniz.smul_le {u : M} {n : ℕ} {γ : Γ} (h : ∀ i ≤ n, w (ℓ (D^[i] u)) ≤ γ) (c : R) : w (ℓ (D^[n] (c • u))) ≤ w c * γ := by
  simpa using w.map_add_le (y := c * ℓ (D^[n] u)) (hD.sub_le ℓ (fun i (hi : i < n) => h i hi.le) c)
    (by rw [map_mul]; exact mul_le_mul' le_rfl (h n le_rfl))

theorem Leibniz.early {v : M} {r m : ℕ} (dep : ¬LinearIndependent R fun i : Fin (r + 1) => D^[i] v) (hw : ∀ c, w c = 0 → c = 0)
    {a : Fin m → R} (ha : ∀ i, w (a i) ≤ 1) (monic : D^[m] v = ∑ i, a i • D^[i] v) {γ : Γ} (h : ∀ i < r, w (ℓ (D^[i] v)) ≤ γ) (n : ℕ) :
    w (ℓ (D^[n] v)) ≤ γ := by
  classical
  have sum {k} (n : ℕ) (f : Fin k → M) : ℓ (D^[n] (∑ i, f i)) = ∑ i, ℓ (D^[n] (f i)) := by
    induction n generalizing f <;> simp [*]
  let β n := w (ℓ (D^[n] v))
  obtain ⟨k, hk, first⟩ : ∃ k, (∀ n, β n ≤ β k) ∧ ∀ i < k, β i < β k := by
    have ex : ∃ k, ∀ n, β n ≤ β k := by
      obtain ⟨k, -, hk⟩ := (Finset.range (m + 1)).exists_max_image β (by simp)
      refine ⟨k, fun n => ?_⟩
      induction n using Nat.strong_induction_on with | _ n ih
      obtain hn | hn := lt_or_ge n m
      · exact hk n (by simp; omega)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      show w _ ≤ _
      rw [Function.iterate_add_apply, monic, sum]
      refine w.map_sum_le fun i _ => (hD.smul_le ℓ (fun j hj => ?_) _).trans (mul_le_of_le_one_left' (ha i))
      rw [← Function.iterate_add_apply]; exact ih _ (by omega)
    exact ⟨_, Nat.find_spec ex, fun i hi => lt_of_not_ge fun h => Nat.find_min ex hi fun n => (Nat.find_spec ex n).trans h⟩
  refine (hk n).trans (le_of_not_gt fun big => ?_)
  have pos : 0 < β k := lt_of_le_of_lt zero_le big
  have hr : r ≤ k := le_of_not_gt fun hk => (h k hk).not_gt big
  obtain ⟨c, rel, j₀, h₀⟩ := Fintype.not_linearIndependent_iff.1 dep
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => toLex (w (c i), i)
  simp only [Prod.Lex.toLex_le_toLex'] at hj
  have cpos : 0 < w (c j) := lt_of_lt_of_le (zero_lt_iff.2 (mt (hw _) h₀)) (hj j₀).1
  obtain ⟨s, hs⟩ : ∃ s, k = s + j := ⟨k - j, by omega⟩
  let b := (Finset.range k).sup β
  have hb : w (c j) * b < w (c j) * β k :=
    mul_lt_mul_of_pos_left ((Finset.sup_lt_iff (bot_le.trans_lt pos)).2 fun i hi => first i (by simpa using hi)) cpos
  have low {i l : ℕ} (h : l + i < k) : w (ℓ (D^[l] (D^[i] v))) ≤ b := by
    rw [← Function.iterate_add_apply]; exact Finset.le_sup (f := β) (by simpa)
  have top : w (ℓ (D^[s] (c j • D^[j] v))) = w (c j) * β k := by
    have e : w (c j * ℓ (D^[s] (D^[j] v))) = w (c j) * β k := by rw [map_mul, ← Function.iterate_add_apply, hs]
    rw [← e] at hb ⊢
    exact w.map_eq_of_sub_lt ((hD.sub_le ℓ (fun l hl => low (by omega)) _).trans_lt hb)
  have := w.map_sum_eq_of_lt (f := fun i => ℓ (D^[s] (c i • D^[i] v))) (Finset.mem_univ j) fun i hi => by
    rw [top]
    obtain lt | eq := (hj i).1.lt_or_eq
    · exact (hD.smul_le ℓ (fun l _ => by rw [← Function.iterate_add_apply]; exact hk _) _).trans_lt (mul_lt_mul_of_pos_right lt pos)
    · have : i < j := ((hj i).2 eq).lt_of_ne (by simpa using hi)
      exact (hD.smul_le ℓ (fun l hl => low (by omega)) _).trans_lt (eq ▸ hb)
  rw [← sum, rel, top] at this
  exact (mul_pos cpos pos).ne (by simpa using this)

end PCurvatureTheory.Zero.Poles
