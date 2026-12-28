import ContextualityWignerMagic.QutritClifford

/-!
# Negativity obstruction and exact depolarising thresholds
-/

namespace ContextualityWignerMagic
open Eis M3

/-! ## Stabiliser operations and the negativity obstruction -/

/-- Rational mixture of a finite family. -/
def mixture {n : Nat} (w : Fin n → Rat) (rho : Fin n → M3) : M3 :=
  fun i j => fsum (fun k => ofRat (w k) * rho k i j)

/-- States obtained from pure stabiliser states by Clifford generators and finite rational
mixing: exactly the rational stabiliser polytope closed under Clifford operations. -/
inductive Reach : M3 → Prop
  | pure (m : Fin 4) (k : Fin 3) : Reach (stab m k)
  | clifford (g : Gen) {rho : M3} : Reach rho → Reach (g.apply rho)
  | mix {n : Nat} (w : Fin n → Rat) (rho : Fin n → M3) :
      (∀ k, 0 ≤ w k) → fsum w = 1 → (∀ k, Reach (rho k)) → Reach (mixture w rho)

theorem fsum_a : {n : Nat} → (f : Fin n → Eis) → (fsum f).a = fsum (fun k => (f k).a)
  | 0, _ => rfl
  | n + 1, f => by
    have h := fsum_a (n := n) (fun k => f k.succ)
    simp only [fsum, add_a, h]

theorem wig_mixture {n : Nat} (w : Fin n → Rat) (rho : Fin n → M3) (q p : Fin 3) :
    wig q p (mixture w rho) = fsum (fun k => w k * wig q p (rho k)) := by
  have h : wigE q p (mixture w rho) = fsum (fun k => ofRat (w k) * wigE q p (rho k)) := by
    simp only [wig_explicit, mixture, ← fsum_mul_left, ← fsum_add]
    congr 1; funext k; grind
  unfold wig
  rw [h, fsum_a]
  congr 1; funext k
  simp only [mul_a, ofRat_a, ofRat_b]; grind

theorem sum9_fsum {n : Nat} (f : Fin n → Fin 3 → Fin 3 → Rat) :
    sum9 (fun q p => fsum (fun k => f k q p)) = fsum (fun k => sum9 (f k)) := by
  simp only [sum9, fsum_add]

theorem sum9_mul (c : Rat) (f : Fin 3 → Fin 3 → Rat) :
    sum9 (fun q p => c * f q p) = c * sum9 f := by
  simp only [sum9]; grind

theorem wnorm_of_nonneg {rho : M3} (h : ∀ q p, 0 ≤ wig q p rho) :
    wnorm rho = sum9 (fun q p => wig q p rho) := by
  unfold wnorm
  simp only [rabs_of_nonneg (h _ _)]

/-- Mixing preserves non-negativity, for arbitrary non-negative inputs. -/
theorem mixture_nonneg {n : Nat} (w : Fin n → Rat) (rho : Fin n → M3) (hw : ∀ k, 0 ≤ w k)
    (h : ∀ k q p, 0 ≤ wig q p (rho k)) (q p : Fin 3) : 0 ≤ wig q p (mixture w rho) := by
  rw [wig_mixture]
  exact fsum_nonneg _ (fun k => Rat.mul_nonneg (hw k) (h k q p))

/-- Stabiliser-reachable states have a non-negative, normalised Wigner function. -/
theorem reach_nonneg {rho : M3} (h : Reach rho) :
    (∀ q p, 0 ≤ wig q p rho) ∧ sum9 (fun q p => wig q p rho) = 1 := by
  induction h with
  | pure m k =>
    exact ⟨stab_nonneg m k, by rw [wig_sum, stab_trace]; rfl⟩
  | clifford g _ ih =>
    refine ⟨fun q p => by rw [wig_covariance]; exact ih.1 _ _, ?_⟩
    simp only [wig_covariance]
    rw [sum9_map g (fun q p => wig q p _)]; exact ih.2
  | mix w rho hw hs _ ih =>
    refine ⟨mixture_nonneg w rho hw (fun k => (ih k).1), ?_⟩
    simp only [wig_mixture]
    rw [sum9_fsum]
    simp only [sum9_mul, (ih _).2]
    rw [← hs]; congr 1; funext k; grind

theorem reach_wnorm {rho : M3} (h : Reach rho) : wnorm rho = 1 := by
  rw [wnorm_of_nonneg (reach_nonneg h).1]; exact (reach_nonneg h).2

/-- Obstruction: one negative value excludes a state from the stabiliser polytope. -/
theorem negativity_obstruction {rho : M3} (q p : Fin 3) (h : wig q p rho < 0) : ¬ Reach rho := by
  intro hr
  exact absurd ((reach_nonneg hr).1 q p) (Rat.not_le.mpr h)

/-! ## Magic states -/

/-- Rational pure-state projector `v vᵀ / n`. -/
def ratProj (v : Fin 3 → Rat) (n : Rat) : M3 := fun i j => ofRat (v i * v j / n)

/-- `(|1⟩ - |2⟩)/√2`. -/
def strange : M3 := ratProj (fun i => if i = 0 then 0 else if i = 1 then 1 else -1) 2
/-- `(-|0⟩ + 2|1⟩ - |2⟩)/√6`. -/
def norrell : M3 := ratProj (fun i => if i = 1 then 2 else -1) 6
/-- `diag(1,1,-1)` applied to the uniform superposition. -/
def signDiag : M3 := ratProj (fun i => if i = 2 then -1 else 1) 3

theorem magic_projectors : ∀ i j : Fin 3,
    mul strange strange i j = strange i j ∧ mul norrell norrell i j = norrell i j ∧
      mul signDiag signDiag i j = signDiag i j := by decide +kernel
theorem magic_traces : tr strange = 1 ∧ tr norrell = 1 ∧ tr signDiag = 1 := by decide +kernel

theorem strange_wigner : ∀ q p : Fin 3,
    wig q p strange = if q = 0 ∧ p = 0 then -1 / 3 else 1 / 6 := by
  simp only [wig_eq]; decide +kernel
theorem norrell_wigner : ∀ q p : Fin 3,
    wig q p norrell = if p ≠ 0 then 1 / 6 else if q = 1 then 1 / 3 else -1 / 6 := by
  simp only [wig_eq]; decide +kernel
theorem signDiag_wigner : ∀ q p : Fin 3,
    wig q p signDiag = if q = 2 then (if p = 0 then 1 / 3 else 0)
      else (if p = 0 then -1 / 9 else 2 / 9) := by
  simp only [wig_eq]; decide +kernel

/-- `ℓ¹` norms: `5/3`, `5/3` and `13/9`. -/
theorem magic_wnorms : wnorm strange = 5 / 3 ∧ wnorm norrell = 5 / 3 ∧ wnorm signDiag = 13 / 9 := by
  simp only [wnorm, strange_wigner, norrell_wigner, signDiag_wigner]; decide +kernel

theorem magic_not_reachable : ¬ Reach strange ∧ ¬ Reach norrell ∧ ¬ Reach signDiag :=
  ⟨negativity_obstruction 0 0 (by rw [strange_wigner]; decide +kernel),
    negativity_obstruction 0 0 (by rw [norrell_wigner]; decide +kernel),
    negativity_obstruction 0 0 (by rw [signDiag_wigner]; decide +kernel)⟩

/-! ## Depolarising thresholds -/

/-- `(1-t) ρ + t 1/3`. -/
def depol (t : Rat) (rho : M3) : M3 := fun i j =>
  ofRat (1 - t) * rho i j + ofRat (t / 3) * one i j

theorem wig_one (q p : Fin 3) : wig q p one = 1 / 3 := by
  rw [wig_eq]; revert q p; decide +kernel

theorem wig_depol (t : Rat) (rho : M3) (q p : Fin 3) :
    wig q p (depol t rho) = (1 - t) * wig q p rho + t / 9 := by
  have h : wigE q p (depol t rho) = ofRat (1 - t) * wigE q p rho + ofRat (t / 3) * wigE q p one := by
    simp only [wig_explicit, depol]; grind
  have h1 := wig_one q p
  unfold wig at h1 ⊢
  rw [h]
  simp only [add_a, mul_a, ofRat_a, ofRat_b, h1]
  grind

/-- Wigner non-negativity of the noisy Strange state holds exactly from `t = 3/4`. -/
theorem strange_threshold (t : Rat) (h1 : t ≤ 1) :
    (∀ q p, 0 ≤ wig q p (depol t strange)) ↔ 3 / 4 ≤ t := by
  simp only [wig_depol, strange_wigner]
  constructor
  · intro h; have := h 0 0; simp only [and_self, reduceIte] at this; grind
  · intro h q p; split <;> grind

theorem strange_negative_below (t : Rat) (h : t < 3 / 4) : wig 0 0 (depol t strange) < 0 := by
  rw [wig_depol, strange_wigner]; simp only [and_self, reduceIte]; grind

theorem strange_critical : wig 0 0 (depol (3 / 4) strange) = 0 := by
  rw [wig_depol, strange_wigner]; decide +kernel

/-- The noisy Norrell state crosses at `t = 3/5`, although its norm equals the Strange norm. -/
theorem norrell_threshold (t : Rat) (h1 : t ≤ 1) :
    (∀ q p, 0 ≤ wig q p (depol t norrell)) ↔ 3 / 5 ≤ t := by
  simp only [wig_depol, norrell_wigner]
  constructor
  · intro h; have := h 0 0; simp at this; grind
  · intro h q p; split
    · grind
    · split <;> grind

theorem signDiag_threshold (t : Rat) (h1 : t ≤ 1) :
    (∀ q p, 0 ≤ wig q p (depol t signDiag)) ↔ 1 / 2 ≤ t := by
  simp only [wig_depol, signDiag_wigner]
  constructor
  · intro h; have := h 0 0; simp at this; grind
  · intro h q p; split
    · split <;> grind
    · split <;> grind

/-- Index the twelve stabiliser states by `3m + k`. -/
def stab12 (i : Fin 12) : M3 := stab ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩

/-- Constant and linear parts of explicit mixing weights: weight `(4-4t)/8` on the eight lines
missing the origin plus `(4t-3)/3` on the computational basis. -/
def weightConst (i : Fin 12) : Rat :=
  (if onLine ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ 0 0 then 0 else 1 / 2)
    + (if i.val / 3 = 3 then -1 else 0)
/-- Linear part. -/
def weightLin (i : Fin 12) : Rat :=
  (if onLine ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ 0 0 then 0 else -1 / 2)
    + (if i.val / 3 = 3 then 4 / 3 else 0)

theorem strange_decomposition (t : Rat) :
    mixture (fun i => weightConst i + t * weightLin i) stab12 = depol t strange := by
  have hc : ∀ i j : Fin 3, mixture weightConst stab12 i j = strange i j := by decide +kernel
  have hl : ∀ i j : Fin 3, mixture weightLin stab12 i j
      = ofRat (1 / 3) * one i j - strange i j := by decide +kernel
  funext i j
  have h : mixture (fun i => weightConst i + t * weightLin i) stab12 i j
      = mixture weightConst stab12 i j + ofRat t * mixture weightLin stab12 i j := by
    unfold mixture
    rw [← fsum_mul_left, ← fsum_add]
    congr 1; funext k
    have : ofRat (weightConst k + t * weightLin k)
        = ofRat (weightConst k) + ofRat t * ofRat (weightLin k) := by ext <;> simp <;> grind
    rw [this]; grind
  rw [h, hc, hl]
  unfold depol
  have e1 : ofRat (1 - t) = 1 - ofRat t := by ext <;> simp <;> grind
  have e2 : ofRat (t / 3) = ofRat t * ofRat (1 / 3) := by ext <;> simp <;> grind
  rw [e1, e2]; grind

/-- Sharpness: for `0 ≤ t ≤ 1` the noisy Strange state lies in the stabiliser polytope exactly
when `t ≥ 3/4`, so Wigner negativity and polytope exclusion coincide on this line. -/
theorem strange_polytope_sharp (t : Rat) (h1 : t ≤ 1) :
    Reach (depol t strange) ↔ 3 / 4 ≤ t := by
  constructor
  · intro h; exact (strange_threshold t h1).mp (reach_nonneg h).1
  · intro h
    rw [← strange_decomposition t]
    refine Reach.mix _ _ ?_ ?_ (fun k => Reach.pure _ _)
    · have hv : ∀ i : Fin 12, (weightConst i, weightLin i) ∈
          [((0 : Rat), (0 : Rat)), (1 / 2, -1 / 2), (-1, 4 / 3), (-1 / 2, 5 / 6)] := by
        decide +kernel
      intro i
      have := hv i
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> grind
    · have hc : fsum weightConst = 1 := by decide +kernel
      have hl : fsum weightLin = 0 := by decide +kernel
      rw [fsum_add, fsum_mul_left, hc, hl]; grind

end ContextualityWignerMagic
