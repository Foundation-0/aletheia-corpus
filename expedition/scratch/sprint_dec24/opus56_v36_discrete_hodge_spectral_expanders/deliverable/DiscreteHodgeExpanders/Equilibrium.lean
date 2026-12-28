import DiscreteHodgeExpanders.Laplacian

/-!
# Equilibrium potentials, Kirchhoff balance and Rayleigh monotonicity
-/

namespace DiscreteHodgeExpanders

variable {n : Nat}

/-- `f` and `g` take the same values on the boundary set `B`. -/
def Agree (B : Fin n → Bool) (f g : Vec n) : Prop := ∀ v, B v = true → f v = g v

/-- Kirchhoff balance at every vertex outside the boundary set `B`. -/
def Equilibrium (W : Mat n n) (B : Fin n → Bool) (h : Vec n) : Prop :=
  ∀ v, B v = false → mv (lapM W) h v = 0

/-- Net flux at `v` is zero exactly when `h v` is the conductance-weighted mean. -/
theorem balance_iff_mean (W : Mat n n) (h : Vec n) (v : Fin n) :
    mv (lapM W) h v = 0 ↔ deg W v * h v = fsum (fun u => W v u * h u) := by
  have e : mv (lapM W) h v = deg W v * h v - fsum (fun u => W v u * h u) := by
    have h1 : fsum (fun u => W v u * (h v - h u)) = fsum (fun u => h v * W v u - W v u * h u) :=
      fsum_congr (fun u => by grind)
    rw [lap_apply, h1, fsum_sub, fsum_mul_left]
    unfold deg; grind
  rw [e]; constructor <;> intro <;> grind

/-- Mean-value form with an explicit quotient, at a vertex of nonzero degree. -/
theorem balance_iff_average (W : Mat n n) (h : Vec n) (v : Fin n) (hd : deg W v ≠ 0) :
    mv (lapM W) h v = 0 ↔ h v = fsum (fun u => W v u * h u) / deg W v := by
  rw [balance_iff_mean]
  have hc := Rat.div_mul_cancel (a := fsum (fun u => W v u * h u)) hd
  constructor
  · intro e; exact mul_cancel hd (by grind)
  · intro e; rw [e]; grind

theorem energy_add {W : Mat n n} (hs : Symm W) (f g : Vec n) :
    energy W (f + g) = energy W f + 2 * ip g (mv (lapM W) f) + energy W g := by
  have := bf_comm (symm_lapM hs) f g
  simp only [energy, mv_add, ip_add_left, ip_add_right, this]; grind

theorem ip_boundary_zero {W : Mat n n} {B : Fin n → Bool} {h g : Vec n}
    (he : Equilibrium W B h) (hg : ∀ v, B v = true → g v = 0) : ip g (mv (lapM W) h) = 0 := by
  unfold ip; rw [fsum_congr (g := fun _ => 0), fsum_zero]
  intro v
  cases hb : B v
  · rw [he v hb]; grind
  · rw [hg v hb]; grind

/-- Energy splits as equilibrium energy plus energy of the deviation. -/
theorem energy_split {W : Mat n n} (hs : Symm W) {B : Fin n → Bool} {h f : Vec n}
    (he : Equilibrium W B h) (ha : Agree B f h) :
    energy W f = energy W h + energy W (f - h) := by
  have hz : ip (f - h) (mv (lapM W) h) = 0 :=
    ip_boundary_zero he (fun v hv => by rw [vsub_apply, ha v hv]; grind)
  have e : f = h + (f - h) := by funext v; simp only [vadd_apply, vsub_apply]; grind
  have := energy_add hs h (f - h)
  rw [← e, hz] at this
  rw [this]; grind

/-- Dirichlet principle: balance outside `B` is equivalent to minimal energy among
all potentials with the same boundary values. -/
theorem dirichlet_principle {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v)
    (B : Fin n → Bool) (h : Vec n) :
    Equilibrium W B h ↔ ∀ f, Agree B f h → energy W h ≤ energy W f := by
  constructor
  · intro he f ha
    have h1 := energy_split hs he ha
    have h2 := energy_nonneg hs hw (f - h)
    grind
  · intro hm v hv
    have hk := energy_nonneg hs hw (delta v)
    have hq := hm (h + (-(mv (lapM W) h v) / (energy W (delta v) + 1)) * delta v) (fun u hu => by
      have : v ≠ u := fun e => by rw [e, hu] at hv; cases hv
      simp only [vadd_apply, smul_apply, delta_ne this]; grind)
    rw [energy_add hs, ip_smul_left, ip_delta] at hq
    have hs2 : ∀ c, energy W (c * delta v) = c * c * energy W (delta v) := by
      intro c; simp only [energy, mv_smul, ip_smul_left, ip_smul_right]; grind
    rw [hs2] at hq
    generalize energy W (delta v) = k at *
    generalize mv (lapM W) h v = a at *
    have hd : -a / (k + 1) * (k + 1) = -a := Rat.div_mul_cancel (by grind)
    generalize -a / (k + 1) = t at *
    have ht : a = -(t * (k + 1)) := by grind
    subst ht
    by_cases e : t = 0
    · rw [e]; grind
    · exfalso
      have h1 := sq_pos e
      have h2 := Rat.mul_nonneg (sq_nonneg t) hk
      grind

/-- An equilibrium potential exists for every boundary condition. -/
theorem equilibrium_exists {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v)
    (B : Fin n → Bool) (g : Vec n) : ∃ h, Agree B h g ∧ Equilibrium W B h := by
  obtain ⟨c, hc⟩ := projection_exists (symm_lapM hs) (psd_lapM hs hw)
    (fun v : Fin n => if B v = true then 0 else delta v) g
  refine ⟨g - comb c (fun v => if B v = true then 0 else delta v), fun v hv => ?_, fun v hv => ?_⟩
  · have : comb c (fun v => if B v = true then 0 else delta v) v = 0 := by
      show fsum _ = 0
      rw [fsum_congr (g := fun _ => 0), fsum_zero]
      intro i
      by_cases hi : B i = true
      · simp only [hi, ite_true, vzero_apply]; grind
      · simp only [hi, Bool.false_eq_true, ite_false]
        rw [delta_ne (i := i) (j := v) (fun e => hi (by rw [e]; exact hv))]; grind
    rw [vsub_apply, this]; grind
  · have := hc v
    simp only [hv] at this
    exact (ip_delta v _).symm.trans this

/-- Connection by a chain of edges with nonzero conductance. -/
inductive Reach (W : Mat n n) (u : Fin n) : Fin n → Prop
  | refl : Reach W u u
  | step {v w : Fin n} : Reach W u v → W v w ≠ 0 → Reach W u w

/-- Every two vertices are joined by a chain of edges. -/
def Connected (W : Mat n n) : Prop := ∀ u v, Reach W u v

theorem const_on_reach {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v) {f : Vec n}
    (h : energy W f = 0) {u v : Fin n} (r : Reach W u v) : f v = f u := by
  induction r with
  | refl => rfl
  | @step v w _ hne ih =>
    have he := energy_eq hs f
    rw [h] at he
    have h1 := fsum_eq_zero (fun u => fsum_nonneg (fun v =>
      Rat.mul_nonneg (hw u v) (sq_nonneg (f u - f v)))) (by rw [← he]; grind) v
    have h2 := fsum_eq_zero (fun w =>
      Rat.mul_nonneg (hw v w) (sq_nonneg (f v - f w))) h1 w
    rcases Rat.mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hne
    · have := eq_zero_of_sq h3
      grind

/-- On a connected network the kernel of the Laplacian is the line of constants. -/
theorem lap_kernel {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v) (hc : Connected W)
    (f : Vec n) : mv (lapM W) f = 0 ↔ ∀ u v, f u = f v := by
  constructor
  · intro h u v
    exact const_on_reach hs hw (by unfold energy; rw [h, ip_zero_right]) (hc v u)
  · intro h; funext u
    rw [lap_apply, fsum_congr (g := fun _ => 0), fsum_zero]; · rfl
    intro v; rw [h u v]; grind

/-- Uniqueness of the equilibrium when every vertex is joined to the boundary. -/
theorem equilibrium_unique_of_reach {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v)
    {B : Fin n → Bool} (hB : ∀ v, ∃ b, B b = true ∧ Reach W b v) {h h' : Vec n}
    (he : Equilibrium W B h) (he' : Equilibrium W B h') (ha : Agree B h h') : h = h' := by
  have hz : energy W (h - h') = 0 := by
    have h1 := energy_split hs he' ha
    have h2 := energy_split hs he (fun v hv => (ha v hv).symm)
    have h3 := energy_nonneg hs hw (h - h')
    have h4 := energy_nonneg hs hw (h' - h)
    grind
  funext v
  obtain ⟨b, hb, hr⟩ := hB v
  have h1 := const_on_reach hs hw hz hr
  have h2 := ha b hb
  simp only [vsub_apply] at h1
  grind

/-- Uniqueness of the equilibrium on a connected network with a nonempty boundary. -/
theorem equilibrium_unique {W : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v)
    (hc : Connected W) {B : Fin n → Bool} {b : Fin n} (hb : B b = true) {h h' : Vec n}
    (he : Equilibrium W B h) (he' : Equilibrium W B h') (ha : Agree B h h') : h = h' :=
  equilibrium_unique_of_reach hs hw (fun v => ⟨b, hb, hc b v⟩) he he' ha

/-- With an empty boundary uniqueness fails: a constant can always be added. -/
theorem equilibrium_shift {W : Mat n n} {h : Vec n} (he : Equilibrium W (fun _ => false) h)
    (c : Rat) : Equilibrium W (fun _ => false) (h + c * one) := fun v hv => by
  rw [mv_add, lap_const, vadd_apply, he v hv, vzero_apply]; grind

theorem energy_mono_weight {W W' : Mat n n} (hs : Symm W) (hs' : Symm W')
    (hle : ∀ u v, W u v ≤ W' u v) (f : Vec n) : energy W f ≤ energy W' f := by
  have h1 := energy_eq hs f
  have h2 := energy_eq hs' f
  have h3 : fsum (fun u => fsum (fun v => W u v * ((f u - f v) * (f u - f v))))
      ≤ fsum (fun u => fsum (fun v => W' u v * ((f u - f v) * (f u - f v)))) :=
    fsum_le (fun u => fsum_le (fun v => by
      have := mul_le_left (sq_nonneg (f u - f v)) (hle u v); grind))
  grind

/-- Rayleigh monotonicity: raising conductances cannot lower the equilibrium energy. -/
theorem rayleigh_monotone {W W' : Mat n n} (hs : Symm W) (hw : ∀ u v, 0 ≤ W u v)
    (hs' : Symm W') (hle : ∀ u v, W u v ≤ W' u v) {B : Fin n → Bool} {h h' : Vec n}
    (he : Equilibrium W B h) (ha : Agree B h' h) : energy W h ≤ energy W' h' := by
  have h1 := (dirichlet_principle hs hw B h).mp he h' ha
  have h2 := energy_mono_weight hs hs' hle h'
  grind

/-- Power balance: the equilibrium energy is the boundary value paired with the
boundary flux. -/
theorem power_balance {W : Mat n n} {B : Fin n → Bool} {h : Vec n} (he : Equilibrium W B h) :
    energy W h = fsum (fun v => if B v = true then h v * mv (lapM W) h v else 0) := by
  refine fsum_congr (fun v => ?_)
  cases hb : B v
  · simp only [he v hb]; simp
  · simp

end DiscreteHodgeExpanders
