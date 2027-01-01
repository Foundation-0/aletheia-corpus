import Ising.Shared.Analyticity.Polymers.PolymerDobrushin

/-!
# The analytic logarithm of a polymer partition function

Under Dobrushin's condition `ottPolymer_crit G w Λ α`, adding one site to a region multiplies the
partition function by a number of the disc `‖ζ - 1‖ ≤ 1 - e^{-α}`, on which the principal
logarithm is holomorphic and bounded by `α`. Telescoping along an enumeration of `Λ` gives
`ottPolymer_logXi G w Λ` with

* `exp (ottPolymer_logXi G w Λ) = Ξ(Λ)` (`ottPolymer_exp_logXi`),
* `‖ottPolymer_logXi G w Λ‖ ≤ α |Λ|` (`ottPolymer_norm_logXi_le`),
* holomorphy in a parameter (`ottPolymer_differentiableOn_logXi`),
* for real activities, `ottPolymer_logXi G w Λ` is real and equals `Real.log Ξ(Λ)`
  (`ottPolymer_logXi_im`, `ottPolymer_logXi_re`).

`ottPolymer_exists_log` packages these statements.
-/

namespace Ising3D

variable {V : Type*}

/-- `‖Log (1 + u)‖ ≤ -log (1 - ‖u‖)` for `‖u‖ < 1`. -/
theorem ottPolymer_norm_log_one_add_le {u : ℂ} (hu : ‖u‖ < 1) :
    ‖Complex.log (1 + u)‖ ≤ -Real.log (1 - ‖u‖) := by
  have h1 := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_log hu)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖u‖) (by rwa [abs_norm])
  have h0 : Complex.log (1 + u) - ∑ i ∈ Finset.range 1, (-1) ^ (i + 1) * u ^ i / (i : ℂ) =
      Complex.log (1 + u) := by simp
  rw [h0] at h1
  refine h1.norm_le_of_bounded h2 fun n ↦ le_of_eq ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, Nat.cast_succ]

/-- On the closed disc `‖ζ - 1‖ ≤ 1 - e^{-α}` the principal logarithm is bounded by `α`. -/
theorem ottPolymer_norm_log_le {α : ℝ} {ζ : ℂ} (h : ‖ζ - 1‖ ≤ 1 - Real.exp (-α)) :
    ‖Complex.log ζ‖ ≤ α := by
  have hpos := Real.exp_pos (-α)
  have h1 := ottPolymer_norm_log_one_add_le (u := ζ - 1) (by linarith)
  rw [add_sub_cancel] at h1
  have h2 : Real.log (Real.exp (-α)) ≤ Real.log (1 - ‖ζ - 1‖) :=
    Real.log_le_log hpos (by linarith)
  rw [Real.log_exp] at h2
  linarith

/-- The closed disc `‖ζ - 1‖ ≤ 1 - e^{-α}` lies in the slit plane. -/
theorem ottPolymer_mem_slitPlane {α : ℝ} {ζ : ℂ} (h : ‖ζ - 1‖ ≤ 1 - Real.exp (-α)) :
    ζ ∈ Complex.slitPlane := by
  have h1 := Complex.mem_slitPlane_of_norm_lt_one (z := ζ - 1) (by linarith [Real.exp_pos (-α)])
  rwa [add_sub_cancel] at h1

/-- The principal logarithm of a real point of the disc `‖ζ - 1‖ ≤ 1 - e^{-α}` is real. -/
theorem ottPolymer_log_im_eq_zero {α : ℝ} {ζ : ℂ} (h : ‖ζ - 1‖ ≤ 1 - Real.exp (-α))
    (him : ζ.im = 0) : (Complex.log ζ).im = 0 := by
  have hre := (abs_le.1 ((Complex.abs_re_le_norm (ζ - 1)).trans h)).1
  rw [Complex.sub_re, Complex.one_re] at hre
  rw [Complex.log_im, Complex.arg_eq_zero_iff]
  exact ⟨by linarith [Real.exp_pos (-α)], him⟩

/-- Real activities give a real partition function. -/
theorem ottPolymer_Xi_im_eq_zero (G : SimpleGraph V) {w : Finset V → ℂ} {R : Finset V}
    (hw : ∀ γ ⊆ R, (w γ).im = 0) : (ottPolymer_Xi G w R).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ottPolymer_Xi, map_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun γ hγ ↦
    Complex.conj_eq_iff_im.2 (hw γ ((ottPolymer_mem_fam.1 hF).1 γ hγ).1)

/-- The partition function is holomorphic in a parameter on which the activities depend
holomorphically. -/
theorem ottPolymer_differentiableOn_Xi (G : SimpleGraph V) {w : ℂ → Finset V → ℂ} {U : Set ℂ}
    {R : Finset V} (hw : ∀ γ ⊆ R, DifferentiableOn ℂ (fun z ↦ w z γ) U) :
    DifferentiableOn ℂ (fun z ↦ ottPolymer_Xi G (w z) R) U := by
  unfold ottPolymer_Xi
  exact DifferentiableOn.fun_sum fun F hF ↦ DifferentiableOn.fun_finsetProd fun γ hγ ↦
    hw γ ((ottPolymer_mem_fam.1 hF).1 γ hγ).1

/-- The telescoped logarithm of the partition function along a list of sites:
`Σ_i Log (Ξ({x_i, …, x_n}) / Ξ({x_{i+1}, …, x_n}))` for the list `[x_1, …, x_n]`. -/
noncomputable def ottPolymer_logChain [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ) :
    List V → ℂ
  | [] => 0
  | x :: l =>
    Complex.log (ottPolymer_Xi G w (insert x l.toFinset) / ottPolymer_Xi G w l.toFinset) +
      ottPolymer_logChain G w l

/-- The canonical logarithm of the partition function `Ξ(Λ)`: the telescoped sum of principal
logarithms of the ratios `Ξ(R_i) / Ξ(R_{i-1})` along a chain `∅ = R_0 ⊂ … ⊂ R_n = Λ`. -/
noncomputable def ottPolymer_logXi [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    (Λ : Finset V) : ℂ :=
  ottPolymer_logChain G w Λ.toList

/-- Bookkeeping for the induction along a duplicate-free list of sites of `Λ`. -/
theorem ottPolymer_chain_step [DecidableEq V] {Λ : Finset V} {x : V} {l : List V}
    (hnd : (x :: l).Nodup) (hl : ∀ y ∈ x :: l, y ∈ Λ) :
    x ∉ l.toFinset ∧ insert x l.toFinset ⊆ Λ ∧ l.Nodup ∧ ∀ y ∈ l, y ∈ Λ := by
  obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
  refine ⟨fun h ↦ hx (List.mem_toFinset.1 h), fun y hy ↦ ?_, hnd',
    fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)⟩
  rcases Finset.mem_insert.1 hy with h | hy
  · exact hl y (h ▸ List.mem_cons_self)
  · exact hl y (List.mem_cons_of_mem _ (List.mem_toFinset.1 hy))

/-- The telescoped logarithm is a logarithm of the partition function. -/
theorem ottPolymer_exp_logChain [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α) (l : List V)
    (hnd : l.Nodup) (hl : ∀ y ∈ l, y ∈ Λ) :
    Complex.exp (ottPolymer_logChain G w l) = ottPolymer_Xi G w l.toFinset := by
  induction l with
  | nil => simp [ottPolymer_logChain, ottPolymer_Xi_empty]
  | cons x l ih =>
    obtain ⟨-, hins, hnd', hl'⟩ := ottPolymer_chain_step hnd hl
    have hnum := ottPolymer_Xi_ne_zero G w hα hcrit hins
    have hden := ottPolymer_Xi_ne_zero G w hα hcrit ((Finset.subset_insert x _).trans hins)
    rw [ottPolymer_logChain, Complex.exp_add, Complex.exp_log (div_ne_zero hnum hden),
      ih hnd' hl', div_mul_cancel₀ _ hden, List.toFinset_cons]

/-- The telescoped logarithm is bounded by `α` times the number of sites. -/
theorem ottPolymer_norm_logChain_le [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α) (l : List V)
    (hnd : l.Nodup) (hl : ∀ y ∈ l, y ∈ Λ) :
    ‖ottPolymer_logChain G w l‖ ≤ α * l.length := by
  induction l with
  | nil => simp [ottPolymer_logChain]
  | cons x l ih =>
    obtain ⟨hx, hins, hnd', hl'⟩ := ottPolymer_chain_step hnd hl
    have h1 := ottPolymer_norm_log_le
      (ottPolymer_norm_ratio_insert_sub_one_le G w hα hcrit hx hins)
    calc ‖ottPolymer_logChain G w (x :: l)‖
        ≤ ‖Complex.log (ottPolymer_Xi G w (insert x l.toFinset) /
            ottPolymer_Xi G w l.toFinset)‖ + ‖ottPolymer_logChain G w l‖ := norm_add_le _ _
      _ ≤ α + α * l.length := add_le_add h1 (ih hnd' hl')
      _ = α * (x :: l).length := by
        rw [List.length_cons, Nat.cast_succ]
        ring

/-- For real activities the telescoped logarithm is real. -/
theorem ottPolymer_logChain_im [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α)
    (hw : ∀ γ ⊆ Λ, (w γ).im = 0) (l : List V) (hnd : l.Nodup) (hl : ∀ y ∈ l, y ∈ Λ) :
    (ottPolymer_logChain G w l).im = 0 := by
  induction l with
  | nil => simp [ottPolymer_logChain]
  | cons x l ih =>
    obtain ⟨hx, hins, hnd', hl'⟩ := ottPolymer_chain_step hnd hl
    have hsub : l.toFinset ⊆ Λ := (Finset.subset_insert x _).trans hins
    have hreal : (ottPolymer_Xi G w (insert x l.toFinset) / ottPolymer_Xi G w l.toFinset).im =
        0 := by
      rw [← Complex.conj_eq_iff_im, map_div₀,
        Complex.conj_eq_iff_im.2 (ottPolymer_Xi_im_eq_zero G fun γ hγ ↦ hw γ (hγ.trans hins)),
        Complex.conj_eq_iff_im.2 (ottPolymer_Xi_im_eq_zero G fun γ hγ ↦ hw γ (hγ.trans hsub))]
    rw [ottPolymer_logChain, Complex.add_im, ih hnd' hl', add_zero]
    exact ottPolymer_log_im_eq_zero
      (ottPolymer_norm_ratio_insert_sub_one_le G w hα hcrit hx hins) hreal

/-- The telescoped logarithm is holomorphic in a parameter on which the activities depend
holomorphically, as long as Dobrushin's condition holds. -/
theorem ottPolymer_differentiableOn_logChain [DecidableEq V] (G : SimpleGraph V)
    {w : ℂ → Finset V → ℂ} {U : Set ℂ} {Λ : Finset V} {α : ℝ} (hα : 0 < α)
    (hw : ∀ γ ⊆ Λ, DifferentiableOn ℂ (fun z ↦ w z γ) U)
    (hcrit : ∀ z ∈ U, ottPolymer_crit G (w z) Λ α) (l : List V) (hnd : l.Nodup)
    (hl : ∀ y ∈ l, y ∈ Λ) : DifferentiableOn ℂ (fun z ↦ ottPolymer_logChain G (w z) l) U := by
  induction l with
  | nil => simp [ottPolymer_logChain]
  | cons x l ih =>
    obtain ⟨hx, hins, hnd', hl'⟩ := ottPolymer_chain_step hnd hl
    have hsub : l.toFinset ⊆ Λ := (Finset.subset_insert x _).trans hins
    simp only [ottPolymer_logChain]
    refine DifferentiableOn.fun_add (DifferentiableOn.clog (DifferentiableOn.fun_div
      (ottPolymer_differentiableOn_Xi G fun γ hγ ↦ hw γ (hγ.trans hins))
      (ottPolymer_differentiableOn_Xi G fun γ hγ ↦ hw γ (hγ.trans hsub))
      fun z hz ↦ ottPolymer_Xi_ne_zero G (w z) hα (hcrit z hz) hsub) fun z hz ↦ ?_) (ih hnd' hl')
    exact ottPolymer_mem_slitPlane
      (ottPolymer_norm_ratio_insert_sub_one_le G (w z) hα (hcrit z hz) hx hins)

/-- **Logarithm of the partition function**: `exp (ottPolymer_logXi G w Λ) = Ξ(Λ)` under
Dobrushin's condition. -/
theorem ottPolymer_exp_logXi [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α) :
    Complex.exp (ottPolymer_logXi G w Λ) = ottPolymer_Xi G w Λ := by
  have h := ottPolymer_exp_logChain G w hα hcrit Λ.toList Λ.nodup_toList
    fun _ hy ↦ Finset.mem_toList.1 hy
  rwa [Finset.toList_toFinset] at h

/-- **Volume bound**: `‖ottPolymer_logXi G w Λ‖ ≤ α |Λ|` under Dobrushin's condition. -/
theorem ottPolymer_norm_logXi_le [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α) :
    ‖ottPolymer_logXi G w Λ‖ ≤ α * Λ.card := by
  have h := ottPolymer_norm_logChain_le G w hα hcrit Λ.toList Λ.nodup_toList
    fun _ hy ↦ Finset.mem_toList.1 hy
  rwa [Finset.length_toList] at h

/-- For real activities `ottPolymer_logXi G w Λ` is real. -/
theorem ottPolymer_logXi_im [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α)
    (hw : ∀ γ ⊆ Λ, (w γ).im = 0) : (ottPolymer_logXi G w Λ).im = 0 :=
  ottPolymer_logChain_im G w hα hcrit hw Λ.toList Λ.nodup_toList fun _ hy ↦ Finset.mem_toList.1 hy

/-- For real activities `ottPolymer_logXi G w Λ` is the real logarithm of the (real, positive)
partition function. -/
theorem ottPolymer_logXi_re [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α)
    (hw : ∀ γ ⊆ Λ, (w γ).im = 0) :
    (ottPolymer_logXi G w Λ).re = Real.log (ottPolymer_Xi G w Λ).re := by
  have him := ottPolymer_logXi_im G w hα hcrit hw
  have hexp := ottPolymer_exp_logXi G w hα hcrit
  have hg : ottPolymer_logXi G w Λ = ((ottPolymer_logXi G w Λ).re : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  rw [hg, ← Complex.ofReal_exp] at hexp
  rw [← hexp, Complex.ofReal_re, Real.log_exp]

/-- **Holomorphy**: if the activities depend holomorphically on `z ∈ U` and satisfy Dobrushin's
condition for every `z ∈ U`, then `z ↦ ottPolymer_logXi G (w z) Λ` is holomorphic on `U`. -/
theorem ottPolymer_differentiableOn_logXi [DecidableEq V] (G : SimpleGraph V)
    {w : ℂ → Finset V → ℂ} {U : Set ℂ} {Λ : Finset V} {α : ℝ} (hα : 0 < α)
    (hw : ∀ γ ⊆ Λ, DifferentiableOn ℂ (fun z ↦ w z γ) U)
    (hcrit : ∀ z ∈ U, ottPolymer_crit G (w z) Λ α) :
    DifferentiableOn ℂ (fun z ↦ ottPolymer_logXi G (w z) Λ) U :=
  ottPolymer_differentiableOn_logChain G hα hw hcrit Λ.toList Λ.nodup_toList
    fun _ hy ↦ Finset.mem_toList.1 hy

/-- If the activity vanishes on the subsets of `Λ`, then `ottPolymer_logXi G w Λ = 0`. -/
theorem ottPolymer_logXi_eq_zero_of_zero [DecidableEq V] (G : SimpleGraph V) {w : Finset V → ℂ}
    {Λ : Finset V} (hw : ∀ γ ⊆ Λ, w γ = 0) : ottPolymer_logXi G w Λ = 0 := by
  have key : ∀ l : List V, (∀ y ∈ l, y ∈ Λ) → ottPolymer_logChain G w l = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro hl
      have hsub : insert x l.toFinset ⊆ Λ := fun y hy ↦ hl y (by simpa using hy)
      rw [ottPolymer_logChain, ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy),
        ottPolymer_Xi_eq_one_of_zero G fun γ hγ ↦ hw γ (hγ.trans hsub),
        ottPolymer_Xi_eq_one_of_zero G fun γ hγ ↦
          hw γ ((hγ.trans (Finset.subset_insert x _)).trans hsub)]
      simp
  exact key _ fun _ hy ↦ Finset.mem_toList.1 hy

/-- **Analytic logarithm of a polymer partition function** (packaged form). If the activities
`w z γ` are holomorphic in `z ∈ U` and satisfy Dobrushin's condition with parameter `α > 0` for
every `z ∈ U`, then there is a holomorphic `g` on `U` with `exp (g z) = Ξ_z(Λ)` and
`‖g z‖ ≤ α |Λ|`; at every `z ∈ U` where the activities are real, `g z` is real and equals
`Real.log Ξ_z(Λ)`. One may take `g z = ottPolymer_logXi G (w z) Λ`. -/
theorem ottPolymer_exists_log [DecidableEq V] (G : SimpleGraph V) (w : ℂ → Finset V → ℂ)
    {U : Set ℂ} {Λ : Finset V} {α : ℝ} (hα : 0 < α)
    (hw : ∀ γ ⊆ Λ, DifferentiableOn ℂ (fun z ↦ w z γ) U)
    (hcrit : ∀ z ∈ U, ottPolymer_crit G (w z) Λ α) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U,
      Complex.exp (g z) = ottPolymer_Xi G (w z) Λ ∧ ‖g z‖ ≤ α * Λ.card ∧
      ((∀ γ ⊆ Λ, (w z γ).im = 0) →
        (g z).im = 0 ∧ (g z).re = Real.log (ottPolymer_Xi G (w z) Λ).re) :=
  ⟨fun z ↦ ottPolymer_logXi G (w z) Λ, ottPolymer_differentiableOn_logXi G hα hw hcrit,
    fun z hz ↦ ⟨ottPolymer_exp_logXi G (w z) hα (hcrit z hz),
      ottPolymer_norm_logXi_le G (w z) hα (hcrit z hz), fun hreal ↦
      ⟨ottPolymer_logXi_im G (w z) hα (hcrit z hz) hreal,
        ottPolymer_logXi_re G (w z) hα (hcrit z hz) hreal⟩⟩⟩

end Ising3D
