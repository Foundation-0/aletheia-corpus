import Ising.Shared.Analyticity.BlockDynamics.DynKernel

/-!
# Stage C of the Ott route: coalescence of a block update

* Deterministic part: a sweep all of whose codes are `0` makes every site of its list plus
  (`ottDyn_mem_sweep_zero`), so two configurations that agree outside the list coincide after
  it (`ottDyn_sweep_zero_eq`) and after all the sweeps (`ottDyn_blockUpdate_eq_of_zero`).
* Probabilistic part: the sweeps read disjoint sets of codes, so the probability that no sweep
  `s < S` has all its codes on a set of `n` sites equal to `0` is `(1 - δ^n)^S`
  (`ottDyn_mean_prod_one_sub`), `δ = ottConst_delta β` being the weight of the code `0`.
* Exchange of the block law and the expectation (`ottDyn_law_mean`), and `E[F - G] = E F - E G`
  (`ottDyn_mean_sub`).
-/

namespace Ising3D

/-! ### Deterministic coalescence -/

/-- A single-site update with the code `0` makes the spin plus. -/
theorem ottDyn_update_zero (Λ σ : Finset Site) (x : Site) :
    ottDyn_update Λ 0 σ x = σ.erase x := by
  have h := (abs_le.1 (ottDyn_abs_nbrSum_le Λ σ x)).1
  have h' : ((0 : Fin 14).val : ℤ) ≤ ottDyn_nbrSum Λ σ x + 6 := by
    rw [Fin.val_zero, Nat.cast_zero]
    omega
  simp only [ottDyn_update, h', ↓reduceIte]

/-- A sweep all of whose codes are `0` makes every site of its list plus and leaves the other
spins unchanged. -/
theorem ottDyn_mem_sweep_zero (Λ : Finset Site) (sites : List Site) {c : Site → Fin 14}
    (hc : ∀ x ∈ sites, c x = 0) (σ : Finset Site) (y : Site) :
    y ∈ ottDyn_sweep Λ sites c σ ↔ y ∉ sites ∧ y ∈ σ := by
  unfold ottDyn_sweep
  induction sites generalizing σ with
  | nil => simp
  | cons x sites ih =>
    rw [List.foldl_cons, ih (fun z hz ↦ hc z (List.mem_cons_of_mem _ hz)),
      hc x List.mem_cons_self, ottDyn_update_zero, Finset.mem_erase, List.mem_cons]
    tauto

/-- Two configurations that agree outside the list of a sweep with all codes `0` coincide after
the sweep. -/
theorem ottDyn_sweep_zero_eq (Λ : Finset Site) (sites : List Site) {c : Site → Fin 14}
    (hc : ∀ x ∈ sites, c x = 0) {σ σ' : Finset Site}
    (h : ∀ y, y ∉ sites → (y ∈ σ ↔ y ∈ σ')) :
    ottDyn_sweep Λ sites c σ = ottDyn_sweep Λ sites c σ' := by
  ext y
  rw [ottDyn_mem_sweep_zero Λ sites hc, ottDyn_mem_sweep_zero Λ sites hc]
  exact and_congr_right fun hy ↦ h y hy

/-- Two configurations that agree outside the list of the sweeps coincide after `n` sweeps as
soon as one of the sweeps has all its codes equal to `0`. -/
theorem ottDyn_sweeps_eq_of_zero (Λ : Finset Site) (sites : List Site) (c : ℕ → Site → Fin 14)
    {n : ℕ} {σ σ' : Finset Site} (h : ∀ y, y ∉ sites → (y ∈ σ ↔ y ∈ σ'))
    (hz : ∃ s < n, ∀ x ∈ sites, c s x = 0) :
    ottDyn_sweeps Λ sites c n σ = ottDyn_sweeps Λ sites c n σ' := by
  induction n with
  | zero =>
    obtain ⟨s, hs, -⟩ := hz
    omega
  | succ n ih =>
    obtain ⟨s, hs, hc⟩ := hz
    change ottDyn_sweep Λ sites (c n) (ottDyn_sweeps Λ sites c n σ) =
      ottDyn_sweep Λ sites (c n) (ottDyn_sweeps Λ sites c n σ')
    by_cases hsn : s = n
    · subst hsn
      refine ottDyn_sweep_zero_eq Λ sites hc fun y hy ↦ ?_
      rw [ottDyn_mem_sweeps_of_notMem Λ sites c s σ hy,
        ottDyn_mem_sweeps_of_notMem Λ sites c s σ' hy]
      exact h y hy
    · rw [ih ⟨s, by omega, hc⟩]

/-- **Deterministic coalescence.** Two configurations that agree outside `R ∩ B_l(w)` have the
same block update as soon as one sweep has all its codes on `R ∩ B_l(w)` equal to `0`. -/
theorem ottDyn_blockUpdate_eq_of_zero (Λ R : Finset Site) (l S : ℕ) (c : ℕ → Site → Fin 14)
    (w : Site) {σ σ' : Finset Site}
    (hσ : ∀ x, x ∉ R ∩ ottBlock_ball w l → (x ∈ σ ↔ x ∈ σ'))
    (hz : ∃ s < S, ∀ x ∈ R ∩ ottBlock_ball w l, c s x = 0) :
    ottDyn_blockUpdate Λ R l S c w σ = ottDyn_blockUpdate Λ R l S c w σ' := by
  have hmem : ∀ x, x ∈ (ottDyn_blockList l w).filter (· ∈ R) ↔ x ∈ R ∩ ottBlock_ball w l :=
    fun x ↦ by
      rw [List.mem_filter, ottDyn_mem_blockList, Finset.mem_inter, decide_eq_true_eq, and_comm]
  obtain ⟨s, hs, hc⟩ := hz
  exact ottDyn_sweeps_eq_of_zero Λ _ c (fun y hy ↦ hσ y fun hy' ↦ hy ((hmem y).2 hy'))
    ⟨s, hs, fun x hx ↦ hc x ((hmem x).1 hx)⟩

/-! ### The probability that no sweep has all its codes equal to `0` -/

/-- `E[F - G] = E[F] - E[G]`. -/
theorem ottDyn_mean_sub (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    (F G : ottProb_space Λ l S T → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ F ω - G ω) =
      ottProb_mean β q Λ l S T F - ottProb_mean β q Λ l S T G := by
  unfold ottProb_mean
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- The code coordinate `c = (i, w, s, x)` of a sample, as an element of `Fin 14`. -/
def ottDyn_codeAt {Λ : Finset Site} {l S T : ℕ} (ω : ottProb_space Λ l S T)
    (c : Fin T × ↥(ottDyn_centres Λ l) × Fin S × ↥Λ) : Fin 14 :=
  ω (Sum.inr (Sum.inr c))

/-- The code `(t, w, s, x)` of a sample, for `1 ≤ t ≤ T`, `w` a centre, `s < S` and `x ∈ Λ`, is
the code coordinate `(t - 1, w, s, x)`. -/
theorem ottDyn_noise_code_eq_codeAt (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T)
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ T) {w : Site} (hw : w ∈ ottDyn_centres Λ l) (s : Fin S)
    {x : Site} (hx : x ∈ Λ) :
    (ottProb_noise Λ l S T ω).code t w s x =
      ottDyn_codeAt ω (⟨t - 1, by omega⟩, ⟨w, hw⟩, s, ⟨x, hx⟩) :=
  ottProb_noise_code Λ l S T ω ⟨⟨ht, hw⟩, s.isLt, hx⟩

/-- The codes `(tt, ww, s, x)`, `x ∈ Qs`, of a sweep are all `0` with probability `δ^{|Qs|}`. -/
theorem ottDyn_mean_prod_zero (β q : ℝ) {Λ : Finset Site} {l S T : ℕ} (tt : Fin T)
    (ww : ↥(ottDyn_centres Λ l)) (s : Fin S) (Qs : Finset ↥Λ) :
    ottProb_mean β q Λ l S T (fun ω ↦ ∏ x ∈ Qs,
      if ottDyn_codeAt ω (tt, ww, s, x) = 0 then (1 : ℝ) else 0) =
        ottConst_delta β ^ Qs.card := by
  have hcoord : ∀ x : ↥Λ, ottProb_mean β q Λ l S T (fun ω ↦
      if ottDyn_codeAt ω (tt, ww, s, x) = 0 then (1 : ℝ) else 0) = ottConst_delta β := by
    intro x
    refine (ottDyn_mean_coord β q (Sum.inr (Sum.inr (tt, ww, s, x)) : ottProb_idx Λ l S T)
      fun a : Fin 14 ↦ if a = 0 then (1 : ℝ) else 0).trans ?_
    change ∑ a : Fin 14, ottConst_codeWeight β a * (if a = 0 then (1 : ℝ) else 0) = _
    simp [ottConst_codeWeight, ottConst_delta, ottConst_thr]
  have hprod := ottPolymer_expect_prod (ottProb_weight β q Λ l S T)
    (ottProb_sum_weight β q Λ l S T) Qs
    (fun x : ↥Λ ↦ ({Sum.inr (Sum.inr (tt, ww, s, x))} : Finset (ottProb_idx Λ l S T)))
    (fun x _ x' _ hxx' ↦ Finset.disjoint_singleton.2 fun e ↦ hxx' (by
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e
      exact e))
    (fun x ω ↦ if ottDyn_codeAt ω (tt, ww, s, x) = 0 then (1 : ℝ) else 0)
    (fun x _ ω ω' h ↦ by
      have e : ottDyn_codeAt ω (tt, ww, s, x) = ottDyn_codeAt ω' (tt, ww, s, x) :=
        h _ (Finset.mem_singleton_self _)
      rw [e])
  refine hprod.trans ((Finset.prod_congr rfl fun x _ ↦ hcoord x).trans ?_)
  rw [Finset.prod_const]

/-- **Independent sweeps.** The probability that no sweep `s < S` has all its codes
`(tt, ww, s, x)`, `x ∈ Qs`, equal to `0` is `(1 - δ^{|Qs|})^S`. -/
theorem ottDyn_mean_prod_one_sub (β q : ℝ) {Λ : Finset Site} {l S T : ℕ} (tt : Fin T)
    (ww : ↥(ottDyn_centres Λ l)) (Qs : Finset ↥Λ) :
    ottProb_mean β q Λ l S T (fun ω ↦ ∏ s : Fin S, (1 - ∏ x ∈ Qs,
      if ottDyn_codeAt ω (tt, ww, s, x) = 0 then (1 : ℝ) else 0)) =
        (1 - ottConst_delta β ^ Qs.card) ^ S := by
  have hprod := ottPolymer_expect_prod (ottProb_weight β q Λ l S T)
    (ottProb_sum_weight β q Λ l S T) (Finset.univ : Finset (Fin S))
    (fun s ↦ Qs.image fun x ↦ (Sum.inr (Sum.inr (tt, ww, s, x)) : ottProb_idx Λ l S T))
    (fun s _ s' _ hss' ↦ Finset.disjoint_left.2 fun i hi hi' ↦ hss' (by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨x', -, e⟩ := Finset.mem_image.1 hi'
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e
      exact e.1.symm))
    (fun s ω ↦ 1 - ∏ x ∈ Qs, if ottDyn_codeAt ω (tt, ww, s, x) = 0 then (1 : ℝ) else 0)
    (fun s _ ω ω' h ↦ by
      have e : ∀ x ∈ Qs, ottDyn_codeAt ω (tt, ww, s, x) = ottDyn_codeAt ω' (tt, ww, s, x) :=
        fun x hx ↦ h _ (Finset.mem_image_of_mem _ hx)
      rw [Finset.prod_congr rfl fun x hx ↦ by rw [e x hx]])
  refine hprod.trans ?_
  have hfac : ∀ s : Fin S, ∑ ω : ottProb_space Λ l S T,
      (∏ i, ottProb_weight β q Λ l S T i (ω i)) * (1 - ∏ x ∈ Qs,
        if ottDyn_codeAt ω (tt, ww, s, x) = 0 then (1 : ℝ) else 0) =
      1 - ottConst_delta β ^ Qs.card := by
    intro s
    have h := ottDyn_mean_sub β q Λ l S T (fun _ ↦ 1) fun ω ↦ ∏ x ∈ Qs,
      if ottDyn_codeAt ω (tt, ww, s, x) = 0 then (1 : ℝ) else 0
    rw [ottDyn_mean_const, ottDyn_mean_prod_zero] at h
    exact h
  rw [Finset.prod_congr rfl fun s _ ↦ hfac s, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ### The block law and the expectation -/

/-- The block law and the expectation over the sample commute. -/
theorem ottDyn_law_mean (β q : ℝ) (Λ Q σ : Finset Site) (l S T : ℕ)
    (F : ottProb_space Λ l S T → Finset Site → ℝ) :
    ottDyn_law β Λ Q σ (fun τ ↦ ottProb_mean β q Λ l S T fun ω ↦ F ω τ) =
      ottProb_mean β q Λ l S T fun ω ↦ ottDyn_law β Λ Q σ (F ω) := by
  unfold ottDyn_law ottBlock_gibbs siteField_gibbs siteField_sum ottProb_mean
  simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun S' _ ↦ by ring

end Ising3D
