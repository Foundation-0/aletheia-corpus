import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut AbcFoundations.JetTheory.Chain HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt)

namespace LiftMeet

theorem hat_red {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : NameSampleSpace → ZMod (p ^ n)}
    {V : NameSampleSpace → ℤ} (h : Hat s E V) :
    Unif (red p j ∘ E) ∧ pr (fun ω => (red p j ∘ E) ω ≠ rs (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (balanced_red hj), (Vars.prob_mono₄ fun ω hne heq => hne ?_).trans h.2⟩
  simp only [Function.comp_apply, red, rs] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end LiftMeet

theorem liftMeet_of (hPrimeNumbers : PrimeNumbers) (hScaleNumbers : ScaleNumbers)
    (hExistsFresh : ExistsFresh) (hMeetNear : MeetNear) : LiftMeet := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs hk1 _ hj hQ hv hR hB hsrc hY hper
  have ok := hs.ok
  have hL : AbcNumberFields.LiftsT.Large s := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.ev_large s ok
  obtain ⟨C₁, rfl, hbox⟩ := AbcNumberFields.LiftsT.eventually_exists_rat_approx_boxSum_smul_FZ_atScale (C₀ := 10) hA le_rfl 2 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨C₂, rfl, hproj⟩ := AbcNumberFields.LiftsT.op_proj (n := n) (C₀ := 10) hA le_rfl 3
    (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  have hcop := AbcNumberFields.LiftsT.eventually_adm.1
    (AbcNumberFields.LiftsT.cop (n := n) (C₀ := 10) hA le_rfl 3 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))) s ok
  rw [AbcNumberFields.LiftsT.eventually_adm] at hbox hproj
  have hEqv : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (balanced_red hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.one_le.trans hL.J) two_ne_zero
  have hlJ : s.lam ^ 138 ≤ s.J := (hL.pow_le (by have := K.beta_lower_bound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * tt s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.lam_t_sq, hL.pow_lt (show 2 < 3 by omega), hL.one_le_pow 2]
  have hti : s.ti 3 ≤ s.ti 1 := hL.ti_le_ti_of_le (by omega)
  have hti1 := hL.invPowT_le_one 3
  have key : ∀ V, Fit s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.sz n 10 k) →
      ∃ u, IsRat d u (R + s.lam * tt s ^ 2 + 2) (B + s.lam ^ 138) ∧
        AbcNumberFields.LiftsT.IsLift 𝒮 (ς + 2 * s.ti 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V hfit hV
    rcases isEmpty_or_nonempty (PrimeWindow₂ 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, hv.mono (by nlinarith [mul_nonneg hL.lam_pos.le (sq_nonneg (tt s))]) (by linarith [hL.one_le_pow 138]),
        Most.mono hper (by linarith [hL.invPowT_pos 1]) fun p => isEmptyElim p⟩
    have hZ := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := hExistsFresh (T := fun _ : NameSampleSpace => ()) (Vars.indep_const hZ).symm hfit.1
    set V' := variableMap₂ g V
    have hV'Z : Indep V' Z := Vars.indep_left hind fun _ _ e => congrArg Prod.fst e
    have hV'loc : Loc V' := hfit.1.variableMap₅ g
    have hW : Unif (sh (x ∘ Z) V') := unif_sh (hsrc p₀).unif (Vars.indep_left hV'Z.symm fun _ _ e => congrArg x e)
    have hsmall : AbcNumberFields.LiftsT.Small s Q := by
      have h400 := (hScaleNumbers hs).2.2.2.2.2.2.2
      have hQ0 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have hlog : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log hQ0 (by exact_mod_cast hQ)
      have hl0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold AbcNumberFields.LiftsT.Small
      nlinarith
    obtain ⟨v₁, hv₁, -, red₁⟩ := hbox s ok _ v R B hW hsmall hv (by linarith [hL.one_le_pow 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, red₂⟩ := hproj s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.lN • FZ (𝒮 p).W (sh (x ∘ Z) V')) hV'loc hv₁
      (by linarith) (by linarith [hL.pow_le (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : AbcNumberFields.LiftsT.IsLift 𝒮 (ς + 2 * s.ti 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine Most.mono ((hper.and red₁).and red₂) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨hEu, hEp⟩ := LiftMeet.hat_red hj hE
      have near := hMeetNear ((hPrimeNumbers hs) p).1 hj (hsrc p) (hY p) hpd V' hV'Z
        (fun ω => by have := hV (g.1.symm ω); simp only [V', variableMap₂, Function.comp_apply]; linarith) _ hEu hEp
      have hinc : (𝒮 p).inc (b p ⊞₂ s.lN • FZ (𝒮 p).W (sh (x ∘ Z) V')) =
          (𝒮 p).inc (b p) ⊞₂ s.lN • FZ (A.res p.1) (sh (x ∘ Z) V') := by
        rw [Site.inc_box, Site.inc_smul, Site.inclusion_varFiltration _ hW.1]
      rw [hinc] at hp₂
      have hb := dist_box (A.reduceFiltration p.1 v) (s.lN • FZ (A.res p.1) (sh (x ∘ Z) V')) ((𝒮 p).inc (b p))
        (s.lN • FZ (A.res p.1) (sh (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).inc_dist] at near
      have := dist_triangle (A.reduceFiltration p.1 w) ((𝒮 p).inc (meetAt Z x (b p) s.lN V')) ((𝒮 p).inc ((Y p).up n E))
      have := dist_triangle (A.reduceFiltration p.1 v₁) (A.reduceFiltration p.1 v ⊞₂ s.lN • FZ (A.res p.1) (sh (x ∘ Z) V'))
        ((𝒮 p).inc (b p) ⊞₂ s.lN • FZ (A.res p.1) (sh (x ∘ Z) V'))
      change dist _ ((𝒮 p).inc (meetAt Z x (b p) s.lN V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).inc ((Y p) (red p.1 j ∘ E))) ≤ _ at near
      change dist _ ((𝒮 p).inc ((Y p) (red p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.pow_add_le (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : variableMap₂ g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g hEqv hV'loc g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.sz n 10 k) := ⟨by have := s.two_le_sz n 10 k; omega⟩
  have hfit := (AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.eventually_fit_coord_atScale (C₀ := 10) n le_rfl)) s ok k 0 hk1
  obtain ⟨u, hu, lift⟩ := key _ hfit fun ω => by
    have := ZMod.val_lt (coord (s.sz n 10 k) 0 ω)
    rw [iv, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ hE₀ using AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.Fit_hat s ok hfit
  have cop := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.and cop).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨hEu, -⟩ := LiftMeet.hat_red hj (hE₀ p)
  obtain ⟨g, rfl⟩ := conj' hEu.1 hE.1 fun c => (hEu.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ hEu, (projInvariant_smul g _).1]
  have := hp.1 _ (hE₀ p)
  have := hp.2
  linarith

end AbcNumberFields.E.LiftsP
