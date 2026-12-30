import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic
import AbcConjecture.NumberFields.LiouvilleRule.FrameBasic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hatAt_fr (hH : HatHom) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : BlockVariableName dep → IVar)
    (E : BlockVariableName dep → NameSampleSpace → ZMod N) (p : ℝ) (hE : HatAt N F E p) :
    HatAt N (G.fr dep z F) (fun α ω => G.frameHom (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.fr dep z F) (G.frameHom fun l => (z l : ZMod N)) hE (G.frHom_surjective _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.frameHom, G.fr]

theorem eq_units_mul {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (Mx : ι → ℕ) (z : ι → ℤ)
    (E : BlockVariableName dep → NameSampleSpace → ZMod N) :
    auxiliaryPrimeFrame q Mx z E = fun α ω => ((if α.2 then hq.unit ^ Mx (G.Blk.l α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.frameHom (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [auxiliaryPrimeFrame, G.frameHom, G.fr]

theorem quarter_le_gram_wt {n : ℕ} {dep : ι → ℕ} (hdep : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : Blk dep → ℝ≥0) (β : Blk dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ gram (BlockVariableName dep) n κ x y := by
      unfold gram
      split_ifs <;> positivity
    positivity
  have hj : G.Blk.j β < n := G.j_lt hdep β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n κ x y * G.wt dep s t y := by
    intro b u hu hub
    set x₀ : BlockVariableName dep × Fin n := ((β, b), ⟨G.Blk.j β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hub]
    have hg : gram (BlockVariableName dep) n κ x₀ x₀ = ((G.Blk.j β : ℕ) + 1) * κ := by
      simp [gram, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    calc κ / 4 ≤ (u : ℝ) * (((G.Blk.j β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.Blk.j β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.Blk.j β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * gram (BlockVariableName dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * gram (BlockVariableName dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem d1_step_le_abs {L : Type*} [RkLat L] (w : Fil L) (x x' : ℝ) :
    ValLat.d1 (w.step x) (w.step x') ≤ |ValLat.val (w.step x) - ValLat.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ValLat.d1_comm, ValLat.d1_of_le (w.anti h)]
    exact le_abs_self _
  · rw [ValLat.d1_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem trackStepOf : TrackStepOf := by
  intro kits gramF mildK frameF A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := kits.var
  obtain ⟨-, -, -, -, -, -, -, -, -, hNT, hNV, -, hNR⟩ := kits.steps
  have hM := mildK K hK
  have hG := gramF K dep τ hK hS
  obtain ⟨hMild, B, hB, hT⟩ := hy
  obtain ⟨hWd, hdeg⟩ := hM.step c y l hMild
  have hlam := hK.lam_pos
  have hQ := hK.Q_pos
  unfold Anchor.WordReducesWithinAuxPrime Lev.Most
  refine ⟨hWd, ?_, insert a.q B, ?_, fun P hP hPB => ?_⟩
  · have h100 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.mul_pow_le (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.J_ge.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.one_le_mu]
  rw [Finset.mem_insert, not_or] at hPB
  refine ⟨hPB.1, fun E hE => ?_⟩
  set E' : BlockVariableName dep → NameSampleSpace → ZMod ((P : ℕ) ^ n) := fun α ω => G.frameHom (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with hE'def
  have hE' : HatAt ((P : ℕ) ^ n) (G.fr dep z a.F) E' (90 * K.π) := hatAt_fr hH _ z a.F E _ hE
  have hdy : dist (A.reduceFiltration P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.er 52 :=
    hT P hP hPB.2 E' (by exact_mod_cast hE')
  have hne : (a.q : ℕ) ≠ (P : ℕ) := fun e => hPB.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 hne))
  have hUq : Unif fun ω α => auxiliaryPrimeFrame (a.q : ℕ) a.Mx z E α ω := (frameF _ _ a.Mx z E hq).1 hE.1
  have hunit : K.S.ζ P (auxiliaryPrimeFrame (a.q : ℕ) a.Mx z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [eq_units_mul hq]
    exact K.S.unit P hP E' _ _ hE'.1
  set w := K.S.ζ' P (auxiliaryPrimeFrame (a.q : ℕ) a.Mx z E) (G.wt dep s t) with hwdef
  have hnear : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.eX * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.near P hP _ _ hUq
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with hy'def
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.isZeta P hP).smul E' _ _ hE'.1, inv_smul_smul₀ hNpos.ne']
  have hd1 : dist (A.reduceFiltration P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.er 52 := by
    rw [hzs, hy'def, Arith.reduceFil_smul, HCone.dist_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.reduceFiltration P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.er 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.er 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.er 52 + K.S.eX * ∑ x, (G.wt (n := n) dep s t x : ℝ) with hedef
  have hd2 : dist (A.reduceFiltration P y') w ≤ e := by
    calc dist (A.reduceFiltration P y') w ≤ dist (A.reduceFiltration P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at hnear; linarith
  have hex := K.S.exact P hP
  have hnorm : w.law = ProbabilityTheory.gaussianReal 0 (nrm w ^ 2).toNNReal := hex.normal _ _ hUq
  set v : ℝ≥0 := (nrm w ^ 2).toNNReal with hvdef
  have hv : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have hgram : nrm w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← HCone.coneInner_self]
      exact hz.gram _ _ _ hUq
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := quarter_le_gram_wt (fun l => (hS.depth_pos_and_le l).2) K.S.κ' (K.S.κ_nonneg.trans hK.kap.2.1) s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), hgram]
    obtain ⟨k1, k2, -⟩ := hK.kap
    linarith
  have hv0 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hv
  have hvpos : 0 < v := by exact_mod_cast hv0
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hv0.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hsq' : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hv0.le]
    exact hsq
  have hstep : y'.step ((l : ℝ) / N) = y.step l := by
    rw [hy'def, Fil.smul_step (inv_ne_zero hNpos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.errorUnit_pos₂ 35
  have hR := hNR A P y' w v e (K.er 35) ((l : ℝ) / N) hvpos hr hnorm hd2
  rw [hstep] at hR
  have hshift : ValLat.d1 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (d1_step_le_abs w _ _).trans ?_
    rw [hNV _ w v hvpos hnorm, hNV _ w v hvpos hnorm]
    refine (hNT _ _ _ (Real.sqrt_pos.2 hv0)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have he : e ≤ 2 * K.er 52 := by
    have hs := (hG.wt_nrm 1 s t hw.1).2
    have h60 : 100 * K.er 60 ≤ K.er 52 := hK.hundred_mul_er_le_of_lt (by norm_num)
    have hQ1 := hK.one_le_Q
    have hX : K.S.eX * (K.Q : ℝ) ≤ K.er 60 := by
      refine le_trans ?_ hK.eX.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.eX.1
    have : K.S.eX * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.eX * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.eX.1
    rw [hedef]
    linarith [(hK.errorUnit_pos₂ 60).le]
  have hratio : e / K.er 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.pow_pos' 17)]
    have := hK.pow_mul_errorUnit (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.pow_pos' 17).le
    linarith
  have hsq2 : 2 * (e / K.er 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.er 35 := div_nonneg (le_trans dist_nonneg hd2) hr.le
    have h1 := pow_le_pow_left₀ he0 hratio 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have hrad : 2 * K.er 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq') (hK.pow_pos' 35)]
    have h1 := hK.pow_mul_errorUnit (a := 35) (i := 0) (j := 35) rfl
    rw [Ctx.Nums.errorUnit_zero] at h1
    linarith
  have hsmall : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.pow_pos' 32
    have e34 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have e35 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.Q_ge' hK.Q_ge' (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hQ3 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2 hK.Q_ge' (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [e34, e35, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ3
    linarith
  show ValLat.d1 (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc ValLat.d1 (A.red P (y.step l)) (w.step b)
      ≤ ValLat.d1 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + ValLat.d1 (w.step ((l : ℝ) / N)) (w.step b) :=
        ValLat.d1_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end AbcNumberFields.E.Scale
