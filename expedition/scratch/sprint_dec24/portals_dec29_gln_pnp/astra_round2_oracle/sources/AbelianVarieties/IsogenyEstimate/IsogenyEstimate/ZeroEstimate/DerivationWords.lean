import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Interpolation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : Lat l)

theorem dv_dv_comm (v w : Fin 4 → ℂ) (b : Pol) : Λ.dv v (Λ.dv w b) = Λ.dv w (Λ.dv v b) := by
  have h := congrArg (fun D : Derivation ℂ Pol Pol => D b) (AuxiliaryPolyPigeonhole.lie_dv_dv_eq_zero Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem directionalDerivation_sub (v w : Fin 4 → ℂ) : Λ.dv (v - w) = Λ.dv v - Λ.dv w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.directionalDerivation_add₃, Z.directionalDerivation_smul₂, neg_one_smul, sub_eq_add_neg]

theorem dI_xv_self_eq_two_mul_yv (i : Fin 4) : Λ.dI i (xv i) = 2 * yv i := by
  have h := AuxiliaryPolyPigeonhole.dI_X_eq_single_add_single Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (AuxiliaryPolyPigeonhole.castAdd_ne_natAdd' i i)] at h
  simpa [xv] using h

theorem dI_yv_self_eq_aeval_derivative (i : Fin 4) :
    Λ.dI i (yv i) = Polynomial.aeval (xv i) (Polynomial.derivative (Λ.fc i)) := by
  have h := AuxiliaryPolyPigeonhole.dI_X_eq_single_add_single Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => AuxiliaryPolyPigeonhole.castAdd_ne_natAdd' i i e.symm)] at h
  simpa [yv] using h

theorem dI_curve_equation_eq_zero (k i : Fin 4) :
    Λ.dI k (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [dI_xv_self_eq_two_mul_yv, dI_yv_self_eq_aeval_derivative]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [AuxiliaryPolyPigeonhole.dI_xv_eq_zero_of_ne Λ h, AuxiliaryPolyPigeonhole.dI_yv_eq_zero_of_ne Λ h]
    simp

theorem directionalDerivation_curve (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.dv v (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.dI k) (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, dI_curve_equation_eq_zero]
      simp
  exact key Finset.univ

theorem proj_spec {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ cS J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (cS J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem psi_add_lam (x la : Fin 4 → ℂ) (hla : la ∈ Λ.Lam) : Λ.psi (x + la) = Λ.psi x := by
  have hl : ∀ i, la i ∈ (Λ.blk i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold Lat.psi
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, Lat.xz, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.blk i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, Lat.yz, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.blk i) (x i) ⟨la i, hl i⟩]

theorem zero_at_shift (hZ1t : Z1t) (p : Ideal Pol) {J : Finset (Fin 4)}
    (h : IsCompl (cS J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.Lam) (hz : z ∈ FiniteZeroSet Λ p)
    (hf : IsOffLattices Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.psi (z + proj h la)) b = 0 := by
  obtain ⟨_, hv⟩ := proj_spec h la
  set v := la - proj h la with hvdef
  have hl : ∀ i, la i ∈ (Λ.blk i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [hvdef]
    abel
  have hfin : IsOffLattices Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.blk i).lattice.add_mem hi (hl i)
  have hmem := hZ1t l Λ p z (-v) hz (Submodule.neg_mem _ hv) hfin
  intro b hb
  rw [e, psi_add_lam Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section Words

variable {l : ℂ} (Λ : Lat l)

def app (ws : List (Bool × (Fin 4 → ℂ))) (b : Pol) : Pol :=
  ws.foldl (fun acc x => Λ.dv x.2 acc) b

def cnt (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def Valid (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem app_cons (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : Pol) :
    app Λ (x :: ws) b = app Λ ws (Λ.dv x.2 b) := rfl

theorem app_nil (b : Pol) : app Λ [] b = b := rfl

theorem cnt_cons (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    cnt (x :: ws) = cnt ws + if x.1 then 1 else 0 := by
  unfold cnt
  rw [List.countP_cons]

theorem app_add (ws : List (Bool × (Fin 4 → ℂ))) (a b : Pol) :
    app Λ ws (a + b) = app Λ ws a + app Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [app_cons, app_cons, app_cons, map_add, ih]

theorem app_smul (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : Pol) :
    app Λ ws (c • b) = c • app Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [app_cons, app_cons, Derivation.map_smul, ih]

theorem app_zero (ws : List (Bool × (Fin 4 → ℂ))) : app Λ ws 0 = 0 := by
  simpa using app_smul Λ ws 0 0

theorem word_apply_directionalDerivation_comm (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : Pol) :
    app Λ ws (Λ.dv v b) = Λ.dv v (app Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [app_cons, app_cons, dv_dv_comm, ih]

variable (p : Ideal Pol) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem app_mul (ws : List (Bool × (Fin 4 → ℂ))) (hws : Valid V W ws) :
    ∀ (t : ℕ) (c b : Pol), (∀ ws', Valid V W ws' → cnt ws' ≤ t → app Λ ws' b ∈ p) →
      cnt ws ≤ t → app Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have hws' : Valid V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [cnt_cons] at hc
    rw [app_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, app_add]
    refine p.add_mem ?_ ?_
    · refine ih hws' (t - if x.1 then 1 else 0) c (Λ.dv x.2 b) (fun ws' hv hcn => ?_) (by omega)
      rw [← app_cons]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hv y hy
      · rw [cnt_cons]
        omega
    · rw [mul_comm]
      exact ih hws' t (Λ.dv x.2 c) b hb (by omega)

def DerivationWordIdeal (t : ℕ) : Ideal Pol where
  carrier := {b | ∀ ws, Valid V W ws → cnt ws ≤ t → app Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws hv hc
    rw [app_add]
    exact p.add_mem (ha ws hv hc) (hb ws hv hc)
  zero_mem' := by
    intro ws _ _
    rw [app_zero]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws hv hc
    exact app_mul Λ p V W ws hv _ c b hb hc

theorem mem_derivationWordIdeal_iff {t : ℕ} {b : Pol} :
    b ∈ DerivationWordIdeal Λ p V W t ↔ ∀ ws, Valid V W ws → cnt ws ≤ t → app Λ ws b ∈ p := Iff.rfl

theorem mem_of_mem_Qi {t : ℕ} {b : Pol} (hb : b ∈ DerivationWordIdeal Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem mem_Qi_of_le {t t' : ℕ} (htt : t' ≤ t) {b : Pol} (hb : b ∈ DerivationWordIdeal Λ p V W t) :
    b ∈ DerivationWordIdeal Λ p V W t' :=
  fun ws hv hc => hb ws hv (hc.trans htt)

theorem dv_mem_Qi_of_mem_V {t : ℕ} {v : Fin 4 → ℂ} (hv : v ∈ V) {b : Pol} (hb : b ∈ DerivationWordIdeal Λ p V W t) :
    Λ.dv v b ∈ DerivationWordIdeal Λ p V W t := by
  intro ws hws hc
  rw [← app_cons Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [cnt_cons]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => hv⟩
  · exact hws y hy

theorem dv_mem_Qi_of_mem_W {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : Pol} (hb : b ∈ DerivationWordIdeal Λ p V W (t + 1)) :
    Λ.dv w b ∈ DerivationWordIdeal Λ p V W t := by
  intro ws hws hc
  rw [← app_cons Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [cnt_cons]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end Words

section DerivationWordIdeals

variable {l : ℂ} (Λ : Lat l)

theorem dv_mem_Qi_of_mem_map_proj (p : Ideal Pol) {J : Finset (Fin 4)} (h : IsCompl (cS J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.GraphSubspace.map (proj h)) {b : Pol}
    (hb : b ∈ DerivationWordIdeal Λ p (Stab Λ p) Λ.GraphSubspace (t + 1)) : Λ.dv x b ∈ DerivationWordIdeal Λ p (Stab Λ p) Λ.GraphSubspace t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, directionalDerivation_sub, Derivation.sub_apply]
  exact Submodule.sub_mem _ (dv_mem_Qi_of_mem_W Λ p _ _ hw hb)
    (mem_Qi_of_le Λ p _ _ (Nat.le_succ t) (dv_mem_Qi_of_mem_V Λ p _ _ (proj_spec h w).2 hb))

def DerivativeSpan (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ Pol :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.dK κ (abscissaPolynomialInclusion F)}

theorem w_decomp {w : Fin 4 → ℂ} (hw : w ∈ Λ.GraphSubspace) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.w1 + c1 • Λ.w2 := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Lat.w1, Lat.w2,
    mul_comm]

theorem dv_w1_dK (κ : Fin 2 → ℕ) (b : Pol) :
    Λ.dv Λ.w1 (Λ.dK κ b) = Λ.dK ![κ 0 + 1, κ 1] b := by
  simp only [Lat.dK, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem dv_w2_dK (κ : Fin 2 → ℕ) (b : Pol) :
    Λ.dv Λ.w2 (Λ.dK κ b) = Λ.dK ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.dv Λ.w2) (Λ.dv Λ.w1) := fun x => dv_dv_comm Λ _ _ x
  simp only [Lat.dK, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem dv_mem_Sp_succ (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.GraphSubspace) {b : Pol}
    (hb : b ∈ DerivativeSpan Λ F s) : Λ.dv w b ∈ DerivativeSpan Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := w_decomp Λ hw
  have hle : DerivativeSpan Λ F s ≤ (DerivativeSpan Λ F (s + 1)).comap (Λ.dv (c0 • Λ.w1 + c1 • Λ.w2)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.dv (c0 • Λ.w1 + c1 • Λ.w2) (Λ.dK κ (abscissaPolynomialInclusion F)) ∈ DerivativeSpan Λ F (s + 1)
    rw [Z.directionalDerivation_add₃, Z.directionalDerivation_smul₂, Z.directionalDerivation_smul₂, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, dv_w1_dK, dv_w2_dK]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem mem_ideal_of_mem_derivativeSpan (F : MvPolynomial (Fin 4) ℂ) (p : Ideal Pol) {s N : ℕ} (hsN : s ≤ N)
    (hp : DerivativeIdeal₃ Λ F N ≤ p) {b : Pol} (hb : b ∈ DerivativeSpan Λ F s) : b ∈ p := by
  have : DerivativeSpan Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem words_apply_mem_of_mem_derivativeSpan (F : MvPolynomial (Fin 4) ℂ) (p : Ideal Pol) (N : ℕ) (hp : DerivativeIdeal₃ Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : Valid (Stab Λ p) Λ.GraphSubspace ws) :
    ∀ (t s : ℕ) (b : Pol), cnt ws ≤ t → b ∈ DerivativeSpan Λ F s → s + t + 1 ≤ N → app Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact mem_ideal_of_mem_derivativeSpan Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have hws' : Valid (Stab Λ p) Λ.GraphSubspace ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [cnt_cons] at hc
    rw [app_cons]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih hws' (t - 1) (s + 1) _ (by omega) (dv_mem_Sp_succ Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [word_apply_directionalDerivation_comm]
      exact (hx.2 hx1) _ (ih hws' t s b (by simpa using hc) hb hst)

theorem Ir_le_Qi_of_Ir_succ_le (F : MvPolynomial (Fin 4) ℂ) (p : Ideal Pol) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : DerivativeIdeal₃ Λ F ((r + 1) * T') ≤ p) : DerivativeIdeal₃ Λ F (r * T') ≤ DerivationWordIdeal Λ p (Stab Λ p) Λ.GraphSubspace (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [app_cons, directionalDerivation_curve, app_zero]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine words_apply_mem_of_mem_derivativeSpan Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem iterate_mem_derivationWordIdeal (p : Ideal Pol) {J : Finset (Fin 4)} (h : IsCompl (cS J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.GraphSubspace.map (proj h)) :
    ∀ (t : ℕ) (b : Pol), k ≤ t → b ∈ DerivationWordIdeal Λ p (Stab Λ p) Λ.GraphSubspace t →
      (⇑(Λ.dv x))^[k] b ∈ DerivationWordIdeal Λ p (Stab Λ p) Λ.GraphSubspace (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun hk0 => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact dv_mem_Qi_of_mem_map_proj Λ p h (hx (Nat.succ_pos k)) h1

theorem foldr_mem_derivationWordIdeal (p : Ideal Pol) {J : Finset (Fin 4)} (h : IsCompl (cS J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.GraphSubspace.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : Pol), (L.map μ).sum ≤ t → b ∈ DerivationWordIdeal Λ p (Stab Λ p) Λ.GraphSubspace t →
      (L.foldr (fun j g => (⇑(Λ.dv (u j)))^[μ j] ∘ g) id) b ∈
        DerivationWordIdeal Λ p (Stab Λ p) Λ.GraphSubspace (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := iterate_mem_derivationWordIdeal Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def weightedOrderIdeal {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end DerivationWordIdeals

end

end IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

theorem Z4i_of_Z1t (hZ1t : Z1t) : Z4i := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : translateExpIdeal Λ F (r * T') p J Γ p1 u γ ≤ weightedOrderIdeal (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, hγla⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have hbQ := Ir_le_Qi_of_Ir_succ_le Λ F p T' r hT hp hb
    have hword := foldr_mem_derivationWordIdeal Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum hbQ
    have hzero := zero_at_shift Λ hZ1t p h z la hla hz.1 (by rw [hγla]; exact (hz.2.2 γ hγ).1)
      _ (mem_of_mem_Qi Λ p _ _ hword)
    rw [hγla] at hzero
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.psi (z + γ))).toRingHom (derivationWord (fun j => Λ.dv (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, derivationWord]
    rw [hzero, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end IsogenyEstimate.TranscendenceArgument
