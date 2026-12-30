import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : NameSampleSpace → ZMod Q} {a : W.M.F} {y : UniformVariablePoint W j}

private theorem div_le_inv_pow (hJ : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ hQ0, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem two_inv_pow_five (hJ : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJ
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem exists_sharp_hat {Δ : Type} {Z : NameSampleSpace → Δ} (hX : Unif X) (hi : Indep X Z) (hJ : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : NameSampleSpace → ZMod (p ^ n), Unif E ∧ Indep E Z ∧ pr (fun ω => E ω ≠ rs _ (iv X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, hEi, hpr⟩ := Vars.exists_res (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, hEi, le_trans (le_of_eq (LocalPeriod.prob_congr₄ fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [rs, iv]
  · push_cast
    exact div_le_inv_pow (by linarith) hpn

private theorem exists_shift_hat {Γ : Type} {T : NameSampleSpace → Γ} {S : Γ → ℤ} (hX : Unif X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (hJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (near : ∀ E : NameSampleSpace → ZMod (p ^ n), Unif E → pr (fun ω => E ω ≠ rs _ (iv X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, Shifts X id J T S g ∧ ∃ E : NameSampleSpace → ZMod (p ^ n), Unif E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => red p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have hXT := hT.symm
  obtain ⟨g, hgX, hgT⟩ := exists_add (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX hXT
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, hE₀, hE₀i, hE₀pr⟩ := exists_sharp_hat hX hXT (by linarith) hm hQ
  have hJ5 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := two_inv_pow_five hJ
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have hgE₀ : Indep (variableMap₂ g E₀) T := hgT ▸ hE₀i.variableMap₄ g
  obtain ⟨hE₁, hE₁i⟩ := LocalPeriod.shift_sub (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (hE₀.variableMap₃ g) hgE₀
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨hgT, ?_⟩, _, hE₁, hE₁i, near _ hE₁ ?_, ?_⟩
  · rw [LocalPeriod.prob_eq_zero_of_forall_not₃ fun ω h => h (congrFun hgX ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ rs _ (iv X) ω :=
      Vars.loc₂ hE₀.1 (hX.1.funOf fun ω ω' h => by simp [rs, iv, h]) fun u v => u ≠ v
    have moved := prob_renameVar g hloc
    have wrap := prob_wrap_le (V := fun ω => S (T ω)) hX
      (LocalPeriod.indep_right hXT fun ω ω' h => by simp only [h]) hS
    refine (LocalPeriod.prob_le_add (moved.trans_le hE₀pr)
      (wrap.trans (div_le_inv_pow (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (two_inv_pow_five hJ)
    simp only [not_not, variableMap₂, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun hgX ω
    simp only [rs, iv] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := near E₀ hE₀ (hE₀pr.trans hJ5)
    have hred : (fun ω => red p j ((fun ω => variableMap₂ g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = variableMap₂ g (red p j ∘ E₀) := funext fun ω => by
      simp only [red_eq_cast hjn, map_sub, map_intCast, sub_add_cancel, variableMap₂, Function.comp_apply]
    rw [hred, ← hy g _ (hE₀.comp (balanced_red hjn)), _root_.dist_smul]
    exact h₀

private theorem per_of (ρ : ℝ≥0) (hX : Unif X) (hjn : j ≤ n) (hJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (near : ∀ E : NameSampleSpace → ZMod (p ^ n), Unif E → pr (fun ω => E ω ≠ rs _ (iv X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    Per X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := exists_shift_hat hX hT (fun ω => (hS ω).1) hjn hJ hm hQ hy near
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => red p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = red p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [smulComm W g ρ a, dist_smul']
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem hi_of (ρ : ℝ≥0) (hX : Unif X) (hjn : j ≤ n) (hJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (near : ∀ E : NameSampleSpace → ZMod (p ^ n), Unif E → pr (fun ω => E ω ≠ rs _ (iv X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : UniformVariablePoint W j} {b : ℝ} (hq : LeUpToDist b y q) :
    IsNearlyBelow X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, hEi, h₁, h₂⟩ := exists_shift_hat hX hT hS hjn hJ hm hQ hy near
  refine ⟨g, hg, ?_⟩
  have hind : Indep (red p j ∘ E) (rs (p ^ j) (S ∘ T)) :=
    LocalPeriod.indep_left (LocalPeriod.indep_right hEi fun ω ω' h => by simp [rs, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (LocalPeriod.unif_pair (hE.comp (balanced_red hjn)) hB hind)
  rw [smulComm W g ρ a, ← smul_box, ← smul_box, dist_smul']
  gcongr
  set B := rs (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (red p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (red p j ∘ E) ω + B ω) ⊞₂ q B) (y (red p j ∘ E) ⊞₂ q B) +
        dist (y (red p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((dist_box_left _ _ _).trans h₂) hle)
          ((dist_box_left _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem lo_of (hExistsFresh : ExistsFresh) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : Numbers p n l θ R t J)
    (hX : Unif X) (hjn : j ≤ n) (hJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (near : ∀ E : NameSampleSpace → ZMod (p ^ n), Unif E → pr (fun ω => E ω ≠ rs _ (iv X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : UniformVariablePoint W j} {c : ℝ} (hr : Eqv r) (hrF : ShiftLe r fun E => l • FZ W E)
    (hc : LeUpToDist c r fun E => ρ • y E) : Lo X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE hEX
  obtain ⟨E₁, hE₁, -, hE₁pr⟩ := exists_sharp_hat hX hEX.symm (by linarith) hm hQ
  obtain ⟨h, hhX, hind⟩ := hExistsFresh (T := X) (Z := E) (E := E₁) hEX.symm hE₁.1
  set E₀ := variableMap₂ h E₁ with hE₀def
  have hE₀ : Unif E₀ := hE₁.variableMap₃ h
  have hE₀pr : pr (fun ω => E₀ ω ≠ rs _ (iv X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ rs _ (iv X) ω :=
      Vars.loc₂ hE₁.1 (hX.1.funOf fun ω ω' h => by simp [rs, iv, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((prob_renameVar h hloc).trans_le hE₁pr)
    refine LocalPeriod.prob_congr₄ fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun hhX ω
    simp only [hE₀def, variableMap₂, Function.comp_apply, rs, iv, hx]
  have hJ5 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := two_inv_pow_five hJ
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := red p j ∘ E₀
  have hD : Unif D := hE₀.comp (balanced_red hjn)
  have hEi : Indep E (pair E₀ X) := hind.symm
  have hsX := LocalPeriod.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE hEi
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have hsD := LocalPeriod.shift (f := D) hE hEi fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have hpair : Unif (pair E D) :=
    LocalPeriod.unif_pair hE hD (LocalPeriod.indep_right hEi fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJ
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have hlog : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨hent, -, hJt⟩ := hN.ent
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := hent.trans hJt
  have hfano : Fano (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have hagree : pr (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ rs _ (iv X) ω := by
      intro ω hne heq
      refine hne ?_
      simp only [D, Function.comp_apply, heq, rs, iv, red_eq_cast hjn, map_intCast, id]
      push_cast
      rfl
    refine (LocalPeriod.prob_mono₃ pt).trans (hE₀pr.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJ
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := hfano.near₀ hr hrF hsX.1 hsD.1 hagree
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.fano
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [dist_smul']
    exact mul_le_mul_of_nonneg_left (near E₀ hE₀ (hE₀pr.trans hJ5)) ρ.2
  have hcD := hc E D hpair
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((dist_box_right _ _ _).trans ha)
          ((dist_box_left _ _ _).trans (hF.trans hl))) hcD)
          ((dist_box_right _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem sourceOfRead_of (hExistsFresh : ExistsFresh) : SourceOfRead := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn hSrc hy hpm near
  have hJ : 16 ≤ J := by obtain ⟨-, h4, hJ⟩ := hN.ent; nlinarith
  have hX : Unif X := hSrc.unif
  obtain ⟨-, hQ, -⟩ := hSrc.size
  exact ⟨per_of ρ hX hjn hJ hpm hQ hy near, fun r c hr hrF hc => lo_of hExistsFresh hN hX hjn hJ hpm hQ near hr hrF hc,
    fun q b hq => hi_of ρ hX hjn hJ hpm hQ hy near hq⟩

end AbcNumberFields.E.LiftsP
