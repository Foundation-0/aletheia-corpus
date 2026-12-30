import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic
import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas
import AbcConjecture.Foundations.JetTheory.IndependentCopies.Renamings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

namespace DepthOne

theorem variableShear_one_zero₂ {σ : Type} [DecidableEq σ] (Z : σ → IVar) (α γ : σ) : variableShear Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [variableShear]
  · simp [variableShear, Function.update_of_ne hx]

theorem shear_eq_map {σ : Type} [DecidableEq σ] (Z : σ → IVar) (α γ : σ) (β χ : ℤ) :
    variableShear Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [variableShear]
  · simp [variableShear, hx, Function.update_of_ne hx]

theorem moveFamily_inv_moveFamily {σ : Type} (g : GG) (Z : σ → IVar) : mvF g⁻¹ (mvF g Z) = Z := by
  funext α
  exact AbcFoundations.JetTheory.FreshCopies.varMove_inv_varMove g (Z α)

theorem exists_unique_blk {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : Blk dep, G.Blk.l b₀ = l ∧ G.Blk.j b₀ = 0 ∧ ∀ β : Blk dep, G.Blk.l β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem shear_frame_eq_frame_update {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : BlockVariableName dep → IVar) (z : ι → ℤ) (l : ι)
    (b₀ : Blk dep) (hb₀ : G.Blk.l b₀ = l) (huniq : ∀ β : Blk dep, G.Blk.l β = l → β = b₀) :
    variableShear (G.fr dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.fr dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [variableShear, G.fr]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [variableShear, G.fr, hb₀]
    · have hl : G.Blk.l β ≠ l := fun h => hβ (huniq β h)
      simp [variableShear, G.fr, hβ, hl]

end DepthOne

theorem congruenceOf : CongruenceOf := by
  intro kits rungCombinatoricsOf₂ gramFacts mildClosure standardRepLaws₂ stdRepFrame heightLower trackStep trackWords trackVal
  intro A d n ι _ _ K dep τ a std shape V z l u g b s hz hdep hzl hu hg0 hgQ hs
  have hN : K.Nums := std.num
  obtain ⟨b₀, hb₀l, hb₀j, hb₀u⟩ := DepthOne.exists_unique_blk hdep
  have hsb : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hb₀l]
    · have hβl : G.Blk.l β ≠ l := fun h => hβ (hb₀u β h)
      simp [hβ, hβl]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : Blk dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsb β]
    constructor
    · split_ifs <;> simp
    · simp
  have hwok : AdmissibleWeights s (0 : Blk dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsb b₀, if_pos rfl]; norm_num)⟩
  have mk := mildClosure K hN
  have rk := standardRepLaws₂ K hN (BlockVariableName dep)
  have rl := rungCombinatoricsOf₂ K dep τ hN shape
  have gl := gramFacts K dep τ hN shape
  obtain ⟨-, -, confMv, -, offMap, -⟩ := kits.var
  obtain ⟨e1, e2, -⟩ := kits.steps
  have t6 := kits.exact.t6
  obtain ⟨hslim, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have hil : Interlace (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = wtN (G.Blk.j b₀) (0 + 1) := by
      funext j
      simp [G.wt, wtN, hb₀j, hsb]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = wtN (G.Blk.j b₀) 0 := by
      funext j
      simp [G.wt, wtN, hb₀j]
    rw [e₁, e₀]
    exact rl.interlace b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (gl.wt_nrm 1 s 0 hwk).2
    have h₂ := hN.mul_pow_le (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.Q_pos
    rw [pow_one] at h₂
    linarith
  have hcurve : K.CurveIn (mvF (a.mv z) a.F) a.zF (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { conf := confMv a.F a.zF 0 a.conf (a.mv z)
      big := fun δ => (a.size δ).2
      card := rl.card.2.2
      ne := by simp
      gap := a.gap b₀
      slim := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 hslim
      rp := rk.mv a.F _ _ _ _ _ (a.mv z) a.conf.1 hrp
      il := hil
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := std.con _ _ _ _ _ _ hcurve
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hzexp : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.Mx l = Real.exp (a.Mx l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.Mx l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.mx l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.J_pos.le (hN.one_le_pow 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.Mx l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.Mx l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg hzl.le⟩
  have hs₀pos : 0 < s₀ := by omega
  have hus₀ : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have hs₀r : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have hs₀le : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := hs₀r ▸ hzexp
  have hlogu0 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have hlogu : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.J_pos]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd hs₀pos hus₀
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have hk2 : 2 ≤ K.k := hN.nodes.1
  have hkpos : 0 < K.k := by omega
  have hkR : (0 : ℝ) < K.k := by exact_mod_cast hkpos
  obtain ⟨hC₁, hC₂, hCpos, -⟩ := hN.ceil_er_four_bounds
  have hφ0 : 0 ≤ g * K.sig := mul_nonneg hg0 hN.sig_pos.le
  have her4 : 1 ≤ K.er 4 := hN.one_le_errorUnit (by norm_num)
  have he52 : (K.k : ℝ) * (2 * K.er 60) ≤ K.k * K.er 52 := by
    have h₁ := hN.hundred_mul_er_le_of_lt (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.er_anti_of_le (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.errorUnit_pos₂ 60
    exact mul_le_mul_of_nonneg_left (by linarith) hkR.le
  have he50 : (K.k : ℝ) * (2 * K.er 60) ≤ K.k * K.er 50 := by
    have h₁ := hN.er_anti_of_le (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hkR.le
    linarith
  have hQ10 : 2 ≤ K.Q ^ 10 := by
    have := hN.nat_mul_pow_le (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hQ9 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.nat_mul_pow_le (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, hcL⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.er 4⌉₊)
    ((K.k : ℤ) * V.lev s 0 b - ((K.k * ⌈K.er 4⌉₊ : ℕ) : ℤ)) hs₀pos hus₀ (Nat.mul_pos hkpos hCpos)
  have hc₁' : (K.k : ℤ) * V.lev s 0 b - (K.k : ℤ) * (⌈K.er 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hc₂' : c ≤ (K.k : ℤ) * V.lev s 0 b := by
    push_cast at hc₂
    linarith
  have hcR₁ : (K.k : ℝ) * (V.lev s 0 b : ℝ) - (K.k : ℝ) * (⌈K.er 4⌉₊ : ℝ) < c := by exact_mod_cast hc₁'
  have hcR₂ : (c : ℝ) ≤ (K.k : ℝ) * (V.lev s 0 b : ℝ) := by exact_mod_cast hc₂'
  have hdev : -(⌈K.er 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.lev s 0 b ∧ (c : ℝ) / K.k - V.lev s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.lev s 0 b = ((c : ℝ) - K.k * V.lev s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hkR]
      linarith
    · rw [div_le_iff₀ hkR]
      linarith
  have hdev₁ : |(c : ℝ) / K.k - V.lev s 0 b| ≤ 2 * K.er 4 := by
    rw [abs_le]
    constructor <;> linarith [hdev.1, hdev.2]
  have hw₁ := V.win s 0 b
  have hw₂ := V.win s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one hφ0
  have ecast : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have hdev₂ : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.lev s 0 (b - g)| ≤ 5 * K.er 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [ecast]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [hdev.1, hdev.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have hrep₀ := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, DepthOne.variableShear_one_zero₂] at hrep₀
  have hrp₀ : K.IsEffectiveStandardRep (G.fr dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.er 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.mv_off z hz) hrep₀) he52 (by norm_num) le_rfl
  have hback := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ hcurve.conf.1 hrep₀
  rw [DepthOne.moveFamily_inv_moveFamily] at hback
  have hHL := heightLower a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) hkpos hwk
    (rk.mono _ _ _ _ _ _ _ _ _ hback he50 (by norm_num) hQ10)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) hrep₀.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at hcL
  have hoffS : Off (variableShear (mvF (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (variableShear (G.fr dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [DepthOne.shear_eq_map, DepthOne.shear_eq_map]
    exact offMap _ _ _ (a.mv_off z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have hrpS := rk.off _ _ _ _ _ 97 _ hoffS (hrep s₀ hs₀le)
  rw [hs₀, DepthOne.shear_frame_eq_frame_update a.F z l b₀ hb₀l hb₀u] at hrpS
  have hcond : ∀ β, s β ≤ (0 : Blk dep → ℝ≥0) β ∨ Function.update z l 0 (G.Blk.l β) = 0 := by
    intro β
    by_cases hβ : G.Blk.l β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have hrpS' : K.IsEffectiveStandardRep (G.fr dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.er 60)) 97 2 := by
    rw [stdRepFrame K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [stdRepFrame K a.F (Function.update z l 0) s 0 _ _ _ _ _ hcond] at hrpS
  have ts₁ := trackStep a hN shape K.k 2 z s 0 (h 0) c (V.lev s 0 b) (2 * K.er 4) hkpos hwok hrp₀ hdev₁
  have ts₂ := trackStep a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.lev s 0 (b - g))
    (5 * K.er 4) hkpos hwok (rk.mono _ _ _ _ _ _ _ _ _ hrpS' he52 (by norm_num) le_rfl) hdev₂
  rw [ecast] at ts₂
  have hadm0 : a.Adm 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have tv₁ := ((trackVal a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hwok⟩).1
  have tv₂ := ((trackVal a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hwok⟩).1
  have dA := (trackWords a hN shape).2 _ _ (a.stp z s 0 (V.lev s 0 b)) _ _ _ _ tv₁ ts₁ hQ9.1
  have dB := (trackWords a hN shape).2 _ _ (a.stp 0 s 0 (V.lev s 0 (b - g))) _ _ _ _ ts₂ tv₂ hQ9.2
  have hM0 := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : Steps.lenAt A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.er 5 * K.J := by
    have hprod : K.er 4 * K.er 5 = K.er 9 * K.lam := by
      rw [Ctx.Nums.errorUnit_mul_errorUnit]
    have hk9 : K.J ≤ K.k * K.er 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast hkpos
      have h₂ : (1 : ℝ) ≤ K.k * K.er 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.one_le_errorUnit (by norm_num)))
          hN.one_le_lam
      exact le_mul_of_one_le_left hN.J_pos.le h₂
    have h60 : (K.k : ℝ) * (K.er 60 * K.lam * K.J) ≤ K.k * (K.er 9 * K.lam * K.J) := by
      have h₁ := hN.er_anti_of_le (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lam_pos.le) hN.J_pos.le
      exact mul_le_mul_of_nonneg_left h₂ hkR.le
    have hDk := mul_le_mul_of_nonneg_left hD hkR.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ hkR.le) hM0
    push_cast at hcL
    have key : (K.k : ℝ) * K.er 4 * Steps.lenAt A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.er 4 * (5 * K.er 5 * K.J) := by
      have e : (K.k : ℝ) * K.er 4 * (5 * K.er 5 * K.J) = 5 * (K.k * K.er 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.er 4 * (5 * K.er 5 * K.J) = 5 * (K.k * (K.er 4 * K.er 5) * K.J) by ring, hprod]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos hkR (hN.errorUnit_pos₂ 4))
  have hmono := (t6 A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ hφ0 hG₁
  have hsig : K.sig ≤ K.lam := by linarith [hN.sig_bounds.2, hN.lam_pos]
  have hφQ : g * K.sig ≤ K.Q * K.lam := mul_le_mul hgQ hsig hN.sig_pos.le hN.Q_pos.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.mul_div_le (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.mul_div_le (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hl0 := hN.lam_pos.ne'
  have hq4 := (hN.pow_pos' 4).ne'
  have hq3 := (hN.pow_pos' 3).ne'
  have hr₁ : 2 * (2 * K.er 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [Ctx.Nums.er_eq_lam_div_pow]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.er 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [Ctx.Nums.er_eq_lam_div_pow]
    field_simp
    ring
  have hd : ValLat.d1 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValLat.d1 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at dB
    refine (add_le_add dA dB).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : ValLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ ValLat.d1 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [ValLat.d1_eq]
    linarith [ValLat.rel_nonneg ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : ValLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ ValLat.d1 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [ValLat.d1_eq]
    linarith [ValLat.rel_nonneg (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : ValLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have hrel0 : 0 ≤ ValLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (ValLat.rel_nonneg _ _) (ValLat.rel_nonneg _ _)
  have hends : Real.log u * (g * K.sig) * (ValLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.er 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul hlogu hφQ hφ0 (by linarith [hN.J_pos])
    have h₂ := mul_le_mul h₁ hrel hrel0
      (by have := hN.J_pos; have := hN.Q_pos; have := hN.lam_pos; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.er 3 * K.J := by
      rw [Ctx.Nums.er_eq_lam_div_pow]
      field_simp
      ring
    linarith
  have hfin : 90 * K.er 3 * K.J + 5 * K.er 5 * K.J ≤ 3 * K.er 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.hundred_mul_er_le_of_lt (i := 2) (j := 3) (by norm_num)) hN.J_pos.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.hundred_mul_er_le_of_lt (i := 2) (j := 5) (by norm_num)) hN.J_pos.le
    have h₃ := mul_pos (hN.errorUnit_pos₂ 2) hN.J_pos
    linarith
  calc Steps.lenAt A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ Steps.lenAt A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + Steps.lenAt A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ hφ0
    _ ≤ Steps.lenAt A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (Steps.lenAt A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + Steps.lenAt A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ hφ0)
    _ ≤ Real.log u * (g * K.sig) * ValLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.er 5 * K.J + Real.log u * (g * K.sig) * ValLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ hφ0).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ hφ0).2)
    _ = Real.log u * (g * K.sig) * (ValLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.er 5 * K.J := by ring
    _ ≤ 90 * K.er 3 * K.J + 5 * K.er 5 * K.J := by linarith
    _ ≤ 3 * K.er 2 * K.J := hfin

end AbcNumberFields.E.Scale
