module

public import AbcConjecture.Foundations.Heights.Transfer.CharacteristicTwoBound
import AbcConjecture.Foundations.Heights.CarryModel.Cone
import AbcConjecture.Foundations.JetTheory.BlockGradings

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone CarryModel

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zl (ζ : Comb W n) (E : Fin 2 → NameSampleSpace → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def p0 (ζ : Comb W n) (E : Fin 2 → NameSampleSpace → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem zetaLabels_eq (E : Fin 2 → NameSampleSpace → ZMod (p ^ n)) :
    zl ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem p0_eq (E : Fin 2 → NameSampleSpace → ZMod (p ^ n)) : p0 ζ E = ζ E (coneSumWeights n ![2, 1]) := rfl
private theorem nrm_p0 (h : IsZeta ζ κ κ₁ l) {E : Fin 2 → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) :
    HCone.nrm (p0 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← coneInner_self, p0_eq, inner_zeta_tops h hE]
  norm_num

theorem end_one (h : IsZeta ζ κ κ₁ l) {E : Fin 2 → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) :
    let hP := hS p (N3 _) (zl ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (p0 ζ E) ^ 2 ≤ 5 * (n * κ) - HCone.nrm hP ^ 2 := by
  intro hP
  have three := hS_three W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : p0 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [box_zeta h hE, ← zeta_tops_single h hE, ← h.add E _ _ hE, ← tops_map_add, p0_eq]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zeta_shear h (unif_two.1 hE), ← zetaLabels_eq] at three
  have F1 := coneInner_box_superadditive hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, coneInner_comm hP (zeta ζ _), coneInner_comm hP (_ ⊞₂ _)] at F1
  rw [dist_sq_eq, nrm_p0 h hE]
  linarith

section FourFive
variable (h : IsZeta ζ κ κ₁ l) {E : Fin 2 → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (JetTheory.pair (wv q l₁) (wv q l₂)))

private def partialSumVariables (q l₁ l₂ : ℕ) : Fin 3 → NameSampleSpace → ℕ := ![wv q l₁, fun ω => wv q l₁ ω + wv q l₂ ω, wv q l₂]
private theorem funOf_sumv_pair (v : Fin 3) : JetTheory.FunOf (partialSumVariables q l₁ l₂ v) (JetTheory.pair (wv q l₁) (wv q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [partialSumVariables, e₁, e₂]
private def shift (E : Fin 2 → NameSampleSpace → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : NameSampleSpace) : ZMod (p ^ n) :=
  E α ω + ![(wv q l₁ ω : ZMod (p ^ n)), wv q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem sum_dist_carry (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ lab W l (partialSumVariables q l₁ l₂ v)) (z v ⊞₂ fl W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => wv q l₁ ω + wv q l₂ ω := hi.2.1.funOf (funOf_sumv_pair 1)
  have carry : dist (JetTheory.FZ W fun ω => wv q l₁ ω + wv q l₂ ω) (JetTheory.FZ W fun ω => (wv q l₁ ω + wv q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((JetTheory.dist_sq_varFiltration_of_funOf loc fun _ _ e => congrArg (· % q) e).trans_le (H_carry loc ?_))
    intro ω
    linarith [wv_lt_of_two_le hq l₁ ω, wv_lt_of_two_le hq l₂ ω]
  have one := dist_box (z 1) (lab W l (partialSumVariables q l₁ l₂ 1)) (z 1) (fl W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show fl W l q l₁ l₂ 0 = lab W l (partialSumVariables q l₁ l₂ 0) from rfl,
    show fl W l q l₁ l₂ 2 = lab W l (partialSumVariables q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((HCone.dist_smul l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem smul_label {g : GG} (hg : ∀ α, variableMap₂ g (E α) = shift E q l₁ l₂ α)
    (hW : variableMap₂ g (JetTheory.pair (wv q l₁) (wv q l₂)) = JetTheory.pair (wv q l₁) (wv q l₂)) (v : Fin 3) :
    g • (zl ζ E v ⊞₂ lab W l (partialSumVariables q l₁ l₂ v)) = zl ζ E v ⊞₂ lab W l (partialSumVariables q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := JetTheory.unif_pair_iff.1 (unif_two.1 hE)
  have u : ∀ v, Unif (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (JetTheory.unif_pair_iff.1 (unif_add (unif_two.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (partialSumVariables q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (funOf_sumv_pair v)
  have move : variableMap₂ g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + partialSumVariables q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [partialSumVariables, h₀, h₁, add_add_add_comm]
  rw [JetTheory.g_box, (fixX_label l ind.2.1).2.mono (funOf_sumv_pair v) g hW]
  exact (congrArg (· ⊞₂ _) ((smul_zeta h (u v) g).trans (congrArg _ move))).trans (zeta_add_box_label h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem unif_shift : (Unif fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (JetTheory.pair (wv q l₁) (wv q l₂)) :=
  hi.shear hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem step_four {δ : ℝ}
    (hδ : dist (hS p (N3 _) (fun v => zl ζ E v ⊞₂ fl W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) ≤ δ) :
    dist (p0 ζ (shift E q l₁ l₂) ⊞₂ pairLabel W l q l₁ l₂) (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := JetTheory.exists_shear hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, variableMap₂ g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := hS p (N3 _) (fun v => zl ζ E v ⊞₂ lab W l (partialSumVariables q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, hS_smul p W g N3_injective]
    simp only [smul_label h hE hi hg' hW]
  have move : g • (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) = p0 ζ (shift E q l₁ l₂) ⊞₂ pairLabel W l q l₁ l₂ := by
    rw [JetTheory.g_box, pairLabel, (fixX_label _ hi.2.1).2 g hW, p0_eq, h.equi E _ g hE, funext hg', p0_eq]
  have near : dist h₀ (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((hS_lip W.mass p N3_injective _ _ _).1.trans (sum_dist_carry hq hi _)) hδ)
  have near' : dist h₀ (g • (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂)) = dist h₀ (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂)) (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) h₀]

include h hE hi in
private theorem inner_zeta_pairLabel_eq : HCone.ip (zeta ζ (E 0)) (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) = 2 * (n * κ) := by
  have := inner_boxAdd_eq_add h hE hi (fixed_zero₂ _) (fixX_label (3 / 2 * l) hi.2.1) (coneSumWeights n (Pi.single 0 1)) (coneSumWeights n ![2, 1])
  rw [box_zero, inner_zeta_tops h hE, zeta_tops_single h hE] at this
  simpa using! this

include h hE in
private theorem inner_label_le_exact {Δ : Type} {A : NameSampleSpace → ZMod (p ^ n)} {Z : NameSampleSpace → Δ} (hA : Unif A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (JetTheory.pair A Z)) (c : ℝ≥0) :
    HCone.ip (zeta ζ fun ω => A ω + E 0 ω) (p0 ζ E ⊞₂ lab W c (JetTheory.pair A Z)) ≤ c * (n * κ₁) := by
  have u₀ : Unif (E 0) := (JetTheory.unif_pair_iff.1 (unif_two.1 hE)).1
  have u : Unif (JetTheory.pair A (E 0)) := JetTheory.unif_pair_iff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have fA : JetTheory.FixX W (JetTheory.pair A Z) (zeta ζ A) := fixed_zeta h hA fun _ _ e => congrArg Prod.fst e
  have fL : JetTheory.FixX W (JetTheory.pair A Z) (lab W c (JetTheory.pair A Z)) := fixX_label c hi.2.1
  have lip := dist_box (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (p0 ζ E ⊞₂ lab W c (JetTheory.pair A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, zeta_shear h u, box_comm (zeta ζ A), ← zeta_tops_single h hE, p0_eq, box_prod h hE hi fL] at lip
  have sq := pow_le_pow_left₀ dist_nonneg lip 2
  rw [h.prod E _ _ _ _ _ hE hi fA fL, h.add E _ _ hE, box_comm (ζ E _), dist_box_self, dist_sq_eq, dist_sq_eq,
    inner_zeta_label_pair h hA hAZ, nrm_zeta_sq h hA, nrm_zeta_sq h (JetTheory.unif_pair_iff.1 (unif_add u)).1,
    ← coneInner_self (_ ⊞₂ _), inner_boxAdd_eq_add h hE hi fL fL, coneInner_self, coneInner_self] at sq
  rw [p0_eq]
  linarith

include h hE hq hi in
private theorem inner_le_add_binEntropy_error (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    HCone.ip (zeta ζ (shift E q l₁ l₂ 0)) (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have logq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, hYq, hA, hAZ, hY, near⟩ := exists_model (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace near := near.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have fano : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((fano_le h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : JetTheory.FunOf (JetTheory.pair Y (wv q l₂))
      (JetTheory.pair (fun ω => (Y ω : ZMod (p ^ n))) (JetTheory.pair (fun ω => Y ω / p ^ n) (wv q l₂))) := fun ω ω' e => by
    simp only [JetTheory.pair, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have forth : JetTheory.FunOf (JetTheory.pair (fun ω => (Y ω : ZMod (p ^ n))) (JetTheory.pair (fun ω => Y ω / p ^ n) (wv q l₂)))
      (JetTheory.pair Y (wv q l₂)) := fun ω ω' e => by
    simp only [JetTheory.pair, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := inner_label_le_exact h hE hA hAZ (hY.mono (fun _ _ e => e) forth) (3 / 2 * l)
  rw [show lab W _ _ = lab W _ (JetTheory.pair Y (wv q l₂)) from congrArg (_ • ·) (JetTheory.varFiltration_congr forth back)] at exact
  have ux : Unif (shift E q l₁ l₂ 0) := (JetTheory.unif_pair_iff.1 (unif_two.1 (unif_shift hE hi).1)).1
  have ux' : Unif fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (JetTheory.unif_pair_iff.1 (unif_add (JetTheory.unif_pair_iff.2
    ⟨hA, (JetTheory.unif_pair_iff.1 (unif_two.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (forth _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have dx : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (dist_zeta h ux ux').trans (mul_le_mul_of_nonneg_left (fano
      (JetTheory.H_le_fano ((ux.1.pair ux'.1).comp fun x => x.1 - x.2) 0) (prob_nonneg₂ _)
      ((prob_mono₂ fun ω hω e => hω ?_).trans near) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have few : ∀ {Z : NameSampleSpace → ℕ}, (∀ ω, Z ω < q) → (Set.range (JetTheory.pair Z (wv q l₂))).ncard ≤ q ^ 2 := fun hZ => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [hZ ω, wv_lt_of_two_le hq]
  have logsq : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have df : dist (pairLabel W l q l₁ l₂) (lab W (3 / 2 * l) (JetTheory.pair Y (wv q l₂))) ≤ 3 * l * η := by
    have h₁ := fano (JetTheory.condEntropy_le_fano hi.2.1 hY.2.1 (few (wv_lt_of_two_le hq l₁))) (prob_nonneg₂ _)
      ((prob_mono₂ fun ω hω e => hω (Prod.ext e rfl)).trans near) (Real.log_natCast_nonneg _) logsq
    have h₂ := fano (JetTheory.condEntropy_le_fano hY.2.1 hi.2.1 (few hYq)) (prob_nonneg₂ _)
      ((prob_mono₂ fun ω hω e => hω (Prod.ext e.symm rfl)).trans near) (Real.log_natCast_nonneg _) logsq
    have swap := JetTheory.H_mono (hY.2.1.pair hi.2.1) (Z' := JetTheory.pair (JetTheory.pair (wv q l₁) (wv q l₂)) (JetTheory.pair Y (wv q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (dist_label_le_entropy W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have np : HCone.nrm (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have nκ : 0 ≤ n * κ := nrm_zeta_sq h ux ▸ sq_nonneg _
    have h₁ : HCone.nrm (p0 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [nrm_p0 h hE, mul_pow, Real.sq_sqrt nκ]; linarith) (by positivity) |>.2
    have h₂ : HCone.nrm (pairLabel W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(norm_sq_and_inner_node_labels W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt logq]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) logq]) (by positivity) |>.2
    have h₃ := dist_box (p0 ζ E) (pairLabel W l q l₁ l₂) 0 0
    rw [box_zero] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := product_sub_product_le (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := product_sub_product_le (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂)
    (p0 ζ E ⊞₂ lab W (3 / 2 * l) (JetTheory.pair Y (wv q l₂)))
  have dp := dist_box (p0 ζ E) (pairLabel W l q l₁ l₂) (p0 ζ E) (lab W (3 / 2 * l) (JetTheory.pair Y (wv q l₂)))
  rw [dist_self, zero_add] at dp
  rw [coneInner_comm (_ ⊞₂ _), coneInner_comm (_ ⊞₂ _)] at c₁
  rw [nrm_zeta h ux'] at c₂
  replace c₁ := c₁.trans (mul_le_mul np dx dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans df) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end FourFive

theorem end_four_five (h : IsZeta ζ κ κ₁ l) {E : Fin 2 → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (JetTheory.pair (wv q l₁) (wv q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (hS p (N3 _) (fun v => zl ζ E v ⊞₂ fl W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hE', hi'⟩ := unif_shift hE hi
  have lip := product_sub_product_le (zeta ζ (shift E q l₁ l₂ 0)) (p0 ζ (shift E q l₁ l₂) ⊞₂ pairLabel W l q l₁ l₂)
    (p0 ζ E ⊞₂ pairLabel W l q l₁ l₂)
  rw [inner_zeta_pairLabel_eq h hE' hi', nrm_zeta h (JetTheory.unif_pair_iff.1 (unif_two.1 hE')).1] at lip
  linarith [inner_le_add_binEntropy_error h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (step_four h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end AbcFoundations.Heights
