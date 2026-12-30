module

public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.IntegerNodes
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.Approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone LocalPeriod

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ Δ : Type}

namespace LocalCut
section Lines
variable {m : ℕ} [NeZero m] {E₁ E₂ : NameSampleSpace → ZMod m}
omit [NeZero m] in
theorem funOf_linearForm {Z : NameSampleSpace → Δ} (h₁ : FunOf E₁ Z) (h₂ : FunOf E₂ Z) (s : ℤ) : FunOf (ln E₁ E₂ s) Z :=
  fun ω ω' e => by rw [ln, ln, h₁ ω ω' e, h₂ ω ω' e]
theorem uniform_pair_linearForm_right (h : Unif (pair E₁ E₂)) (s : ℤ) : Unif (pair (ln E₁ E₂ s) E₂) := by
  obtain ⟨u₁, u₂, i⟩ := unif_pair_iff.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact unif_pair u u₂ i'
omit [NeZero m] in
theorem indep_pair_linearForm {Z : NameSampleSpace → Δ} (h : Indep (pair E₁ E₂) Z) (s : ℤ) : Indep (pair (ln E₁ E₂ s) E₂) Z :=
  indep_left h (funOf_pair (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) s) (funOf_snd _ _))
omit [NeZero m] in
theorem linearForm_add (V₁ V₂ : NameSampleSpace → ZMod m) (s : ℤ) : ln (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => ln E₁ E₂ s ω + ln V₁ V₂ s ω := funext fun ω => by simp only [ln]; ring
omit [NeZero m] in
theorem renameVar_ln (g : Ren) (s : ℤ) : variableMap₂ g (ln E₁ E₂ s) = ln (variableMap₂ g E₁) (variableMap₂ g E₂) s := rfl
end Lines

abbrev cutFiberAtSix (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := cut W θ (hZ p (fun v => (n3 v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem cutFiberAtSix_fix {Z : NameSampleSpace → Γ} (hZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Fix Z (y v)) (θ : ℝ≥0) :
    Fix Z (cutFiberAtSix θ y) := cut_fix hZ (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hy 6) θ
theorem g_cutFiberAtSix {Z : NameSampleSpace → Γ} (hZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Fix Z (y v)) (θ : ℝ≥0) (g : Ren) :
    g • cutFiberAtSix θ y = cutFiberAtSix θ fun v => g • y v := by
  rw [g_cut g ((fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hy 6).inPlus hZ), smul_integerNodeFiber (threeNodes_injective_algebraicClosure hp)]
theorem cutFiberAtSix_lip {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (hZ : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, Fix Z (y v)) (hy' : ∀ v, Fix Z' (y' v)) (θ : ℝ≥0) :
    dist (cutFiberAtSix θ y) (cutFiberAtSix θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (cut_lip ((fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hy 6).inPlus hZ) ((fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hy' 6).inPlus hZ') θ).trans
    (lipschitz_dist_integerNodeFiber_le p (threeNodes_injective_algebraicClosure hp) y y' 6)
theorem dist_g_cutFiberAtSix {Z : NameSampleSpace → Γ} (hZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Fix Z (y v)) (θ : ℝ≥0) (g : Ren) :
    dist (g • cutFiberAtSix θ y) (cutFiberAtSix θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [g_cutFiberAtSix hp hZ hy]
  exact cutFiberAtSix_lip hp (hZ.variableMap₅ g) hZ (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem normalPoint_and_le_of_eq_or [NeZero p] {n : ℕ} {lam η : ℝ} {T : Tower W n lam η} {j : ℕ} (hj : j < n)
    {r : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : IsNormalPoint r ∧ ShiftLe r (FZ W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.f_normalPoint j hj, T.f_le j hj⟩, ⟨T.GIsNormalPoint _ hj, T.G_le _ hj⟩]
end LocalCut
open LocalCut

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tower W n lam η}
theorem stability_of_labels (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂)) {Z : NameSampleSpace → Δ} (hi : Indep (pair E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, Fix Z (y v)) (σ : Ren) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (ln E₁ E₂ (n3 v)) ⊞₂ lam.toNNReal • T.G j E₂
    let ys := cut W (thetaNNReal η lam) (hZ p (fun v => (n3 v : ℤ)) y 6)
    let Φ := T.q j (ln E₁ E₂ 6) ⊞₂ hiN η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ ys)) (Φ ⊞₂ ys) ≤
      δ + 2 * √(2 * (∑ v, nrm (x v) + thetaNNReal η lam * √(H (pair E₁ E₂))) * nrm (pr0 ys)) := by
  intro x ys Φ hδ
  obtain ⟨nu, cutu, add⟩ := T.cut_nodes j hj r hr E₁ E₂ hE
  have uE₂ := (unif_pair_iff.1 hE).2.1
  have fG : Fix E₂ (T.G j E₂) := (T.GIsNormalPoint j hj.le).eqv.fix uE₂
  have fx : ∀ v, Fix (pair E₁ E₂) (x v) := fun v => fix_box
    (fix_smul (((normalPoint_and_le_of_eq_or hj hr).1.eqv.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hE _)).1).mono
      (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) _)) _) (fix_smul (fG.mono (funOf_snd _ _)) _)
  obtain ⟨uL, -, iL⟩ := unif_pair_iff.1 (uniform_pair_linearForm_right hE 6)
  have nΦ : InInvariantPolarCone Φ := (N_box_var iL ((T.q_normalPoint j hj).inN _ uL) ((T.q_normalPoint j hj).eqv.fix uL) (fix_smul fG _)).2
    (((T.GIsNormalPoint j hj.le).inN _ uE₂).smul _)
  have move := (dist_g_cutFiberAtSix hp (hE.1.pair hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => fix_box ((fx v).mono (funOf_fst _ _)) ((hy v).mono (funOf_snd _ _))) (thetaNNReal η lam) σ).trans hδ
  have near := cut_box hE hi (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) fx 6) (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hy 6) (thetaNNReal η lam) nu (cutu ▸ nΦ)
  rw [← add Z y hi hy, cutu] at near
  set w := cutFiberAtSix (thetaNNReal η lam) fun v => x v ⊞₂ y v
  have near' : dist w (Φ ⊞₂ ys) ≤ √(2 * (∑ v, nrm (x v) + thetaNNReal η lam * √(H (pair E₁ E₂))) * nrm (pr0 ys)) := by
    refine Real.le_sqrt_of_sq_le (near.trans ?_)
    gcongr
    exacts [nrm_nonneg _, norm_integerNodeFiber_le p (threeNodes_injective_algebraicClosure hp) x 6]
  have tri := dist_triangle4 (σ • (Φ ⊞₂ ys)) (σ • w) w (Φ ⊞₂ ys)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ ys) w] at tri
  linarith

namespace LocalCut
structure Ok (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  lam_nonneg : 0 ≤ lam
  eta_nonneg : 0 ≤ η
  eta_le : η ≤ 1
  fano : Fano (ZMod m) τ κ
  ell : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace Ok
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : Ok m lam η τ κ ℓ)
include h
theorem coe_lam : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.lam_nonneg
theorem coe_th : (thetaNNReal η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (by linarith [h.eta_le]))
theorem coe_hi : (hiN η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (by linarith [h.eta_nonneg]))
theorem kappa_nonneg : 0 ≤ κ := le_trans (by positivity) h.fano.2
theorem hi_le : (hiN η lam : ℝ) ≤ 2 * lam := by rw [h.coe_hi]; nlinarith [h.lam_nonneg, h.eta_le]
theorem th_le : (thetaNNReal η lam : ℝ) ≤ 2 * lam := by rw [h.coe_th]; nlinarith [h.lam_nonneg, h.eta_nonneg]
theorem th_add_hi : thetaNNReal η lam + hiN η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.coe_th, h.coe_hi, h.coe_lam]; ring)
end Ok

variable {τ κ ℓ : ℝ} (ok : Ok (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem stability_of_split_labels {r : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : NameSampleSpace → ZMod (p ^ n)} (hA : Unif (pair A₁ A₂)) {Z : NameSampleSpace → Δ} (hi : Indep (pair A₁ A₂) Z) (hD : Unif D)
    (hDZ : FunOf D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, Fix Z (c v)) (σ : Ren) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (ln A₁ A₂ (n3 v)) ⊞₂ c v))
      (lam.toNNReal • r (ln A₁ A₂ (n3 v)) ⊞₂ c v) ≤ δ)
    {ys : W.M.F} (hys : ys = cutFiberAtSix (thetaNNReal η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : nrm (pr0 ys) ≤ π) :
    dist (σ • ((T.q j (ln A₁ A₂ 6) ⊞₂ hiN η lam • T.G j A₂) ⊞₂ ys))
      ((T.q j (ln A₁ A₂ 6) ⊞₂ hiN η lam • T.G j A₂) ⊞₂ ys) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst hys
  have hG := T.GIsNormalPoint j hj.le
  obtain ⟨hr₁, hr₂⟩ := normalPoint_and_le_of_eq_or hj hr
  have uA₂ := (unif_pair_iff.1 hA).2.1
  have fD : Fix Z (lam.toNNReal • T.G j D) := fix_smul ((hG.eqv.fix hD).mono hDZ) _
  refine (stability_of_labels hp hj hr hA hi (fun v => fix_box (hc v) fD) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨uL, -, iL⟩ := unif_pair_iff.1 (uniform_pair_linearForm_right hA (n3 v))
    rw [box_swap iL (indep_pair_linearForm hi _) ((hr₁.inN _ uL).smul _) (fix_smul (hr₁.eqv.fix uL) _) ((hG.inN _ uA₂).smul _)
      (fix_smul (hG.eqv.fix uA₂) _) (hc v) fD, g_box, ← smul_box, smul_comm σ, flat]
    exact (dist_box_right _ _ _).trans (move v)
  · have h0 := ok.lam_nonneg
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.ell
    have lab : ∀ v : Fin 3, nrm (lam.toNNReal • r (ln A₁ A₂ (n3 v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (nrm_le_of_le hr₁ hr₂ (unif_pair_iff.1 (uniform_pair_linearForm_right hA (n3 v))).1).trans ok.ell
        have h₂ := (nrm_le_of_le hG (T.G_le j hj.le) uA₂).trans ok.ell
        refine (nrm_box_le _ _).trans ?_
        rw [nrm_smul, nrm_smul, ok.coe_lam]
        nlinarith
    have ent : √(H (pair A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.ell
      rw [(unif_pair_iff.1 hA).2.2.H, (unif_pair_iff.1 hA).1.H, uA₂.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => lab v
    have th := mul_le_mul ok.th_le ent (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (nrm_nonneg _) (by positivity)

theorem leShift_fixedProj {r : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : NameSampleSpace → ZMod (p ^ n)} {Z : NameSampleSpace → Δ} (hZ : Loc Z) (hD : Unif D) (hDZ : FunOf D Z) (hVZ : FunOf V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, Fix Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, Unif L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + ln V D (n3 v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {ys : W.M.F} (hys : ys = cutFiberAtSix (thetaNNReal η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : nrm (pr0 ys) ≤ π)
    {C : NameSampleSpace → Γ} (hC : FunOf C Z) {f : Γ → ZMod (p ^ n)} (hf : pr (fun ω => ln V D 6 ω ≠ f (C ω)) ≤ τ) :
    LeShift (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (prZ C ys) := by
  have hG := T.GIsNormalPoint j hj.le
  have hq := T.q_normalPoint j hj
  obtain ⟨A, hA, hi⟩ := exists_indep (ZMod (p ^ n) × ZMod (p ^ n)) hZ
  set A₁ : NameSampleSpace → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : NameSampleSpace → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : Unif (pair A₁ A₂) := hA
  replace hi : Indep (pair A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, σZ⟩ := exists_add₂ hA hi hVZ hDZ
  have uA₂ := (unif_pair_iff.1 hA).2.1
  have uL : ∀ s, Unif (ln A₁ A₂ s) := fun s => (unif_pair_iff.1 (uniform_pair_linearForm_right hA s)).1
  have iL : ∀ s, Indep (ln A₁ A₂ s) Z := fun s => indep_left (indep_pair_linearForm hi s) (funOf_fst _ _)
  have σL : ∀ s, variableMap₂ σ (ln A₁ A₂ s) = fun ω => ln A₁ A₂ s ω + ln V D s ω := fun s => by rw [renameVar_ln, σ₁, σ₂, linearForm_add]
  have fys : Fix Z ys := hys ▸ cutFiberAtSix_fix hp hZ (fun v => fix_box (hc v) (fix_smul ((hG.eqv.fix hD).mono hDZ) _)) _
  have main := stability_of_split_labels ok hp hj hr hA hi hD hDZ hc σ (δ := δ) ?_ (fun v => ?_) hys hπ
  rotate_left
  · rw [g_box, hG.eqv σ _ uA₂, hG.eqv σ _ hD, σ₂, renameVar_eq_of_funOf σZ hDZ]
    exact T.G_flat j hj.le _ _ (unif_pair uA₂ hD (indep_right (indep_left hi (funOf_snd _ _)) hDZ))
  · rw [g_box, smul_comm σ, (normalPoint_and_le_of_eq_or hj hr).1.eqv σ _ (uL _), σL, hc v σ σZ]
    exact move v _ (uL _) (iL _)
  rw [g_box, g_box, hq.eqv σ _ (uL _), σL, smul_comm σ, hG.eqv σ _ uA₂, σ₂, fys σ σZ] at main
  have fC : FunOf (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := pair (f ∘ C) D) (uniform_pair_linearForm_right hA 6) (indep_pair_linearForm hi 6) (funOf_pair fC hDZ)
  replace u' : Unif (pair (fun ω => ln A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (pair (fun ω => ln A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, u₂, i₁₂⟩ := unif_pair_iff.1 u'
  have cost : dist (T.q j fun ω => ln A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => ln A₁ A₂ 6 ω + ln V D 6 ω) ≤
      2 * lam * κ := (ok.fano.near₀ hq.eqv (T.q_le j hj) u₁ (σL 6 ▸ (uL 6).variableMap₃ σ)
    ((prob_mono₃ fun ω h (e : ln V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.hi_le ok.kappa_nonneg)
  refine leShift_of_one hq.eqv (fix_fixedProj_apply C ys) (uL 6) (indep_right (iL 6) hC) ?_
  rw [← fixedProj_pair_box_box i₁₂ i' hC (hq.inN _ u₁) (hq.eqv.fix u₁) ((hG.inN _ u₂).smul (hiN η lam))
      (fix_smul (hG.eqv.fix u₂) _) fys,
    ← fixedProj_pair_box_box (unif_pair_iff.1 (uniform_pair_linearForm_right hA 6)).2.2 (indep_pair_linearForm hi 6) hC (hq.inN _ (uL 6)) (hq.eqv.fix (uL 6))
      ((hG.inN _ uA₂).smul (hiN η lam)) (fix_smul (hG.eqv.fix uA₂) _) fys,
    proj_congr_of_funOf (Z' := pair (ln A₁ A₂ 6) C) (by fun_of) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (fixedProj_lipschitz _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((dist_box_left _ _ _).trans (dist_box_left _ _ _)).trans cost) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end LocalCut
end AbcFoundations.JetTheory
