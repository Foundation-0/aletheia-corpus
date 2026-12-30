import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

namespace LiftBasic

variable {A : Host} {n : ℕ}

theorem eps_nonneg (L : LiftScale A n) : 0 ≤ L.ε := by
  unfold LiftScale.ε
  positivity

theorem h_nonneg {L : LiftScale A n} (hL : L.Units) : 0 ≤ L.h := by
  have hJ : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftScale.h
  positivity

theorem mu_nonneg {L : LiftScale A n} (hL : L.Units) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lost.2.2.1

theorem isRep_mono (S : Window A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → IVar} {w : σ → 𝒜 → A.O} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.IsRep Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.IsRep Z w a y e' p' m' := by
  unfold Window.IsRep Window.Most Window.RepAt at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP hPB => ⟨(hq P hP hPB).1, fun E hE => ((hq P hP hPB).2 E ?_).trans he⟩⟩
  unfold HatAt at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : LiftScale A n} (hL : L.Units) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.O} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z hZ
  obtain ⟨y, ⟨fy, iy, dy⟩, hr⟩ := h Z hZ
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨fy, iy, dy.trans hD⟩, isRep_mono _ hr (mul_le_mul_of_nonneg_right hc' (eps_nonneg L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (mu_nonneg hL))⟩

theorem zero (hp : ExactPointLaws) (L : LiftScale A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.O) (hw : ∀ P, FrameAt P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨Host.Fin'.zero, HarderNarasimhan.IsIntegerLabel.mono JetTheory.LeaveOne.intLab_zero (Nat.zero_le _),
    by simp [A.D_zero]⟩, ?_⟩
  unfold Window.IsRep Window.Most Window.RepAt
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have hpt := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : gd L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [gd, Gam]
  rw [h0, nrm_eq_zero] at hpt
  have hred : A.reduceFiltration₂ P 0 = 0 := nrm_eq_zero.1 (by rw [Host.norm_reduceFiltration]; exact nrm_eq_zero.2 rfl)
  rw [hpt, hred, dist_self]
  simp

theorem rows (hp : ExactPointLaws) {L : LiftScale A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.O} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z hZ
  obtain ⟨y, hy, hr⟩ := h Z hZ
  refine ⟨y, hy, ?_⟩
  unfold Window.IsRep Window.Most Window.RepAt at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP hPB => ⟨(hq P hP hPB).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP hPB).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP hPB).2 E hE

theorem vars (hm : RepresentativeMoveLaws) {L : LiftScale A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.O} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.O) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, form w' α v = form w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hZ : IsConfiguration₂ (Z' ∘ f) z 0 := by
    have := AbcNumberFields.E.varTop.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hZ
  refine ⟨y, hy, ?_⟩
  unfold Window.IsRep Window.Most at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP hPB => ?_⟩
  have off : Off (mvF 1 (Z' ∘ f)) (app (fun v => v ∘ f) Z') 0 := by
    change JetTheory.pr (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [JetTheory.pr]
  have pulls : Pulls (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP hPB)).carry Z' _ w' 1 0 (fun α => hZ.1 α) off pulls

theorem integer (hf : Finish) (hb : BoxFacts) {L : LiftScale A n} (hL : L.Units) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hZ
  obtain ⟨y, R, ⟨fy, -, hy⟩, hr⟩ := hB j Z hZ
  have hπ : 0 < L.π := hL.prob.1
  have hfam : L.S.Fam Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_ge.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.prob.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.lP - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.prob.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hZ).1 L.S (fun _ => hz) P hP
    unfold HatAt at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.IsRep Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact isRep_mono _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [h_nonneg hL]
  have off : Off (mvF 1 (app id Z)) Z L.π := by
    change JetTheory.pr (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [JetTheory.pr] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.U_ge.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos fy hD hrep hfam
    (fun α => hZ.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.prob.2.2.2.2.1) hsum
  refine ⟨y', hy', isRep_mono _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [mu_nonneg hL]

end LiftBasic

theorem liftBasicOf : LiftBasicOf := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => LiftBasic.integer hf hb hL z hz hB j, fun z w =>
    ⟨LiftBasic.zero hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => LiftBasic.mono hL h hD hc, fun f hf ha => LiftBasic.rows hp h f hf ha,
        fun f z' w' hf hz hw => LiftBasic.vars hm h f z' w' hf hz hw⟩⟩⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
