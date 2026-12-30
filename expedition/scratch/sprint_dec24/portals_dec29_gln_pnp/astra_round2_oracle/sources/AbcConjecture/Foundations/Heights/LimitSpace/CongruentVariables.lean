module

public import AbcConjecture.Foundations.Heights.LimitSpace.Locality
import AbcConjecture.Foundations.Heights.AlmostIsometry.Estimate

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

open Regime AlmostIsometry

private theorem eps_nonneg (n r : ℕ) : 0 ≤ eps n r := Real.sqrt_nonneg _

private theorem eps_mul_sq (n : ℕ) {r : ℕ} (hr : 0 < r) : (eps n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, eps, Real.sq_sqrt (by positivity)]
  field_simp

private theorem eps_le_eps' (n r : ℕ) : eps n r ≤ eps' n r := by
  have h0 := eps_nonneg n r
  have h : eps n r ≤ √(8 * eps n r + 4 * eps n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [eps']
  linarith

namespace LimData
variable {R : Regime} (W : LimData R)

private theorem z2_nonneg : 0 ≤ W.z2 := mul_nonneg R.n.cast_nonneg W.κ_pos.le

theorem almost_isometry {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {r z} (hl : W.Ladder 𝔭 𝔖 r z) {X L Y V : IntVariableSeq}
    {zX zL} (hX : R.HasSize X zX) (hL : R.HasSize L zL) (hX' : zX ∈ 𝔖) (hL' : zL ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : IntegerSeq} (hβ : R.Exp β) (hβ0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hLe : R.AlmostEqual L (β • X + (𝔭.mult ^ r) • Y)) (hb : R.Below Y fun i => Real.exp (z r i) / R.J i)
    (norms_le_uniformBound : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (zX i) ≤ Real.exp (z 0 i))
    (hV : R.HasSize V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) UniformNameMeasure) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2 + 8 * r * W.cd 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : IsoData R 𝔭 r z X L Y zX zL β := ⟨hX, hL, hY, hβ, hβ0, hLe, hb, norms_le_uniformBound⟩
  have hi' : R.NearlyIndependent V ![X, L, Y] := nInd_of_indepFun (hV.1 ()) d.loc fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2 + 8 * r * W.cd 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.z2_nonneg
    have := W.crossDefect_nonneg h𝔭 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (cancel_copies W h𝔭 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← crossDefect_eq_of_jointLaw W h𝔭 (X := X) (config_member hV d.loc hi' 0 hX) (config_member hV' d.loc hi'' 0 hX)
    (d.size_shift hV hi').1]
  exact d.step W h𝔭 hc hl hV' hi''

def Tower (R : Regime) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem Tower.mem {𝔖} {z : ℕ → ℝ} (h : Tower R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem ladder_of_tower {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P)
    {z} (hz : Tower R 𝔖 z) (hs : R.IsSize z) (r : ℕ) :
    W.Ladder (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * rung R i := by
  refine ⟨fun α _ => ⟨hz _, isSize_add_mul_towerStep hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * rung R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * rung R i) := by
    filter_upwards [tendsto_J.eventually_ge_atTop 1] with i hJ
    rw [← exp_towerStep hJ, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendsto_J.eventually_ge_atTop 1] with i hi hPi hJ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.prime_and_bounds_of_mem_window hPi hJ).2.2.2
  calc R.J i * ((LimitPlaceIndex.fin P).mult i : ℝ) = R.J i * P i := by simp [LimitPlaceIndex.mult]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJ two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

private theorem far_above (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * rung R i) := by
  filter_upwards [tendsto_J.eventually_ge_atTop 1] with i hJ
  rw [Real.exp_add, Real.exp_nat_mul, exp_towerStep hJ, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (one_le_step hJ) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJ two_ne_zero, one_le_P₀ hJ]

theorem dist_nu_of_congr {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P) {z}
    (hz : Tower R 𝔖 z) {X X₂ : IntVariableSeq} (h : R.HasSize X z) (h₂ : R.HasSize X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.Congr (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ eps R.n r * r * √W.z2 := by
  have hl := W.ladder_of_tower hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have lY := loc_quot Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, quot Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, lY i]
  obtain ⟨V, hV, hi⟩ := fresh l (hl.1 0 r.zero_le).2
  have norms_le_uniformBound : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * rung R i) := by
    filter_upwards [far_above (R := R) z (k := r + 1 - 0) (by omega), ShearDivision.eventually_J_pos] with i hi hJ
    linarith [mul_pos hJ (Real.exp_pos (z i))]
  have d : IsoData R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * rung R i) X X₂ (quot Q X X₂) z z 1 := by
    refine ⟨h, h₂, lY, exp_const 1, Eventually.of_forall fun _ => one_ne_zero, ?_, below_quot Q h h₂ ?_, ?_⟩
    · have e : (LimitPlaceIndex.fin P).mult ^ r = cst Q := funext fun i => by simp [LimitPlaceIndex.mult, Q]
      rw [one_smul, e]
      exact almostEq_add_smul_quot hc
    · filter_upwards [far_above (R := R) z (k := r + 1 - r) (by omega), ShearDivision.eventually_J_pos] with i hi hJ
      rw [le_div_iff₀ hJ]
      linarith
    · simpa using norms_le_uniformBound
  have h6 := W.almost_isometry (admissible_of_mem_window hP) hg.1 hl h h₂ hz.mem hz.mem lY d.exp d.ne d.form d.below d.big hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.NearlyIndependent V ![X, X₂, quot Q X X₂] := nInd_of_indepFun (hV.1 ()) l hi
  have cV : R.Config ![V, X] _ := config_member hV l hi' 0 h
  have fam : Fam R ![V + (1 : IntegerSeq) • X, V] :=
    fam_shear (.of_config (config_swap cV)) d.exp d.ne (d.size_shift hV hi').1
  rw [one_smul] at fam h6
  have clean : W.Clean (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cV (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.mem⟩) norms_le_uniformBound
  have hcd : W.cd (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (ζ_mem W fam r 0) _ (ζ_mem W fam 1 1)
  rw [hcd, mul_zero, add_zero, ← eps_mul_sq R.n hr, ← Real.sq_sqrt W.z2_nonneg, ← mul_pow] at h6
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (eps_nonneg _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 h6

private theorem dist_nu_of_congr_step {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P) {x y}
    (hx : Tower R 𝔖 x) (hy : Tower R 𝔖 y) {X X' Y : IntVariableSeq} (h : R.Config ![X, Y] ![x, y])
    (h' : R.Config ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.Congr (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * eps R.n r + 4 * eps R.n r ^ 2) * r * √W.z2 := by
  have fam := Fam.of_config h
  have p : ip (W.ζ r X) (W.ζ r Y) = 0 := inner_zeta_eq_zero_of_ne W fam zero_ne_one r r
  have p' : ip (W.ζ r X') (W.ζ r Y) = 0 := inner_zeta_eq_zero_of_ne W (.of_config h') zero_ne_one r r
  have hcd : W.cd (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.mem, hy.mem⟩) _ (ζ_mem W fam r 0) _ (ζ_mem W fam r 1)
  have h4 := dist_nu_box_sq_of_le W (admissible_of_mem_window hP) (p.trans p'.symm).le (W.dist_nu_of_congr hP hg hx (h.hasSize 0) (h'.hasSize 0) hr hc)
  rw [hcd, show nrm (W.ζ r Y) = _ from W.nrm_ζ (h.hasSize 1) r, NNReal.coe_natCast] at h4
  have h0 := eps_nonneg R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem dist_nu_of_congr_pair {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P) {x y}
    (hx : Tower R 𝔖 x) (hy : Tower R 𝔖 y) {X Y X₂ Y₂ : IntVariableSeq} (h : R.Config ![X, Y] ![x, y])
    (h₂ : R.Config ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.Congr (fun i => P i ^ r) X X₂)
    (hY : R.Congr (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ eps' R.n r * r * √W.z2 := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := exists_congr_copy h h₂ _ (mul_pow_le_exp hP (h.2.1 0) r) hX
  have s₁ := W.dist_nu_of_congr_step hP hg hx hy h c₁ hr e₁
  have s₂ := W.dist_nu_of_congr_step hP hg hy hx (config_swap c₁) (config_swap c₂) hr hY
  have s₃ := W.dist_nu_of_congr_step hP hg hx hy c₂ h₂ hr e₂
  rw [BoxCone.box_comm (W.ζ r Y), BoxCone.box_comm (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [eps']
  ring

theorem dist_nu_of_congr_block {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, Tower R 𝔖 (z α) ∧ 0 < R.sz (z α))
    {Z Z₂ : σ → IntVariableSeq} (h : R.Config Z z) (h₂ : R.Config Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.Congr (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ eps' R.n r * r * √W.z2 := by
  have scale : ∀ {Z : σ → IntVariableSeq}, Fam R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun hZ => by
    rw [← W.K_smul hZ]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have fam := Fam.of_config h
  have fam₂ := Fam.of_config h₂
  rw [scale fam, scale fam₂]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((eps_nonneg _ _).trans (eps_le_eps' _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.K_reindex fam e, ← W.K_reindex fam₂ e]
    refine (W.dist_nu_of_congr hP hg (hz (e ())).1 (h.hasSize _) (h₂.hasSize _) hr (hc _)).trans ?_
    gcongr
    exact eps_le_eps' _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.Config (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.Config (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.K_reindex fam e, ← W.K_reindex fam₂ e]
    rw [pair, pair] at c c₂
    rw [pair, pair, K_top_pair W (.of_config c), K_top_pair W (.of_config c₂)]
    exact W.dist_nu_of_congr_pair hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end LimData
theorem tendsto_eps' (n : ℕ) : Tendsto (eps' n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (eps n) atTop (𝓝 0) := by
    unfold eps
    simpa using inner.sqrt
  unfold eps'
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end AbcFoundations.Heights
