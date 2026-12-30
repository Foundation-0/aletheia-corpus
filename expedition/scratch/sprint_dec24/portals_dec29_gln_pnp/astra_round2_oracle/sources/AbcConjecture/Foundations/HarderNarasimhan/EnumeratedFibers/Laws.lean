module

public import AbcConjecture.Foundations.HarderNarasimhan.EnumeratedFibers.FrobeniusLevels
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.EnumeratedFibers
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => Lev.frob K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → FiberFiltration M) (s : OnePoint K)

theorem eInf_int {R : ℕ} (h : ∀ v, IsIntegerLabel (y v) R) : eInf p nd y s = eFin nd y R s := by
  have Q0 : (Λ).Q 0 = 1 := by rw [Q_frob, pow_zero]
  rw [eInf_grid (p := p) (f := 0) (R := R) nd s (by simpa [Grid, Q0] using h), nf, Q0, inv_one, one_smul,
    Lev.root_zero]
  exact eFin_emb _ _ _ _ (.refl _) (fun v => Lev.root_zero _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem eInf_emb {nd' : Fin k' ↪ OnePoint K} {y' : Fin k' → FiberFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, nd' (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : eInf p nd' y' s = eInf p nd y s := by
  have level : eLev Λ nd' y' s = eLev Λ nd y s := funext fun f => congrArg _ <|
    eFin_emb _ _ _ _ e (fun v => congrArg ((Λ).root f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, HCone.smul_zero]
  rw [eInf, level, eInf]

theorem eInf_pos (u : FiberFiltration M) : ∑ v, ip (y v) u ≤ ip (eInf p nd y s) u := by
  have cont : Continuous fun x : FiberFiltration M => ip x u := continuous_coneInner.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendsto_label₂ p (y v)))
    ((cont.tendsto _).comp (tendsto_eLev p nd y s)) fun f => ?_
  simp only [Function.comp_apply, lab, eLev, nf, coneInner_smul_left, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (eFin_pos ..) (by positivity)

theorem eInf_mean : (eInf p nd y s).mean = ∑ v, (y v).mean := by
  refine tendsto_nhds_unique ((Fil.continuous_mean.tendsto _).comp (tendsto_eLev p nd y s))
    ((tendsto_finsetSum _ fun v _ => (Fil.continuous_mean.tendsto _).comp (tendsto_label₂ p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, lab, eLev, nf, Fil.mean_smul, eFin_mean, Finset.mul_sum]

theorem eInf_law (s' : OnePoint K) : (eInf p nd y s).law = (eInf p nd y s').law :=
  Fil.law_eq_of_tendsto (tendsto_eLev p nd y s) (tendsto_eLev p nd y s') fun f a => by
    simp only [eLev, nf, Fil.smul_step (inv_ne_zero (Q_ne Λ f))]
    exact val_eFin_step ..

theorem eInf_mono (h : ∀ v, y v ≤ y' v) : eInf p nd y s ≤ eInf p nd y' s :=
  Fil.isClosed_le.mem_of_tendsto ((tendsto_eLev p nd y s).prodMk_nhds (tendsto_eLev p nd y' s))
    (.of_forall fun _ => Fil.smul_le_smul_of_le _ (eFin_mono _ _ _ _ _ fun v => Fil.smul_le_smul_of_le _ (h v)))

theorem eInf_addConst_grid {f R : ℕ} {w : Fin k → FiberFiltration M} (h : Grid Λ f w R) (q : Fin k → ℤ) :
    eInf p nd (fun v => (w v).addConst (q v / (Λ).Q f)) s = (eInf p nd w s).addConst (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Q_ne Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).addConst (q v / (Λ).Q f) = ((Λ).Q f • w v).addConst (q v) := fun v => by
    rw [Fil.smul_addConst_of_ne (Q_ne Λ f), mul_div_cancel₀ _ ne]
  have grid : Grid Λ f (fun v => (w v).addConst (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).addConst (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [eInf_grid nd s grid, eInf_grid nd s h, nf, nf, eFin_addConst _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(grid v).intPart, (h v).intPart, scale], Fil.smul_addConst_of_ne (inv_ne_zero (Q_ne Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem tendsto_floor_mul_div (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem eInf_addConst (c : Fin k → ℝ) :
    eInf p nd (fun v => (y v).addConst (c v)) s = (eInf p nd y s).addConst (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (tendsto_floor_mul_div (c v)).comp (tendsto_Q p)
  refine tendsto_nhds_unique
    (tendsto_eInf p nd s fun v => Fil.tendsto_addConst (tendsto_label₂ p (y v)) (lim v))
    ((Fil.tendsto_addConst (tendsto_eInf p nd s fun v => tendsto_label₂ p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (eInf_addConst_grid p nd s (grid_label Λ f y) _).symm

theorem eInf_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → FiberFiltration M) : eInf p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (tendsto_eLev p nd y s) (((continuous_box.tendsto (y 0, y 1)).comp
    ((tendsto_label₂ p (y 0)).prodMk_nhds (tendsto_label₂ p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, lab, eLev, nf, eFin_two, smul_box]

theorem eInf_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → FiberFiltration M) : eInf p nd y s = y 0 :=
  tendsto_nhds_unique (tendsto_eLev p nd y s) ((tendsto_label₂ p (y 0)).congr fun f => by
    simp only [lab, eLev, nf, eFin_one])

theorem eInf_nil (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → FiberFiltration M) : eInf p nd y s = 0 := by
  rw [eInf_int p nd y s (R := 0) (fun v => v.elim0), eFin_nil]

theorem eInf_frob_grid {f R : ℕ} {w : Fin k → FiberFiltration M} (h : Grid Λ f w R) (e : ℕ) :
    eInf p (nd.trans (frobeniusRootEmbedding Λ e)) (fun v => (Λ).Q e • w v) ((Λ).root e s) = (Λ).Q e • eInf p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, Q_add]
  have grid : Grid Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [eInf_grid _ _ grid, eInf_grid nd s h, ← nf_lift nd s h e, nf, nf, Q_add, mul_inv, mul_smul, Q_smul_inv,
    ← root_add]
  exact congrArg _ (eFin_emb _ _ _ _ (.refl _) (fun v => (root_add Λ f e _).symm)
    (fun v => (scale v).trans (by rw [Q_add])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem eInf_frob (e : ℕ) :
    eInf p (nd.trans (frobeniusRootEmbedding Λ e)) (fun v => (Λ).Q e • y v) ((Λ).root e s) = (Λ).Q e • eInf p nd y s := by
  have cont : Continuous fun x : FiberFiltration M => (Λ).Q e • x :=
    HCone.continuous_smul.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendsto_eInf p _ _ fun v => (cont.tendsto _).comp (tendsto_label₂ p (y v)))
    (((cont.tendsto _).comp (tendsto_eInf p nd s fun v => tendsto_label₂ p (y v))).congr fun f =>
      (eInf_frob_grid p nd s (grid_label Λ f y) e).symm)

omit [Infinite K] in
theorem root_eq_map (f : ℕ) : (Λ).root f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [Lev.root, RingHom.coe_pow]
  rfl

theorem eInf_mobius [DecidableEq K] (γ : GL (Fin 2) K) {nd' : Fin k ↪ OnePoint K} (h : ∀ v, nd' v = γ • nd v) :
    eInf p nd' y (γ • s) = eInf p nd y s := by
  have level : eLev Λ nd' y (γ • s) = eLev Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).root f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).root f t := fun t => by
      rw [root_eq_map, OnePoint.map_smul]
    rw [eLev, eLev, nf, nf, root, eFin_mobius (nd.trans (frobeniusRootEmbedding Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).root f) (h v)).trans (root _)]
  rw [eInf, level, eInf]

theorem eInf_hom {M' : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom M'.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A) :
    eInf p nd (fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (y v)) s = FiniteLengthSystem.mapFiltration₂ φ hφ (eInf p nd y s) := by
  refine tendsto_nhds_unique (tendsto_eLev p nd _ s)
    ((((FiniteLengthSystem.isometry_mapFiltration₂ φ hφ).continuous.tendsto _).comp (tendsto_eLev p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, eLev, nf, FiniteLengthSystem.mapFiltration_smul₂, ← eFin_hom]

end AbcFoundations.JetTheory.EnumeratedFibers
