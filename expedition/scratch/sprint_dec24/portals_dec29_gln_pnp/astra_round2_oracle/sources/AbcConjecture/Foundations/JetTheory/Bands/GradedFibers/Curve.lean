module

public import AbcConjecture.Foundations.JetTheory.Bands.FiniteLevelFibers.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K}
namespace FinFib

section Nodes
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem card_nodes : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem sum_nodes_const (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, card_nodes, nsmul_eq_mul]; push_cast; rfl
theorem onRat_rat (z : OnePoint (ZMod p) → M.F) (s) : onRat p z (rat (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (rat p).injective s)
theorem sum_rationalNodes {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ allRationalNodes p K, F v = ∑ s, F (rat p s) := Finset.sum_map _ _ _
theorem forall_mem_rationalNodes {P : OnePoint K → Prop} (h : ∀ s, P (rat p s)) : ∀ v ∈ allRationalNodes p K, P v := fun v hv => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
  exact h s
theorem rat_zero : rat p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [rat]
theorem rat_infty : rat p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem rat_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    rat (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • rat (K := K) p s := OnePoint.map_smul _ γ s
end Nodes

variable (z z' : OnePoint (ZMod p) → M.F)
theorem cAll_eq : cAll z = hC p (allRationalNodes p K) (onRat p z) := rfl
theorem cAll_fib (t : OnePoint K) : (cAll z).fib t = hAll z t := hC_fib ..
theorem isHarderNarasimhan_rationalNodeCurve : CurveFiltration.IsHarderNarasimhan₂ (allRationalNodes p K) (onRat p z) (cAll z) := isHarderNarasimhan_strongCurve ..
theorem nrm_cAll : nrm (cAll z) = sR z := nrm_hC ..
theorem Deg_onRat (ξ : StrongCurve₂ p M) :
    CurveFiltration.Deg (allRationalNodes p K) (onRat p z) ξ = ∑ s, CurveFiltration.con (rat p s) (z s) ξ - ξ.dg := by
  simp only [CurveFiltration.Deg, sum_rationalNodes, onRat_rat]
theorem dist_cAll_le : dist (cAll z) (cAll z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_rationalNodes, onRat_rat] using (isHarderNarasimhan_rationalNodeCurve z).dist_le (isHarderNarasimhan_rationalNodeCurve z')
theorem sR_le_sum : sR z ≤ ∑ s, nrm (z s) := by
  simpa only [sum_rationalNodes, onRat_rat] using! nrm_hInf_le p (allRationalNodes p K) (onRat p z) OnePoint.infty
theorem sR_le_add_sum : sR z ≤ sR z' + ∑ s, dist (z s) (z' s) := by
  rw [← nrm_cAll, ← nrm_cAll]
  unfold nrm
  linarith [dist_cAll_le z z', dist_triangle (cAll z) (cAll z') 0]
theorem mean_hAll (t : OnePoint K) : (hAll z t).mean = ∑ s, (z s).mean := by
  simpa only [sum_rationalNodes, onRat_rat] using! hInf_mean p (allRationalNodes p K) (onRat p z) t
theorem sum_inner_le_inner_curve_const (y : M.F) : ∑ s, ip (z s) y ≤ ip (cAll z) (CurveFiltration.cst _ y) := by
  have fin : (CurveFiltration.cst (Lev.frob K p) y).HasFiniteCurveDegree := by rw [CurveFiltration.HasFiniteCurveDegree, CurveFiltration.curveDegree_const]; exact ENNReal.zero_ne_top
  simpa only [CurveFiltration.Deg_cst, sum_rationalNodes, onRat_rat, coneInner_comm (CurveFiltration.cst _ y)] using (isHarderNarasimhan_rationalNodeCurve z).le _ fin
theorem cAll_hom (φ : M.toPP.Hom N.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) :
    cAll (fun s => FiniteLengthSystem.mapFiltration₂ φ hφ (z s)) = (cAll z).hom φ hφ := hC_hom p (allRationalNodes p K) (onRat p z) φ hφ
theorem rationalCurve_mobius [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    cAll (fun s => z (γ • s)) = (cAll z).filtrationMobius (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (allRationalNodes p K).image (γ' • ·) = allRationalNodes p K := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, rat_smul γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine CurveFiltration.ext_fib _ _ fun t => ?_
  rw [CurveFiltration.mobius_fib, cAll_eq, cAll_eq, hC_fib, hC_fib, ← strongFiber_mobius p _ _ t γ', image]
  refine hInf_congr p _ _ _ _ (forall_mem_rationalNodes fun s => ?_)
  have : γ'⁻¹ • rat (K := K) p s = rat p (γ⁻¹ • s) := by rw [rat_smul, map_inv]
  rw [this, onRat_rat, onRat_rat, smul_inv_smul]
theorem cAll_keep {n n' : M.F} (hn : Fil.Opp n n') (hk : ∀ s, Fil.Keeps n n' (z s)) (t : ℝ≥0) :
    cAll (fun s => z s ⊞₂ t • n) = cAll z ⊞₂ CurveFiltration.cst _ (((p + 1) * t) • n) := by
  have := hC_keep p (allRationalNodes p K) (onRat p z) hn (forall_mem_rationalNodes fun s => by rw [onRat_rat]; exact hk s) fun _ => t
  rw [sum_rationalNodes, Finset.sum_const, Finset.card_univ, card_nodes, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem hAll_keep {n n' : M.F} (hn : Fil.Opp n n') (hk : ∀ s, Fil.Keeps n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    hAll (fun s => z s ⊞₂ t • n) v = hAll z v ⊞₂ ((p + 1) * t) • n := by
  have := hInf_keep p (allRationalNodes p K) (onRat p z) v hn (forall_mem_rationalNodes fun s => by rw [onRat_rat]; exact hk s) fun _ => t
  rw [sum_rationalNodes, Finset.sum_const, Finset.card_univ, card_nodes, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem mobius_harderNarasimhanNorm_comp_smul (γ : GL (Fin 2) (ZMod p)) : sR (fun s => z (γ • s)) = sR z := by
  classical
  have h := ((cAll z).mobius_spec (cAll z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [coneInner_self, coneInner_self, ← rationalCurve_mobius, nrm_cAll, nrm_cAll] at h
  exact (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 h
theorem sR_hom (φ : M.toPP.Hom N.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) :
    sR (fun s => FiniteLengthSystem.mapFiltration₂ φ hφ (z s)) = sR z := by
  rw [sR, ← cAll_fib, cAll_hom, CurveFiltration.hom_fib, norm_mapFiltration₂, cAll_fib, sR]

omit [Infinite K] in
theorem degen_fil_eq (c : Cells M) {y : M.F} (h : Fil.Keeps c.z c.z' y) : c.degen.fil y = y :=
  Fil.ext (funext fun t => c.grSub_eq (h t))
omit [Infinite K] in
theorem exists_cells_hom (c : Cells M) (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) :
    ∃ c' : Cells N, c'.z = FiniteLengthSystem.mapFiltration₂ φ hφ c.z ∧ c'.z' = FiniteLengthSystem.mapFiltration₂ φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (opp_mapFiltration_iff φ hφ).2 c.opp, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem degen_hom (c : Cells M) (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (c' : Cells N)
    (hz : c'.z = FiniteLengthSystem.mapFiltration₂ φ hφ c.z) (hz' : c'.z' = FiniteLengthSystem.mapFiltration₂ φ hφ c.z') (y : M.F) :
    FiniteLengthSystem.mapFiltration₂ φ hφ (c.degen.fil y) = c'.degen.fil (FiniteLengthSystem.mapFiltration₂ φ hφ y) := by
  have cst : (CurveFiltration.cst (Lev.one K) y).hom φ hφ = CurveFiltration.cst _ (FiniteLengthSystem.mapFiltration₂ φ hφ y) :=
    CurveFiltration.ext_fib _ _ fun s => by rw [CurveFiltration.hom_fib, CurveFiltration.cst_fib, CurveFiltration.cst_fib]
  rw [← CurveFiltration.gradedFiber_const (Λ := Lev.one K) 0 OnePoint.infty c, ← CurveFiltration.gradedFiber_const (Λ := Lev.one K) 0 OnePoint.infty c',
    ← cst, CurveFiltration.curveFiltrationGradedFiber_hom _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : Cells M)
theorem gradedFiber_rationalCurve_mobius (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (cAll fun s => z (γ • s)).curveFiltrationGradedFiber j (rat p u) c = (cAll z).curveFiltrationGradedFiber j (rat p (γ • u)) c := by
  classical
  rw [rationalCurve_mobius, CurveFiltration.curveFiltrationGradedFiber_mobius, rat_smul]
theorem gradedFiber_rationalCurve_hom (φ : M.toPP.Hom N.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
    (c' : Cells N) (hz : c'.z = FiniteLengthSystem.mapFiltration₂ φ hφ c.z) (hz' : c'.z' = FiniteLengthSystem.mapFiltration₂ φ hφ c.z') :
    FiniteLengthSystem.mapFiltration₂ φ hφ ((cAll z).curveFiltrationGradedFiber j s c) = (cAll fun s => FiniteLengthSystem.mapFiltration₂ φ hφ (z s)).curveFiltrationGradedFiber j s c' := by
  rw [cAll_hom, CurveFiltration.curveFiltrationGradedFiber_hom _ _ _ c φ hφ c' hz hz']
theorem law_gradedFiber_rationalCurve : ((cAll z).curveFiltrationGradedFiber j s c).law = (hAll z OnePoint.infty).law := by
  rw [CurveFiltration.gradedFiber_law, ← cAll_fib, CurveFiltration.fib_law]
theorem norm_gradedFiber_rationalCurve : nrm ((cAll z).curveFiltrationGradedFiber j s c) = sR z := by rw [CurveFiltration.norm_gradedFiber, nrm_cAll]
variable {c}
omit [Algebra (ZMod p) K] in
theorem inner_const_le_inner_gradedFiber (ξ : StrongCurve₂ p M) {y : M.F} (hy : Fil.Keeps c.z c.z' y) :
    ip ξ (CurveFiltration.cst _ y) ≤ ip (ξ.curveFiltrationGradedFiber j s c) y := by
  have := ξ.inner_le_inner_gradedFiber (CurveFiltration.cst _ y) j s c
  rwa [CurveFiltration.gradedFiber_const, degen_fil_eq c hy] at this
theorem sum_inner_le_inner_gradedFiber {y : M.F} (hy : Fil.Keeps c.z c.z' y) : ∑ s, ip (z s) y ≤ ip ((cAll z).curveFiltrationGradedFiber j s c) y :=
  (sum_inner_le_inner_curve_const z y).trans (inner_const_le_inner_gradedFiber j s _ hy)
variable {z} {n n' : M.F}
theorem inner_gradedFiber_level_eq_sum (hn : Fil.Opp n n') (hk : ∀ s, Fil.Keeps n n' (z s)) (h₁ : Fil.Keeps c.z c.z' n)
    (h₂ : Fil.Keeps c.z c.z' n') : ip ((cAll z).curveFiltrationGradedFiber j s c) n = ∑ s, ip (z s) n ∧
      ip (cAll z) (CurveFiltration.cst _ n) = ∑ s, ip (z s) n ∧ Par n n' ((cAll z).curveFiltrationGradedFiber j s c) := by
  have sum : ∑ s, ip (z s) n + ∑ s, ip (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.keeps_iff _).1 (hk s)
  have := hn.ip_add_ip_nonpos ((cAll z).curveFiltrationGradedFiber j s c)
  have := sum_inner_le_inner_curve_const z n
  have := inner_const_le_inner_gradedFiber j s (cAll z) h₁
  have := sum_inner_le_inner_gradedFiber z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Par]; linarith
theorem gradedFiber_rationalCurve_box_level (hn : Fil.Opp n n') (hk : ∀ s, Fil.Keeps n n' (z s)) (h₁ : Fil.Keeps c.z c.z' n)
    (h₂ : Fil.Keeps c.z c.z' n') (t : ℝ≥0) :
    (cAll fun s => z s ⊞₂ t • n).curveFiltrationGradedFiber j s c ⊞₂ ((p + 1) * t) • n' = (cAll z).curveFiltrationGradedFiber j s c := by
  obtain ⟨e₁, e₂, par⟩ := inner_gradedFiber_level_eq_sum j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have kept : Fil.Keeps c.z c.z' (r • n) := (c.opp.keeps_iff _).2 (Par.smul ((c.opp.keeps_iff _).1 h₁) r)
  have cst : (CurveFiltration.cst (Lev.frob K p) (r • n)).curveFiltrationGradedFiber j s c = r • n := by rw [CurveFiltration.gradedFiber_const, degen_fil_eq c kept]
  have box : CurveFiltration.curveFiltrationGradedFiber (cAll z ⊞₂ CurveFiltration.cst _ (r • n)) j s c =
      (cAll z).curveFiltrationGradedFiber j s c ⊞₂ (CurveFiltration.cst (Lev.frob K p) (r • n)).curveFiltrationGradedFiber j s c := by
    refine Fil.mapVal_box _ _ _ _ _ ?_
    change ip ((cAll z).curveFiltrationGradedFiber j s c) ((CurveFiltration.cst (Lev.frob K p) (r • n)).curveFiltrationGradedFiber j s c) = _
    rw [cst, CurveFiltration.cst_smul, coneInner_smul_right, coneInner_smul_right, e₁, e₂]
  rw [cAll_keep z hn hk, box, cst]
  exact Par.cancel (opp_smul hn r) (par.smul_left r)

end FinFib
end AbcFoundations.JetTheory
