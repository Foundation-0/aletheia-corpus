module

public import AbcConjecture.Foundations.JetTheory.HyperplanePoints

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedPoints
open HCone Hadamard Module
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

theorem Ad_mono {d d' : ℕ} (h : d ≤ d') : SubspaceAtIndex p d ≤ SubspaceAtIndex p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem mem_Ad {d : ℕ} {v : Vec p} : v ∈ SubspaceAtIndex p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem e_mem_Ad {i d : ℕ} (h : i < d) : e p i ∈ SubspaceAtIndex p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem eventually_mem_Ad (v : Vec p) : ∀ᶠ d in atTop, v ∈ SubspaceAtIndex p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => mem_Ad.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance finite_Ad (d : ℕ) : Module.Finite (ZMod p) (SubspaceAtIndex p d) := by
  rw [SubspaceAtIndex, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem sup_ker_eq {d : ℕ} {Bs : Submodule (ZMod p) (Vec p)} (hB : Bs ≤ SubspaceAtIndex p d) {φ : Form p} {v : Vec p}
    (hv : v ∈ Bs) (hφ : φ v ≠ 0) : Bs ⊔ LinearMap.ker φ ⊓ SubspaceAtIndex p d = SubspaceAtIndex p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ Bs := Bs.smul_mem _ hv
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def auxiliarySquare (Bs Bs' : Submodule (ZMod p) (Vec p)) : ℝ :=
  (finrank (ZMod p) Bs + finrank (ZMod p) Bs' - 2 * finrank (ZMod p) (Bs ⊓ Bs' : Submodule (ZMod p) (Vec p))) *
    Real.log p

abbrev IsStageFixed (j d : ℕ) (u : W.M.F) : Prop := Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) u
theorem IsStageFixed.mono {d d' : ℕ} {u : W.M.F} (h : IsStageFixed j d u) (hd : d ≤ d') : IsStageFixed j d' u :=
  Fix.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem IsStageFixed.box {d : ℕ} {u u' : W.M.F} (h : IsStageFixed j d u) (h' : IsStageFixed j d u') : IsStageFixed j d (u ⊞₂ u') :=
  (cone_fix _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem indep_name (d : ℕ) : Indep (fE (eA d : AA p j)) (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) := by
  refine indep_of_disjoint (I := {nm (p ^ (j + 1)) (ιE d)}) (I' := nms (p ^ (j + 1)) ιE d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [fE, eA, form_single, coord]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (ιE.injective (congrArg Prod.snd e))
theorem reduceVecModP_eA_ne (d : ℕ) : reduceVecModP (eA d : AA p j) ≠ 0 := fun e =>
  (isUnit_iff_digit_zero_ne_zero (p := p) (n := j) 1).1 isUnit_one (by simpa [reduceVecModP] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
  {Bs Bs' : Submodule (ZMod p) (Vec p)} {d₀ d : ℕ}
include h hG
theorem isStageFixed_subspacePoint (hB : Bs ≤ SubspaceAtIndex p d) : IsStageFixed j d (zB G Bs d) := (subspacePoint_inN_fix_inner_nonneg h hG hB).2.1
private theorem G_name (d : ℕ) : InInvariantPolarCone (G.up (j + 1) (fE (eA d))) ∧ Fix (fE (eA d : AA p j)) (G.up (j + 1) (fE (eA d))) :=
  have isNormalPoint₂ := (hG.read_up h j.le_succ).1
  ⟨isNormalPoint₂.inN _ (uniform_of_reduceVecModP_ne_zero (reduceVecModP_eA_ne d)), isNormalPoint₂.eqv.fix (uniform_of_reduceVecModP_ne_zero (reduceVecModP_eA_ne d))⟩

theorem inner_zB_eq_of_stage_le (hB : Bs ≤ SubspaceAtIndex p d₀) {u : W.M.F} (hu : IsStageFixed j d₀ u) (hd : d₀ ≤ d) :
    ip (zB G Bs d) u = ip (zB G Bs d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (Ad_mono hd)
    have hN := G_name h hG d
    have := (N_prod_var (indep_name d) hN.1 (x' := 0) (fun q _ => (coneInner_zero_left q).le) (by simpa using hN.1) hN.2
      (cone_fix _).1.zero (isStageFixed_subspacePoint h hG hB') (hu.mono hd)).2.1
    rw [subspacePoint_succ h hG hB', box_comm, ← ih]
    simpa using this

theorem box_far (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) {u u' : W.M.F} (hu : IsStageFixed j d₀ u) (hu' : IsStageFixed j d₀ u')
    (e : zB G Bs d₀ ⊞₂ u = zB G Bs' d₀ ⊞₂ u') (hd : d₀ ≤ d) : zB G Bs d ⊞₂ u = zB G Bs' d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := G_name h hG d
    have step : ∀ {Bs : Submodule (ZMod p) (Vec p)} {u : W.M.F}, Bs ≤ SubspaceAtIndex p d₀ → IsStageFixed j d₀ u →
        zB G Bs (d + 1) ⊞₂ u = G.up (j + 1) (fE (eA d)) ⊞₂ (zB G Bs d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (Ad_mono hd)
      rw [subspacePoint_succ h hG hB, (N_cancel_var (indep_name d) hN.1 hN.2 (isStageFixed_subspacePoint h hG hB) (hu.mono hd)).2,
        box_comm (zB G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem dist_subspacePoint (hB : Bs ≤ SubspaceAtIndex p d) (hB' : Bs' ≤ SubspaceAtIndex p d) : dist (zB G Bs d) (zB G Bs' d) = √(auxiliarySquare Bs Bs') := by
  rw [← Real.sqrt_sq (dist_nonneg (x := zB G Bs d)), dist_sq_eq, ← coneInner_self, ← coneInner_self, (inner_subspacePoint_and_box_sup_inf h hG hB hB).1,
    (inner_subspacePoint_and_box_sup_inf h hG hB' hB').1, (inner_subspacePoint_and_box_sup_inf h hG hB hB').1, inf_idem, inf_idem, auxiliarySquare]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem subspaceDistSq_nonneg (hB : Bs ≤ SubspaceAtIndex p d) (hB' : Bs' ≤ SubspaceAtIndex p d) : 0 ≤ auxiliarySquare Bs Bs' := by
  have : Module.Finite (ZMod p) Bs := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) Bs' := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (Bs ⊓ Bs' : Submodule (ZMod p) (Vec p)) : ℝ) ≤ finrank (ZMod p) Bs :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (Bs ⊓ Bs' : Submodule (ZMod p) (Vec p)) : ℝ) ≤ finrank (ZMod p) Bs' :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem inner_frameSum_subspacePoint (hB : Bs ≤ SubspaceAtIndex p d₀) (hd : d₀ ≤ d) : ip (StandardFrameSum G d) (zB G Bs d₀) = d₀ * (j * wd η) := by
  rw [← subspacePoint_bot h hG, inner_zB_eq_of_stage_le h hG bot_le (isStageFixed_subspacePoint h hG hB) hd, (inner_subspacePoint_and_box_sup_inf h hG bot_le hB).1]
  simp
theorem inner_Vd_zB_box (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (hd : d₀ ≤ d) :
    ip (StandardFrameSum G d) (zB G Bs d₀ ⊞₂ zB G Bs' d₀) = ip (StandardFrameSum G d) (zB G Bs d₀) + ip (StandardFrameSum G d) (zB G Bs' d₀) := by
  rw [inner_frameSum_subspacePoint h hG hB hd, inner_frameSum_subspacePoint h hG hB' hd, ← subspacePoint_bot h hG,
    inner_zB_eq_of_stage_le h hG bot_le ((isStageFixed_subspacePoint h hG hB).box (isStageFixed_subspacePoint h hG hB')) hd, subspacePoint_bot h hG, inner_Vd_subspacePoint_box h hG hB hB',
    inner_frameSum_subspacePoint h hG hB le_rfl, inner_frameSum_subspacePoint h hG hB' le_rfl]
theorem box_two_stages (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (dis : Bs ⊓ Bs' = ⊥) (hd : d₀ ≤ d) :
    zB G Bs d ⊞₂ zB G Bs' d₀ = zB G (Bs ⊔ Bs') d₀ ⊞₂ StandardFrameSum G d ∧
    ip (StandardFrameSum G d) (zB G Bs d ⊞₂ zB G Bs' d₀) = ip (StandardFrameSum G d) (zB G Bs d) + ip (StandardFrameSum G d) (zB G Bs' d₀) := by
  have hS := sup_le hB hB'
  have e : zB G Bs d ⊞₂ zB G Bs' d₀ = StandardFrameSum G d ⊞₂ zB G (Bs ⊔ Bs') d₀ := by
    rw [← subspacePoint_bot h hG]
    exact box_far h hG hB bot_le (isStageFixed_subspacePoint h hG hB') (isStageFixed_subspacePoint h hG hS)
      (by rw [(inner_subspacePoint_and_box_sup_inf h hG hB hB').2, dis, box_comm]) hd
  have self : ∀ x w : W.M.F, ip x (x ⊞₂ w) = ip x x + ip x w := fun x w => by
    rw [ip, dist_box_self, nrm_box_sq, coneInner_self]; ring
  refine ⟨e.trans (box_comm _ _), ?_⟩
  rw [e, self, inner_frameSum_subspacePoint h hG hS hd, inner_frameSum_subspacePoint h hG hB' hd, inner_frameSum_subspacePoint h hG (hB.trans (Ad_mono hd)) le_rfl]
  nth_rw 2 [← subspacePoint_bot h hG]
  rw [inner_frameSum_subspacePoint h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem one_in (d : ℕ) : FinitaryGLRing.MemFiniteLevel (1 : FinitaryGLZModPow p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem opp_f (d₀ : ℕ) : OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀ ⊞₂ SubspacePointAtIndex G d₀ = 0 :=
  (box_comm _ _).trans (Vf_keeps_oppositeSubspacePoint h hG (one_in d₀)).1
theorem keeps_f (hB : Bs ≤ SubspaceAtIndex p d₀) (hd : d₀ ≤ d) :
    Fil.Keeps (SubspacePointAtIndex G d₀) (OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) (zB G Bs d) := (Vf_keeps_oppositeSubspacePoint h hG (one_in d₀)).2.2.2.1 Bs d hB hd
theorem par_f (hB : Bs ≤ SubspaceAtIndex p d₀) (hd : d₀ ≤ d) : HCone.Par (OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) (SubspacePointAtIndex G d₀) (zB G Bs d) :=
  HCone.Par.symm (((Vf_keeps_oppositeSubspacePoint h hG (one_in d₀)).1.keeps_iff _).1 (keeps_f h hG hB hd))
theorem inner_zB_box_opposite (hB : Bs ≤ SubspaceAtIndex p d₀) (hB' : Bs' ≤ SubspaceAtIndex p d₀) (hd : d₀ ≤ d) :
    ip (zB G Bs d) (zB G Bs' d₀ ⊞₂ OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) =
      ip (zB G Bs d) (zB G Bs' d₀) + ip (zB G Bs d) (OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) :=
  HCone.Par.inner_box_of_parallel (opp_f h hG d₀) (par_f h hG hB' le_rfl) (par_f h hG hB hd)
theorem inner_zB_box_opposite_eq_zero_of_le (hB : Bs ≤ Bs') (hB' : Bs' ≤ SubspaceAtIndex p d₀) (hd : d₀ ≤ d) :
    ip (zB G Bs d) (zB G Bs' d₀ ⊞₂ OppositeSubspacePoint D η l (1 : FinitaryGLZModPow p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := par_f h hG hA hd
  rw [SubspacePointAtIndex, inner_zB_eq_of_stage_le h hG hA (isStageFixed_subspacePoint h hG le_rfl) hd, (inner_subspacePoint_and_box_sup_inf h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [inner_zB_box_opposite h hG hA hB' hd, inner_zB_eq_of_stage_le h hG hA (isStageFixed_subspacePoint h hG hB') hd, (inner_subspacePoint_and_box_sup_inf h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end AbcFoundations.JetTheory.GradedPoints
