module

public import AbcConjecture.Foundations.Heights.RealPlace.Density

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

structure PreservesConeInner {X Y : Type*} [BoxCone X] [MetricSpace Y] [HCone Y] (ι : X → Y) : Prop where
  ip : ∀ x z, HCone.ip (ι x) (ι z) = ip x z

namespace PreservesConeInner
variable {X Y : Type*} [BoxCone X] [MetricSpace Y] [HCone Y] [Hadamard Y] {ι : X → Y} (h : PreservesConeInner ι)
include h

omit [Hadamard Y] in
theorem nrm_sq (x : X) : HCone.nrm (ι x) ^ 2 = BoxCone.ip x x := by rw [← coneInner_self, h.ip]

omit [Hadamard Y] in
theorem nrm (x : X) : HCone.nrm (ι x) = nrm x := by
  rw [← sq_eq_sq₀ (nrm_nonneg _) dist_nonneg, h.nrm_sq, BoxCone.nrm_sq]

omit [Hadamard Y] in
theorem dist (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, h.nrm_sq, h.nrm_sq, h.ip, BoxCone.dist_sq]

omit [Hadamard Y] in
theorem zero : ι 0 = 0 := nrm_eq_zero.1 (by rw [h.nrm, Heights.nrm, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, dist_sq_eq, nrm_smul, mul_pow, coneInner_smul_right, h.nrm_sq,
    h.nrm_sq, h.ip, BoxCone.cone_inner_smul_right, BoxCone.ip_smul]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : HCone.nrm (ι x ⊞₂ ι z) ^ 2 = BoxCone.ip (x ⊞ z) (x ⊞ z) := by
    rw [nrm_box_sq, h.nrm_sq, h.nrm_sq, h.ip, BoxCone.norm_box]
  refine eq_box ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [e, h.nrm_sq])) ?_
  rw [e, h.ip, h.ip, BoxCone.norm_box, BoxCone.ip_comm (x ⊞ z), BoxCone.ip_comm (x ⊞ z)]
  linarith [BoxCone.inner_add_le_box x x z, BoxCone.inner_add_le_box z x z, BoxCone.ip_comm x z]
end PreservesConeInner

namespace Setup
variable {R : Regime} {S : Setup R} {u : ℕ → ℕ} (P : S.d.RealPlace R.U u S.lam)

theorem dist_cls {x z : S.SetupConeUltralimit} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.Rep y x) (h' : S.Rep y' z)
    (sl : S.A.IsNarrowFiltrationSeq S.lam c y) (sl' : S.A.IsNarrowFiltrationSeq S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.dist_smul_cls (max c c') y y' 1 (RealPlaces.slim_mono sl (le_max_left _ _))
    (RealPlaces.slim_mono sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendsto_dist h')

theorem exists_embed : ∃ ι : S.X → Fil P.𝔏, PreservesConeInner ι ∧ (∀ x, (ι x).ctr = ι x) ∧
    ∀ (x : S.X) c y, S.Rep y x.1 → S.A.IsNarrowFiltrationSeq S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.bdd a), ∃ y c, S.Rep y x.1.1 ∧ S.A.IsNarrowFiltrationSeq S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := exists_slimPair x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have lip : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (dist_cls P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.dense_bdd.lipschitzWith_extend lip).continuous
  have val : ∀ (x : S.X) c y, S.Rep y x.1 → S.A.IsNarrowFiltrationSeq S.lam c y →
      S.dense_bdd.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := mem_iUnion_bounded_of_slim h sl'
    rw [S.dense_bdd.extend_eq lip.continuous ⟨x, mem⟩, ← dist_eq_zero, dist_cls P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine ext_slimPair (f := fun p => HCone.ip (S.dense_bdd.extend _ p.1) (S.dense_bdd.extend _ p.2))
      (g := fun p => ip p.1 p.2) (continuous_coneInner.comp (cont.prodMap cont)) BoxCone.continuous_cone_inner
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.innerClass c y y' sl sl') (h.tendsto_inner_rep_div h')
  · have mean : Continuous (Fil.mean : Fil P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, Fil.dist_sq_eq_dist_centered_sq_add P.v.mass_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.dense_bdd.extend (fun x => P.cls (r x)) x).mean = 0 := by
      refine eq_of_eq_on_slim (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.mean_cls c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [Fil.ctr, zero, neg_zero, Fil.addConst_zero]
end Setup

end AbcFoundations.Heights
