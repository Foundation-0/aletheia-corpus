module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedCuts.FiltrationFunctions
public import AbcConjecture.Foundations.HarderNarasimhan.IntegerGradings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedCuts
open HCone Hadamard
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K} (c : HarderNarasimhan.Cells M)

theorem keeps_in (x : M.F) : Fil.Keeps c.z c.z' (c.degen.fil x) := fun _ => c.keeps_grSub _
theorem in_eq {x : M.F} (h : Fil.Keeps c.z c.z' x) : c.degen.fil x = x :=
  Fil.ext (funext fun a => c.grSub_eq (h a))

theorem keeps_box_smul {x : M.F} {B : ℝ} (hx : Fil.Within x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    Fil.Keeps c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := box_step_between hx (Λ • c.z) s
  rw [Fil.smul_step h₀] at low high
  refine keepsSub_of_comparable c.opp fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem in_box_smul {x : M.F} {B : ℝ} (hx : Fil.Within x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.degen.fil x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.degen.fil (Λ • c.z) = Λ • c.z := by rw [c.degen.fil_smul, in_eq c c.opp.keeps_left]
  rw [← in_eq c (keeps_box_smul c hx h₀ hΛ), c.degen.fil_box, fix]
  rw [fix, coneInner_smul_right, coneInner_smul_right, c.inner_degeneration]

theorem degen_in_of_within (d : FiniteLengthSystem.Degen M N) (hd : Fil.Opp (d.fil c.z) (d.fil c.z')) {x : M.F} {B : ℝ≥0}
    (hx : Fil.Within x B) (hip : ip (d.fil x) (d.fil c.z) = ip x c.z)
    (hk : Fil.Keeps (d.fil c.z) (d.fil c.z') (d.fil x)) : d.fil (c.degen.fil x) = d.fil x := by
  obtain ⟨kept, hip', -⟩ := degen_keeps d hd (keeps_in c x)
  have box : ∀ (Λ : ℝ≥0) {y}, ip (d.fil y) (d.fil c.z) = ip y c.z →
      d.fil (y ⊞₂ Λ • c.z) = d.fil y ⊞₂ Λ • d.fil c.z := fun Λ y hy => by
    rw [d.fil_box, d.fil_smul]
    rw [d.fil_smul, coneInner_smul_right, coneInner_smul_right, hy]
  refine (hd.smul (2 * B + 1)).cancel (hd.smul_keeps kept _) (hd.smul_keeps hk _) ?_
  rw [← box _ hip, ← box _ hip', in_box_smul c hx (by positivity) (by push_cast; linarith)]

theorem degen_in (d : FiniteLengthSystem.Degen M N) (hd : Fil.Opp (d.fil c.z) (d.fil c.z')) {x : M.F}
    (hip : ip (d.fil x) (d.fil c.z) ≤ ip x c.z) (hk : Fil.Keeps (d.fil c.z) (d.fil c.z') (d.fil x)) :
    d.fil (c.degen.fil x) = d.fil x := by
  have clip : ∀ A : ℝ≥0, d.fil (c.degen.fil (x.clip A)) = d.fil (x.clip A) := fun A => by
    refine degen_in_of_within c d hd (Fil.within_clip_self x A) ?_ (((stepsOf_clip_self A x).degen d).keeps hd hk)
    rw [coneInner_comm, coneInner_comm (x.clip A)]
    exact (stepsOf_clip_self A x).inner_degen_eq_of_inner_le d (by rwa [coneInner_comm, coneInner_comm c.z])
  have lim := Fil.tendsto_clip x
  exact tendsto_nhds_unique ((((d.fil_lip.continuous.comp c.degen.fil_lip.continuous).tendsto x).comp lim).congr clip)
    ((d.fil_lip.continuous.tendsto x).comp lim)

theorem degen_gr_equivariant {G : Type} [Group G] (a : Act G M) (g : G) (h : a.fil g c.z = c.z) (h' : a.fil g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.degen.gr ι ((a.hom g).app ι S) = (a.hom g).app ι (c.degen.gr ι S) := by
  have sum : ∀ {y : M.F}, a.fil g y = y → ∀ t,
      (a.hom g).app ι (HarderNarasimhan.directSumSub fun _ => y.step t) = HarderNarasimhan.directSumSub fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toAct.orderIso g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).app_comap _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toAct.orderIso g ι) _).symm
  rw [PP.Act.orderIso_apply, (a.hom g).app_inf, (a.hom g).app_sup, (a.hom g).app_inf, sum h, sum h, sum h']

structure IsCells (b b' : M.F) (k : ℕ) (c : HarderNarasimhan.Cells M) : Prop where
  z : c.z = HarderNarasimhan.intPart (k * k) ((k : ℝ≥0) • b)
  keeps : ∀ x, Fil.Keeps b b' x → Fil.Keeps c.z c.z' x

theorem exists_isCells {b b' : M.F} (h : Fil.Opp b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, IsCells b b' k c := by
  obtain ⟨c, -, hz, keeps⟩ := HarderNarasimhan.exists_cells h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, Fil.addConst_zero] at hz
  exact ⟨c, hz, fun x hx a => keeps _ (hx a)⟩

theorem degen_intPart (d : FiniteLengthSystem.Degen M N) (R : ℕ) (x : M.F) : d.fil (HarderNarasimhan.intPart R x) = HarderNarasimhan.intPart R (d.fil x) :=
  congrArg (Fil.round 1 0 one_pos) (Fil.mapVal_clip_comm _ _ _ R x)

namespace IsCells
variable {c} {b b' : M.F} {k : ℕ} (hc : IsCells b b' k c) (h : Fil.Opp b b') (hk : k ≠ 0)
include hc hk

theorem stepsOf : StepsOf c.z b := fun a => by
  rw [hc.z, HarderNarasimhan.intPart, Fil.round_step, Fil.step_clip_eq_ite, Fil.smul_step (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem dist_le : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.mass / k + dist b (b.clip k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.clip k) ≤ √M.mass / k := by
    have := Fil.dist_round (θ := 0) one_pos ((k : ℝ≥0) • b.clip k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.clip k)]
    rw [HCone.dist_smul, hc.z, HarderNarasimhan.intPart, Nat.cast_mul, clip_smul_eq_smul_clip hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.clip k)]

omit hk in
include h in
theorem kept : Fil.Keeps b b' c.z ∧ Fil.Keeps b b' c.z' :=
  keeps_symm h c.opp (hc.keeps b h.keeps_left) (hc.keeps b' h.keeps_right)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_opp h (c.opp.smul _) (h.keeps_smul (hc.kept h).2 _) (c.opp.smul_keeps (hc.keeps b h.keeps_left) _)

theorem degen (d : FiniteLengthSystem.Degen M N) (hd : Fil.Opp (d.fil b) (d.fil b')) :
    ∃ e, IsCells (d.fil b) (d.fil b') k e ∧ e.z = d.fil c.z ∧ e.z' = d.fil c.z' := by
  obtain ⟨e, he⟩ := exists_isCells hd hk
  have hz : e.z = d.fil c.z := by rw [he.z, hc.z, degen_intPart, d.fil_smul]
  obtain ⟨kept, hip, -⟩ := degen_keeps d hd (hc.kept (opp_of_degen d hd)).2
  have opp : Fil.Opp (d.fil c.z') (d.fil c.z) :=
    opp_degen d c.opp.symm ((hc.stepsOf hk).inner_degen_eq_of_inner_le d hip.le).le
  exact ⟨e, he, hz, (opp_unique e.opp (hz ▸ opp.symm) (he.keeps _ kept)).symm⟩

theorem degen_in (d : FiniteLengthSystem.Degen M N) (hd : Fil.Opp (d.fil b) (d.fil b')) {x : M.F}
    (hip : ip (d.fil x) (d.fil b) ≤ ip x b) (hx : Fil.Keeps (d.fil b) (d.fil b') (d.fil x)) :
    d.fil (c.degen.fil x) = d.fil x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.degen hk d hd
  exact GradedCuts.degen_in c d (hz ▸ hz' ▸ e.opp) ((hc.stepsOf hk).inner_degen_eq_of_inner_le d hip).le (hz ▸ hz' ▸ he.keeps _ hx)

omit hk in
include h in
theorem fixed {G : Type} [Group G] (a : Act G M) (g : G) (hb : a.fil g b = b) (hb' : a.fil g b' = b') :
    a.fil g c.z = c.z ∧ a.fil g c.z' = c.z' := by
  have hz : a.fil g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (Fil.round 1 0 one_pos) ((mapFiltration_clip₂ _ _ _ _).trans (congrArg _ (mapFiltration_smul₃ _ _ _ _)))
  have opp : Fil.Opp (a.fil g c.z) (a.fil g c.z') := (opp_mapFiltration_iff _ _).2 c.opp
  have kept : Fil.Keeps (a.fil g b) (a.fil g b') (a.fil g c.z') := (keeps_mapFiltration_iff _ _).2 (hc.kept h).2
  rw [hz] at opp
  rw [hb, hb'] at kept
  exact ⟨hz, opp_unique c.opp opp (hc.keeps _ kept)⟩
end IsCells

end AbcFoundations.JetTheory.GradedCuts
