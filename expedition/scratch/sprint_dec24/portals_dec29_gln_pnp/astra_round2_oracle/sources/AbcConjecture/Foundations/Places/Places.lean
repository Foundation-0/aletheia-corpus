module

public import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel
public import AbcConjecture.Foundations.Places.Tags
public import AbcConjecture.Foundations.Places.Residue
public import AbcConjecture.Foundations.Places.PureIndexFunction
import AbcConjecture.Foundations.Places.Place.RayIntegralFormula

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem Closed.exists_continuous_nuTilde (T : Closed) {𝔏 : Type} [RkLat 𝔏] (hm : mass 𝔏 = 1) (bar : 𝔏 →o T.toPP.Sub Unit)
    (pure : ∀ S, T.Pure (bar S)) (rk_bar : ∀ S, T.rk (bar S) = val S) :
    ∃ joinMap : Fil 𝔏 → T.toNormSys.X, Continuous joinMap ∧ ∀ y : Fil 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.pw (-β) (bar (y.step β))) (joinMap y).pt.1 :=
  Closed.PureBar.exists_lipschitz_nuTilde ⟨hm, bar, pure, rk_bar⟩

structure Place (𝔏 : Type) [RkLat 𝔏] where
  T : Closed
  mass_one : mass 𝔏 = 1
  bar : 𝔏 →o T.toPP.Sub Unit
  pure : ∀ S, T.Pure (bar S)
  rk_bar : ∀ S, T.rk (bar S) = val S
  B : Set T.toNormSys.X
  cconv : IsClosedConvexNonempty B
  joinMap : Fil 𝔏 → T.toNormSys.X
  nuTilde_mem : ∀ y, joinMap y ∈ B
  nuTilde_continuous : Continuous joinMap
  nuTilde_isLUB : ∀ y : Fil 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.pw (-β) (bar (y.step β))) (joinMap y).pt.1

namespace Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏)
def vol (n : v.T.toNormSys.X) : ℝ := v.T.toNormSys.vol n.pt.1
def nu (y : Fil 𝔏) : v.T.toNormSys.X := v.joinMap y.ctr
def b (y : Fil 𝔏) (n : v.T.toNormSys.X) : ℝ := auxiliaryFunction₃ (fun ξ : ℝ≥0 => v.nu (ξ • y)) n
def ofBar (T : Closed) (hm : mass 𝔏 = 1) (bar : 𝔏 →o T.toPP.Sub Unit)
    (pure : ∀ S, T.Pure (bar S)) (rk_bar : ∀ S, T.rk (bar S) = val S) : Place 𝔏 where
  T := T
  mass_one := hm
  bar := bar
  pure := pure
  rk_bar := rk_bar
  B := Set.univ
  cconv := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨Chain.o, trivial⟩⟩
  joinMap := (T.exists_continuous_nuTilde hm bar pure rk_bar).choose
  nuTilde_mem _ := trivial
  nuTilde_continuous := (T.exists_continuous_nuTilde hm bar pure rk_bar).choose_spec.1
  nuTilde_isLUB := (T.exists_continuous_nuTilde hm bar pure rk_bar).choose_spec.2

open Closed.PureBar
private def pre : v.T.PureBar 𝔏 := ⟨v.mass_one, v.bar, v.pure, v.rk_bar⟩
private theorem isJoin {y : Fil 𝔏} (hy : (Set.range y.step).Finite) : v.pre.IsJoin y.step (v.joinMap y).pt.1 :=
  v.nuTilde_isLUB y hy
private theorem eq_of_finite {Y : Type} [MetricSpace Y] {f g : Fil 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : Fil 𝔏, (Set.range y.step).Finite → f y = g y) (y : Fil 𝔏) : f y = g y :=
  congrFun (hf.ext_on Fil.dense_setOf_finite hg h) y

theorem bar_top : v.bar ⊤ = v.T.o := v.pre.bar_top
theorem bar_bot : v.bar ⊥ = ⊥ := v.pre.bar_bot
theorem lipschitz_nuTilde : LipschitzWith 1 v.joinMap := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : Fil 𝔏 × Fil 𝔏 | dist (v.joinMap p.1) (v.joinMap p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.nuTilde_continuous.comp continuous_fst).dist (v.nuTilde_continuous.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (Fil.dense_setOf_finite.prod Fil.dense_setOf_finite (y, y'))
  exact (v.isJoin hp.1).dist_le (v.isJoin hp.2) (Fil.stair_of_finite hp.1) (Fil.stair_of_finite hp.2)
theorem vol_nuTilde (y : Fil 𝔏) : v.vol (v.joinMap y) = y.mean :=
  eq_of_finite (Chain.continuous_vol.comp v.nuTilde_continuous) Fil.continuous_mean (fun _ hz =>
    ((v.isJoin hz).vol (Fil.stair_of_finite hz)).trans (Fil.stair_of_finite hz).mean_eq.symm) y
theorem nuTilde_addConst (y : Fil 𝔏) (c : ℝ) : (v.joinMap (y.addConst c)).pt.1 = v.T.pw (-c) (v.joinMap y).pt.1 := by
  have iso : Isometry (Chain.shift c : v.T.toNormSys.X → _) := Isometry.of_dist_eq (Chain.dist_shift_shift c)
  have e : v.joinMap (y.addConst c) = (v.joinMap y).shift c := by
    refine eq_of_finite (v.nuTilde_continuous.comp (Fil.isometry_addConst c).continuous) (iso.continuous.comp v.nuTilde_continuous)
      (fun z hz => chain_ext ?_) y
    exact ((v.isJoin (Fil.finite_addConst hz c)).unique ((v.isJoin hz).pw (Fil.stair_of_finite hz) c)).trans
      (coe_shift c _).symm
  rw [e, Chain.shift_pt, coe_shift]
theorem nu_pt (y : Fil 𝔏) : (v.nu y).pt.1 = v.T.pw y.mean (v.joinMap y).pt.1 := by
  rw [nu, Fil.ctr, nuTilde_addConst, neg_neg]
private theorem nuTilde_zero : v.joinMap 0 = Chain.o :=
  chain_ext (((v.isJoin Fil.finite_zero).unique isJoin_zero).trans coe_chain_o.symm)
theorem nu_zero : v.nu 0 = Chain.o := by rw [nu, Fil.centering_zero, nuTilde_zero]
theorem nu_mem (y : Fil 𝔏) : v.nu y ∈ v.B := v.nuTilde_mem _
theorem vol_o : v.vol Chain.o = 0 := v.T.toNormSys.vol_o Unit

private theorem dist_nuTilde_o (y : Fil 𝔏) : dist (v.joinMap y) Chain.o = nrm y :=
  eq_of_finite (v.nuTilde_continuous.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.isJoin hz).dist_o (Fil.stair_of_finite hz)) y
private theorem isRay_nuTilde (y : Fil 𝔏) : IsRay (fun ξ : ℝ≥0 => v.joinMap (ξ • y)) (nrm y) := fun s t => by
  refine le_antisymm ((v.lipschitz_nuTilde.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, isRay_smul y s t]
  · have := abs_dist_sub_le (v.joinMap (s • y)) (v.joinMap (t • y)) Chain.o
    rwa [dist_nuTilde_o, dist_nuTilde_o, nrm_smul, nrm_smul, ← sub_mul, abs_mul, abs_of_nonneg (nrm_nonneg y),
      mul_comm] at this
private theorem nu_smul (ξ : ℝ≥0) (y : Fil 𝔏) : v.nu (ξ • y) = v.joinMap (ξ • y.ctr) := by rw [nu, Fil.centering_smul]
private theorem isRay_nu (y : Fil 𝔏) : IsRay (fun ξ : ℝ≥0 => v.nu (ξ • y)) (nrm y.ctr) := by
  simp only [nu_smul]
  exact v.isRay_nuTilde y.ctr
private theorem nu_zero_smul (y : Fil 𝔏) : v.nu ((0 : ℝ≥0) • y) = Chain.o := by rw [HCone.zero_smul, nu_zero]

theorem b_eq_integral (y : Fil 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.vol n = 0) :
    v.b y n = ∫ β, v.T.bSub (v.bar (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.ctr.step).Finite := Fil.finite_addConst hy _
  rw [b, busemann_eq_integral (P := v.pre) hy' (fun ξ => ?_) (v.isRay_nu y) (v.nu_zero_smul y),
    ← integral_sub_right_eq_self (fun β => v.T.bSub (v.bar (y.step β)) n.pt.1) (-y.mean)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [bLev, show v.T.toNormSys.vol n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [nu_smul]
    exact v.isJoin (Fil.finite_smul hy' ξ)
theorem nu_ray_laws (y y' : Fil 𝔏) : dist (v.nu y) (v.nu y') ≤ dist y.ctr y'.ctr ∧ v.vol (v.nu y) = 0 ∧
    IsRay (fun ξ : ℝ≥0 => v.nu (ξ • y)) (nrm y.ctr) ∧ v.nu ((0 : ℝ≥0) • y) = Chain.o ∧
    ∀ n n', v.vol n = 0 → v.vol n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.ctr y'.ctr * dist n n' := by
  refine ⟨by simpa [nu] using v.lipschitz_nuTilde.dist_le_mul y.ctr y'.ctr, by rw [nu, vol_nuTilde, Fil.mean_centered v.mass_one],
    v.isRay_nu y, v.nu_zero_smul y, fun n n' _ _ => ?_⟩
  refine (v.isRay_nu y).abs_busemann_sub_busemann_le (v.isRay_nu y') (fun t => ?_) n n'
  refine (v.lipschitz_nuTilde.dist_le_mul _ _).trans_eq ?_
  rw [Fil.centering_smul, Fil.centering_smul, HCone.dist_smul, NNReal.coe_one, one_mul, mul_comm]
theorem b_o (y : Fil 𝔏) : v.b y Chain.o = 0 := by
  rw [← v.nu_zero_smul y]
  exact busemann_base fun ξ : ℝ≥0 => v.nu (ξ • y)
theorem b_smul (ξ : ℝ≥0) (c : ℝ) (y : Fil 𝔏) (n) : v.b ((ξ • y).addConst c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.nu (t • (ξ • y).addConst c)) = fun t : ℝ≥0 => v.nu ((t * ξ) • y) := funext fun t => by
    rw [v.nu_smul t, v.nu_smul (t * ξ), Fil.centered_addConst v.mass_one, Fil.centering_smul ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.isRay_nu y).busemann_comp_mul ξ n
theorem b_concave (y : Fil 𝔏) : GConcave (v.b y) := fun n n' t ht => by
  simp only [b]
  exact gconcave_busemann (v.isRay_nu y) n n' t ht
theorem abs_b_le (y : Fil 𝔏) (n) : |v.b y n| ≤ nrm y.ctr * dist n Chain.o := by
  have := (v.isRay_nu y).abs_busemann_sub_le n Chain.o
  rwa [show auxiliaryFunction₃ (fun ξ : ℝ≥0 => v.nu (ξ • y)) Chain.o = 0 from v.b_o y, sub_zero] at this
theorem dist_nu_o (y : Fil 𝔏) : dist (v.nu y) Chain.o = nrm y.ctr := v.dist_nuTilde_o y.ctr
theorem cconv_vol : IsClosedConvexNonempty {n ∈ v.B | v.vol n = 0} :=
  v.cconv.inter (Chain.cconv_vol ⟨Chain.o, v.vol_o⟩) ⟨v.nu 0, v.nu_mem 0, v.nu_zero ▸ v.vol_o⟩
theorem busemann_nu_bounds (y z : Fil 𝔏) : ip y.ctr z.ctr ≤ v.b y (v.nu z) ∧ ∀ n, v.vol n = 0 →
    dist n (v.nu y) ^ 2 ≤ dist n Chain.o ^ 2 + nrm y.ctr ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← busemann_smul_eq_ip₂]
    refine le_of_tendsto_of_tendsto' ((isRay_smul y.ctr).tendsto_busemannQuotient z.ctr) ((v.isRay_nu y).tendsto_busemannQuotient (v.nu z))
      fun t => ?_
    have short : dist (v.nu z) (v.nu (t • y)) ≤ dist z.ctr (t • y.ctr) := Fil.centering_smul t y ▸ (v.nu_ray_laws z (t • y)).1
    rw [busemannQuotient, busemannQuotient, (isRay_smul y.ctr).dist_base, (v.isRay_nu y).dist_base]
    gcongr
  · intro n _
    have := (v.isRay_nu y).dist_one_sq_le n
    rwa [one_smul, nu_zero_smul] at this
theorem equivariant (g : v.T.toNormSys.X → v.T.toNormSys.X) (hg : Isometry g) (γ : Fil 𝔏 → Fil 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.ctr = (γ y).ctr)
    (h : ∀ y, (Set.range y.step).Finite → v.joinMap (γ y) = g (v.joinMap y)) (y : Fil 𝔏) (n) :
    v.nu (γ y) = g (v.nu y) ∧ v.b (γ y) (g n) = v.b y n := by
  have nu_eq : ∀ z, v.nu (γ z) = g (v.nu z) := fun z => by
    rw [nu, ← hc]
    exact eq_of_finite (v.nuTilde_continuous.comp hγ) (hg.continuous.comp v.nuTilde_continuous) h z.ctr
  refine ⟨nu_eq y, ?_⟩
  simp only [b, ← hs, nu_eq]
  exact busemann_comp_isometry hg _ n
end Place

end AbcFoundations
