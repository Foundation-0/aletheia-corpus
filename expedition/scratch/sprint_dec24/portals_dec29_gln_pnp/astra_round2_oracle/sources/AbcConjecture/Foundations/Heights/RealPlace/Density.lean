module

public import AbcConjecture.Foundations.Heights.Transfer.Height
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

namespace RealPlaces
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem intLab_mono (h : HarderNarasimhan.IsIntegerLabel y ρ) (hρ : ρ ≤ ρ') : HarderNarasimhan.IsIntegerLabel y ρ' := by
  have hρ' : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg hρ')), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem intLab_mv {A : LeveledPartitionPartyModel K} {y : A.M.F} (h : HarderNarasimhan.IsIntegerLabel y ρ) (g : GG) : HarderNarasimhan.IsIntegerLabel (A.mv g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.mv_step, A.mv_step, ← h.1 a]
  · rw [A.mv_step, h.2.1]; exact map_top _
  · rw [A.mv_step, h.2.2]; exact map_bot _

theorem slim_mono {A : Arith} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.IsNarrowFiltrationSeq lam c y) (hc : c ≤ c') :
    A.IsNarrowFiltrationSeq lam c' y := fun i => ⟨(h i).1, intLab_mono (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem slim_mv_of_slim {A : Arith} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.IsNarrowFiltrationSeq lam c y) (g : GroupSeq) :
    A.IsNarrowFiltrationSeq lam c fun i => A.toLeveledPartitionPartyModel.mv (g i) (y i) := fun i => ⟨(h i).1.mv _, intLab_mv (h i).2 _⟩
end RealPlaces

namespace Setup
variable {R : Regime} (S : Setup R)

theorem lam_tendsto : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.lam_top.mono_left R.hU)

theorem one_le_lam : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.lam_tendsto.eventually_ge_atTop 1

theorem lam_sq_le : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lam_le, Regime.tendsto_J.eventually_ge_atTop 1] with i hi hJ
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le hJ (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem Rep.repair {x : S.SetupConeUltralimit} {y : ℕ → S.A.M.F} (h : S.Rep y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.Rep y' x ∧ (∀ i, HarderNarasimhan.IsIntegerLabel (y' i) (ρ i)) ∧ S.A.IsNarrowFiltrationSeq S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have big : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.lam_sq_le, S.one_le_lam] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, lab, e⟩ := adm_of_eventually y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) big h.1.mean h.1.height
  refine ⟨y', h.of_near adm (tendsto_const_nhds.congr' ?_), lab,
    fun i => ⟨adm.fin i, RealPlaces.intLab_mono (lab i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem exists_slim_rep {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bdd a) :
    ∃ y, S.Rep y x.1 ∧ S.ht y = S.D x ∧ S.A.IsNarrowFiltrationSeq S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, lab⟩ := S.exists_standard hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, RealPlaces.intLab_mono (lab i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem exists_slimPair {x z : S.X} (hx : x ∈ ⋃ a, S.bdd a) (hz : z ∈ ⋃ a, S.bdd a) :
    ∃ c y y', 1 ≤ c ∧ S.Rep y x.1 ∧ S.Rep y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.IsNarrowFiltrationSeq S.lam c y ∧ S.A.IsNarrowFiltrationSeq S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := exists_slim_rep hx
  obtain ⟨y', h', hD', sl'⟩ := exists_slim_rep hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', RealPlaces.slim_mono sl (by omega),
    RealPlaces.slim_mono sl' (by omega)⟩

theorem mem_iUnion_bounded_of_slim {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.Rep y x.1) (sl : S.A.IsNarrowFiltrationSeq S.lam c y) :
    x ∈ ⋃ a, S.bdd a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem eq_of_eq_on_slim {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.Rep y x.1 → S.A.IsNarrowFiltrationSeq S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.dense_bdd hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := exists_slimPair hx hx
  exact h x c y hy sl

theorem ext_slimPair {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.Rep y x.1 → S.Rep y' z.1 → S.A.IsNarrowFiltrationSeq S.lam c y →
      S.A.IsNarrowFiltrationSeq S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.dense_bdd.prod S.dense_bdd) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := exists_slimPair hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem isometry_g (g : GroupSeq) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, BoxCone.ip (g • x) (g • z) = BoxCone.ip x z := fun x z => S.inner_ultralimitSMul g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, BoxCone.dist_sq, BoxCone.dist_sq, e, e, e]

theorem LimPlace.Laws.continuous_ν {v : S.LimPlace} (h : v.Laws) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.ν_lip x y).continuous
end Setup

end AbcFoundations.Heights
