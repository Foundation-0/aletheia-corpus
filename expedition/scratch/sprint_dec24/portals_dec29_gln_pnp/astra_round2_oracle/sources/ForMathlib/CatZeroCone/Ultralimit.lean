import ForMathlib.CatZeroCone.Embedding
import ForMathlib.Topology.Ultralimit

open Filter Topology CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone

variable {I : Type*} (𝒰 : Ultrafilter I) (X Y : I → Type*) [∀ i, CatZeroCone (X i)]
    [∀ i, CatZeroCone (Y i)]

variable {X} in
def IsBoundedAlong (x : ∀ i, X i) : Prop := ∃ C, ∀ᶠ i in 𝒰, ‖x i‖ ≤ C

def BoundedFamily : Type _ := {x : ∀ i, X i // IsBoundedAlong 𝒰 x}

variable {𝒰 X Y}

namespace IsBoundedAlong

variable {x y : ∀ i, X i}

theorem zero : IsBoundedAlong 𝒰 (fun i => (0 : X i)) := ⟨0, .of_forall fun _ => norm_zero.le⟩

theorem of_dist_le (hx : IsBoundedAlong 𝒰 x) {C : ℝ} (h : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ C) :
    IsBoundedAlong 𝒰 y := by
  obtain ⟨A, hA⟩ := hx
  refine ⟨C + A, ?_⟩
  filter_upwards [h, hA] with i dist_le norm_le
  calc ‖y i‖ ≤ dist (x i) (y i) + ‖x i‖ := dist_triangle_left _ _ _
    _ ≤ C + A := add_le_add dist_le norm_le

theorem exists_add_le (hx : IsBoundedAlong 𝒰 x) (hy : IsBoundedAlong 𝒰 y) :
    ∃ C, ∀ᶠ i in 𝒰, ‖x i‖ + ‖y i‖ ≤ C :=
  hx.elim fun A hA => hy.elim fun B hB => ⟨A + B, (hA.and hB).mono fun _ h => add_le_add h.1 h.2⟩

theorem tendsto_limUnder_dist (hx : IsBoundedAlong 𝒰 x) (hy : IsBoundedAlong 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰
      (𝓝 (limUnder (𝒰 : Filter I) fun i => dist (x i) (y i))) :=
  (hx.exists_add_le hy).elim fun _ hC => 𝒰.tendsto_limUnder_of_norm_le <|
    hC.mono fun _ => (abs_dist.trans_le (dist_triangle_right _ _ 0)).trans

end IsBoundedAlong

noncomputable instance : PseudoMetricSpace (BoundedFamily 𝒰 X) where
  dist x y := limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i)
  dist_self x := by
    simp only [dist_self]
    exact tendsto_const_nhds.limUnder_eq
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z :=
    le_of_tendsto_of_tendsto' (x.2.tendsto_limUnder_dist z.2)
      ((x.2.tendsto_limUnder_dist y.2).add (y.2.tendsto_limUnder_dist z.2))
      fun _ => dist_triangle _ _ _

variable (𝒰 X) in
def Ultralimit : Type _ := SeparationQuotient (BoundedFamily 𝒰 X)

namespace Ultralimit

noncomputable instance instMetricSpace : MetricSpace (Ultralimit 𝒰 X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (BoundedFamily 𝒰 X)))

open Classical in
variable (𝒰) in
noncomputable def ofFamily (x : ∀ i, X i) : Ultralimit 𝒰 X :=
  SeparationQuotient.mk (X := BoundedFamily 𝒰 X)
    (if h : IsBoundedAlong 𝒰 x then ⟨x, h⟩ else ⟨_, .zero⟩)

theorem ofFamily_eq_mk (x : BoundedFamily 𝒰 X) : ofFamily 𝒰 x.1 = SeparationQuotient.mk x :=
  congrArg SeparationQuotient.mk (dif_pos x.2)

noncomputable instance instZero : Zero (Ultralimit 𝒰 X) := ⟨ofFamily 𝒰 fun _ => 0⟩

theorem ofFamily_eq_zero {x : ∀ i, X i} (h : ¬IsBoundedAlong 𝒰 x) : ofFamily 𝒰 x = 0 :=
  (congrArg (SeparationQuotient.mk (X := BoundedFamily 𝒰 X)) (dif_neg h)).trans
    (ofFamily_eq_mk ⟨_, .zero⟩).symm

structure Represents (x : ∀ i, X i) (ξ : Ultralimit 𝒰 X) : Prop where
  bounded : IsBoundedAlong 𝒰 x
  ofFamily_eq : ofFamily 𝒰 x = ξ

theorem exists_represents (ξ : Ultralimit 𝒰 X) : ∃ x, Represents x ξ := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk (X := BoundedFamily 𝒰 X) ξ
  exact ⟨x.1, x.2, ofFamily_eq_mk x⟩

noncomputable def out (ξ : Ultralimit 𝒰 X) : ∀ i, X i := (exists_represents ξ).choose

theorem represents_out (ξ : Ultralimit 𝒰 X) : Represents ξ.out ξ :=
  (exists_represents ξ).choose_spec

variable {x y : ∀ i, X i} {ξ η : Ultralimit 𝒰 X}

namespace Represents

theorem zero : Represents (fun i => (0 : X i)) (0 : Ultralimit 𝒰 X) := ⟨.zero, rfl⟩

variable (hx : Represents x ξ)
include hx

theorem unique (hy : Represents y η) (eq : ∀ i, x i = y i) : ξ = η := by
  rw [← hx.ofFamily_eq, ← hy.ofFamily_eq, funext eq]

theorem tendsto_dist (hy : Represents y η) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist ξ η)) := by
  rw [← hx.ofFamily_eq, ← hy.ofFamily_eq, ofFamily_eq_mk ⟨x, hx.bounded⟩,
    ofFamily_eq_mk ⟨y, hy.bounded⟩]
  exact hx.bounded.tendsto_limUnder_dist hy.bounded

theorem congr_dist (near : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : Represents y ξ :=
  have hy := hx.bounded.of_dist_le (near.eventually_le_const one_pos)
  have zero : dist ξ (ofFamily 𝒰 y) = 0 := tendsto_nhds_unique (hx.tendsto_dist ⟨hy, rfl⟩) near
  ⟨hy, (dist_eq_zero.1 zero).symm⟩

theorem inv_smul_of_dist_smul_le {t : I → ℝ≥0} {C : ℝ}
    (large : Tendsto (fun i => (t i : ℝ)) 𝒰 atTop)
    (near : ∀ᶠ i in 𝒰, dist (t i • x i) (y i) ≤ C) : Represents (fun i => (t i)⁻¹ • y i) ξ := by
  refine hx.congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (large.const_div_atTop C))
  filter_upwards [large.eventually_gt_atTop 0, near] with i pos near
  rwa [le_div_iff₀' pos, ← dist_smul_smul, smul_inv_smul₀ (mod_cast pos.ne')]

end Represents

theorem dist_ofFamily_le {C : ℝ} (h : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ C) :
    dist (ofFamily 𝒰 x) (ofFamily 𝒰 y) ≤ C := by
  by_cases hx : IsBoundedAlong 𝒰 x
  · exact le_of_tendsto (Represents.tendsto_dist ⟨hx, rfl⟩ ⟨hx.of_dist_le h, rfl⟩) h
  · have hy : ¬IsBoundedAlong 𝒰 y := fun hy =>
      hx (hy.of_dist_le (by simpa only [dist_comm] using h))
    rw [ofFamily_eq_zero hx, ofFamily_eq_zero hy, dist_self]
    exact h.exists.elim fun _ => dist_nonneg.trans

theorem ofFamily_congr (h : ∀ᶠ i in 𝒰, x i = y i) : ofFamily 𝒰 x = ofFamily 𝒰 y :=
  dist_le_zero.1 (dist_ofFamily_le (h.mono fun _ => dist_le_zero.2))

noncomputable def map (f : ∀ i, X i → Y i) (ξ : Ultralimit 𝒰 X) : Ultralimit 𝒰 Y :=
  ofFamily 𝒰 fun i => f i (ξ.out i)

section Map

variable {f : ∀ i, X i → Y i} {K : ℝ≥0} (lipschitz : ∀ i, LipschitzWith K (f i))
  (map_zero : ∀ i, f i 0 = 0)
include lipschitz map_zero

theorem Represents.map (hx : Represents x ξ) : Represents (fun i => f i (x i)) (ξ.map f) := by
  have bounded : IsBoundedAlong 𝒰 fun i => f i (ξ.out i) :=
    ξ.represents_out.bounded.elim fun C hC => ⟨K * C, hC.mono fun i le => by
      simpa only [map_zero, ← norm_def] using (lipschitz i).dist_le_mul_of_le (y := 0) le⟩
  refine .congr_dist ⟨bounded, rfl⟩ (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (lipschitz i).dist_le_mul ..) ?_)
  simpa using (ξ.represents_out.tendsto_dist hx).const_mul (K : ℝ)

theorem lipschitzWith_map : LipschitzWith K (map (𝒰 := 𝒰) f) := .of_dist_le_mul fun ξ η =>
  le_of_tendsto_of_tendsto'
    ((ξ.represents_out.map lipschitz map_zero).tendsto_dist
      (η.represents_out.map lipschitz map_zero))
    ((ξ.represents_out.tendsto_dist η.represents_out).const_mul (K : ℝ))
    fun i => (lipschitz i).dist_le_mul ..

theorem ofFamily_map (reflects : (IsBoundedAlong 𝒰 fun i => f i (x i)) → IsBoundedAlong 𝒰 x) :
    (ofFamily 𝒰 fun i => f i (x i)) = map f (ofFamily 𝒰 x) := by
  by_cases hx : IsBoundedAlong 𝒰 x
  · exact (Represents.map lipschitz map_zero ⟨hx, rfl⟩).ofFamily_eq
  · rw [ofFamily_eq_zero hx, ofFamily_eq_zero (mt reflects hx)]
    exact Represents.zero.unique (Represents.zero.map lipschitz map_zero) fun i => (map_zero i).symm

end Map

theorem Represents.map₂ {f : ∀ {i}, X i → X i → X i} (hx : Represents x ξ) (hy : Represents y η)
    (lipschitz : ∀ {i} (a a' b b' : X i), dist (f a b) (f a' b') ≤ dist a a' + dist b b')
    (map_zero : ∀ i, f 0 0 = (0 : X i)) :
    Represents (fun i => f (x i) (y i)) (ofFamily 𝒰 fun i => f (ξ.out i) (η.out i)) := by
  obtain ⟨C, le⟩ := ξ.represents_out.bounded.exists_add_le η.represents_out.bounded
  have norm_le {i} (a b : X i) : ‖f a b‖ ≤ ‖a‖ + ‖b‖ := by
    simpa only [map_zero, norm_def] using lipschitz a 0 b 0
  have bounded : IsBoundedAlong 𝒰 fun i => f (ξ.out i) (η.out i) :=
    ⟨C, le.mono fun _ => (norm_le ..).trans⟩
  have near : Tendsto (fun i => dist (ξ.out i) (x i) + dist (η.out i) (y i)) 𝒰 (𝓝 0) := by
    simpa using (ξ.represents_out.tendsto_dist hx).add (η.represents_out.tendsto_dist hy)
  have values_near : Tendsto (fun i => dist (f (ξ.out i) (η.out i)) (f (x i) (y i))) 𝒰 (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun _ => lipschitz ..) near
  exact .congr_dist ⟨bounded, rfl⟩ values_near

noncomputable instance instSMul {G : Type*} [∀ i, SMul G (X i)] : SMul G (Ultralimit 𝒰 X) :=
  ⟨fun g => map fun _ a => g • a⟩

theorem Represents.smul (hx : Represents x ξ) (c : ℝ≥0) : Represents (fun i => c • x i) (c • ξ) :=
  hx.map (fun _ => lipschitzWith_smul c) fun _ => smul_zero c

noncomputable instance instInnerReal : Inner ℝ (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => (dist ξ 0 ^ 2 + dist η 0 ^ 2 - dist ξ η ^ 2) / 2⟩

theorem Represents.tendsto_inner (hx : Represents x ξ) (hy : Represents y η) :
    Tendsto (fun i => ⟪x i, y i⟫) 𝒰 (𝓝 ⟪ξ, η⟫) := by
  have norms := ((hx.tendsto_dist .zero).pow 2).add ((hy.tendsto_dist .zero).pow 2)
  simpa only [inner_def] using! (norms.sub ((hx.tendsto_dist hy).pow 2)).div_const 2

instance instCompleteSpace : CompleteSpace (Ultralimit 𝒰 X) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 2 / 2 / 2 ^ n) (by simp)
    fun ξ fast => ?_
  let x (n : ℕ) (i) : X i := n.rec ((ξ 0).out i) fun n a =>
    if dist a ((ξ (n + 1)).out i) ≤ 2 / 2 / 2 ^ n then (ξ (n + 1)).out i else a
  have small (i n) : dist (x n i) (x (n + 1) i) ≤ 2 / 2 / 2 ^ n := by
    simp only [x]
    split_ifs with near
    · exact near
    · simp
  have agree (n) : ∀ᶠ i in 𝒰, x n i = (ξ n).out i := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      have step := (ξ n).represents_out.tendsto_dist (ξ (n + 1)).represents_out
      filter_upwards [ih, step.eventually_le_const (fast n n (n + 1) le_rfl n.le_succ)]
        with i eq near using if_pos (by rwa [← eq] at near)
  choose y hy using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (small i))
  have close (n) : dist (ξ n) (ofFamily 𝒰 y) ≤ 2 / 2 ^ n := by
    rw [← (ξ n).represents_out.ofFamily_eq, ← ofFamily_congr (agree n)]
    exact dist_ofFamily_le
      (.of_forall fun i => dist_le_of_le_geometric_two_of_tendsto (small i) (hy i) n)
  exact ⟨_, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) close <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩

noncomputable instance instConeAdd : ConeAdd (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ∔ η.out i⟩

theorem Represents.coneAdd (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ∔ y i) (ξ ∔ η) :=
  hx.map₂ hy (fun _ _ _ _ => dist_coneAdd_coneAdd_le ..) fun _ => coneAdd_zero 0

noncomputable instance : CatZeroCone (Ultralimit 𝒰 X) :=
  have out (ξ : Ultralimit 𝒰 X) := ξ.represents_out
  have inner (ξ η) := (out ξ).tendsto_inner (out η)
  have sq (ξ η) := ((out ξ).tendsto_dist (out η)).pow 2
  { one_smul ξ := ((out ξ).smul 1).unique (out ξ) fun _ => one_smul ..
    mul_smul a b ξ := ((out ξ).smul _).unique (((out ξ).smul b).smul a) fun _ => mul_smul ..
    inner_eq _ _ := rfl
    inner_smul_left a ξ η := tendsto_nhds_unique
      ((((out ξ).smul a).tendsto_inner (out η)).congr fun _ => inner_smul_left ..)
        ((inner ξ η).const_mul _)
    dist_midpoint_sq_le ζ ξ η := le_of_tendsto_of_tendsto'
      (((out ζ).tendsto_dist (((out ξ).coneAdd (out η)).smul 2⁻¹)).pow 2)
      ((((sq ζ ξ).add (sq ζ η)).div_const 2).sub ((sq ξ η).div_const 4))
      fun _ => dist_midpoint_sq_le .. }

theorem Represents.tendsto_norm (hx : Represents x ξ) : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖ξ‖) :=
  hx.tendsto_dist .zero

theorem ofFamily_smul (c : ℝ≥0) (x : ∀ i, X i) :
    (ofFamily 𝒰 fun i => c • x i) = c • ofFamily 𝒰 x := by
  obtain rfl | hc := eq_or_ne c 0
  · simpa only [zero_smul] using Represents.zero.ofFamily_eq
  refine ofFamily_map (fun _ => lipschitzWith_smul c) (fun _ => smul_zero c) fun bounded => ?_
  have back : IsBoundedAlong 𝒰 fun i => c⁻¹ • c • x i :=
    (Represents.smul ⟨bounded, rfl⟩ c⁻¹).bounded
  simpa only [inv_smul_smul₀ hc] using back

theorem _root_.Filter.exists_mem_tendsto_dist {n : I → ℕ} (large : Tendsto n 𝒰 atTop)
    {Z : I → Type*} [∀ i, PseudoMetricSpace (Z i)] {S : ∀ i, Set (Z i)}
    (nonempty : ∀ i, (S i).Nonempty) {z : ∀ i, Z i}
    (near : ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ w ∈ S i, dist (z i) w < ε) :
    ∃ w : ∀ i, Z i, (∀ i, w i ∈ S i) ∧ Tendsto (fun i => dist (z i) (w i)) 𝒰 (𝓝 0) := by
  choose w mem lt using fun i => (Metric.infDist_lt_iff (nonempty i)).1
    (lt_add_of_pos_right (Metric.infDist (z i) (S i)) (n i).one_div_pos_of_nat)
  have null : Tendsto (fun i => Metric.infDist (z i) (S i)) 𝒰 (𝓝 0) :=
    tendsto_order.2 ⟨fun _ neg => .of_forall fun _ => neg.trans_le Metric.infDist_nonneg,
      fun ε pos => (near ε pos).mono fun i => (Metric.infDist_lt_iff (nonempty i)).2⟩
  refine ⟨w, mem, squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) ?_⟩
  simpa using null.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp large)

theorem isClosed_setOf_exists_represents {n : I → ℕ} (large : Tendsto n 𝒰 atTop) {E : Type*}
    [PseudoMetricSpace E] {S : ∀ i, X i → E → Prop} (nonempty : ∀ i, ∃ x a, S i x a) :
    IsClosed {q : Ultralimit 𝒰 X × E | ∃ x a,
      Represents x q.1 ∧ Tendsto a 𝒰 (𝓝 q.2) ∧ ∀ i, S i (x i) (a i)} := by
  refine isClosed_of_closure_subset fun (ξ, e) mem => ?_
  let T (i) := {q : X i × E | S i q.1 q.2}
  have near : ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ q ∈ T i, dist (ξ.out i, e) q < ε := by
    intro ε pos
    obtain ⟨⟨η, e'⟩, ⟨x, a, hx, limit, mem⟩, lt⟩ := Metric.mem_closure_iff.1 mem ε pos
    have distances :=
      (ξ.represents_out.tendsto_dist hx).max (tendsto_const_nhds.dist limit (a := e))
    exact (distances.eventually_lt_const lt).mono fun i lt => ⟨(x i, a i), mem i, lt⟩
  obtain ⟨q, mem, null⟩ := exists_mem_tendsto_dist large (fun i => Prod.exists.2 (nonempty i)) near
  refine ⟨_, _, ξ.represents_out.congr_dist ?_, tendsto_const_nhds.congr_dist ?_, mem⟩
  · exact squeeze_zero (fun _ => dist_nonneg) (fun _ => le_max_left ..) null
  · exact squeeze_zero (fun _ => dist_nonneg) (fun _ => le_max_right ..) null

theorem _root_.Dense.exists_represents {Z : Type*} [CatZeroCone Z] {S : Set Z}
    (dense : Dense S) (ξ : Ultralimit (hyperfilter ℕ) fun _ => Z) :
    ∃ x, Represents x ξ ∧ ∀ k, x k ∈ S :=
  let ⟨x, mem, near⟩ := exists_mem_tendsto_dist Nat.hyperfilter_le_atTop
    (fun _ => dense.nonempty_iff.2 ⟨0⟩) fun _ pos =>
      .of_forall fun k => dense.exists_dist_lt (ξ.out k) pos
  ⟨x, ξ.represents_out.congr_dist near, mem⟩

section Action

variable {G : Type*} [Monoid G] [∀ i, MulAction G (X i)] [∀ i, IsIsometricSMul G (X i)]
  [∀ i, SMulCommClass G ℝ≥0 (X i)]

theorem ofFamily_group_smul (g : G) (x : ∀ i, X i) :
    (ofFamily 𝒰 fun i => g • x i) = g • ofFamily 𝒰 x :=
  ofFamily_map (fun i => (isometry_smul (X i) g).lipschitzWith) (fun _ => group_smul_zero g)
    fun h => by simpa only [IsBoundedAlong, norm_group_smul] using h

theorem Represents.group_smul (hx : Represents x ξ) (g : G) :
    Represents (fun i => g • x i) (g • ξ) :=
  hx.map (fun i => (isometry_smul (X i) g).lipschitzWith) fun _ => group_smul_zero g

noncomputable instance instMulAction : MulAction G (Ultralimit 𝒰 X) where
  one_smul ξ := (ξ.represents_out.group_smul 1).unique ξ.represents_out fun _ => one_smul ..
  mul_smul g h ξ := (ξ.represents_out.group_smul _).unique
    ((ξ.represents_out.group_smul h).group_smul g) fun _ => mul_smul ..

instance : IsIsometricSMul G (Ultralimit 𝒰 X) where
  isometry_smul g := .of_dist_eq fun ξ η => tendsto_nhds_unique
    ((ξ.represents_out.group_smul g).tendsto_dist (η.represents_out.group_smul g))
    (by simpa only [dist_smul] using ξ.represents_out.tendsto_dist η.represents_out)

instance : SMulCommClass G ℝ≥0 (Ultralimit 𝒰 X) where
  smul_comm g c ξ := ((ξ.represents_out.smul c).group_smul g).unique
    ((ξ.represents_out.group_smul g).smul c) fun _ => smul_comm ..

end Action

section Const

variable {Z : Type*} [CatZeroCone Z] (a b : Z)

variable (𝒰) in
noncomputable def ofConst : Ultralimit 𝒰 fun _ => Z := ofFamily 𝒰 fun _ => a

theorem Represents.const : Represents (fun _ => a) (ofConst 𝒰 a) :=
  ⟨⟨_, .of_forall fun _ => le_rfl⟩, rfl⟩

theorem isConeEmbedding_ofConst : IsConeEmbedding (ofConst 𝒰 : Z → _) :=
  ⟨fun a b => tendsto_nhds_unique
    ((Represents.const a).tendsto_inner (.const b)) tendsto_const_nhds⟩

theorem ofConst_group_smul {G : Type*} [Monoid G] [MulAction G Z] [IsIsometricSMul G Z]
    [SMulCommClass G ℝ≥0 Z] (g : G) : ofConst 𝒰 (g • a) = g • ofConst 𝒰 a :=
  ofFamily_group_smul g _

end Const

end Ultralimit

end EuclideanCone
