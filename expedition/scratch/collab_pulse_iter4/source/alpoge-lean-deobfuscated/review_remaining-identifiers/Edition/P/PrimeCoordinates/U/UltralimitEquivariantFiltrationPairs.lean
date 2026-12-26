/- Reading edition
Takes ultralimits of eventually exhaustive subgroup actions. Extends NonposPairingOfSwapFixed
systems via UpperStack limits to filtration pairs lifting defect-bounded pairs.
-/

module

public import P.PrimeCoordinates.T.TranslatedUpperStackGramEstimates

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem exists_ultralimit_group_action {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K} (U : FiniteRankModel.UltraLimit 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, GroupAction2 (H i) (P i)) : ∃ (B : FiniteRankModel.GroupAction2 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.submoduleClass S) = U.submoduleClass fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.exists_lifted_group_action fun i => ⟨(b i).toGroupAction2, (b i).size2⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.quotient_map_surjective S
    rw [hB, hB]
    exact U.class_eq_of_eventually_eq (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.preservesDimension (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

structure UltralimitFiltrationExtension (O : AdmissibleData K (finitaryGL p)) (Q : VectorFiltrationSystem O.a) where
  N : ℕ → FiniteRankModel.{0} K
  c : ∀ n, FiniteRankModel.DimensionPreservingMap O.M (N n)
  V' : ∀ n, (N n).F
  asymptoticCompat : ∀ n, FiniteRankModel.AsymptoticCompatibility (c n) (UpperStack Q (A p n)) (V' n)
  Ω : AdmissibleData K (finitaryGL p)
  U : FiniteRankModel.UltraLimit (hyperfilter ℕ) N Ω.M
  hEquivariant : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.pushforward2 c).inducedMap ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.pushforward2 c).inducedMap ι S)
  action_ultralimit_shift : ∀ g (x : ℕ → O.M.F), (Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) fun n => (c n).toFiltration3 (x n) ⊞₂ V' n) →
    Ω.a.toFiltration3 g (U.ultralimitFiltration fun n => (c n).toFiltration3 (x n) ⊞₂ V' n) = U.ultralimitFiltration fun n => (c n).toFiltration3 (O.a.toFiltration3 g (x n)) ⊞₂ V' n

variable {O : AdmissibleData K (finitaryGL p)} {Q : VectorFiltrationSystem O.a}
private theorem eventually_hyperfilter_of_atTop {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem exists_ultralimitFiltrationExtension (hQ : Q.NonposPairingOfSwapFixed) : Nonempty (UltralimitFiltrationExtension O Q) := by
  choose O' c V' asymptoticCompat fix using fun n => exists_fixed_asymptotic_ext (O.restrictAction (subspaceStabilizer (A p n)).subtype) (UpperStack Q (A p n))
    fun g => (upperStack_equivariant hQ g.1 _).trans (congrArg _ (map_eq_of_stabilizer g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteRankModel.exists_ultraproduct_of_bdd (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := exists_ultralimit_group_action U _ (fun g => eventually_hyperfilter_of_atTop (eventually_stabilizes_initial_coord g)) fun n => (O' n).a
  have hEquivariant : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).inducedMap ι S) = (c n).inducedMap ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).hEquivariant (π g n) ι S).symm.trans (congrArg (fun γ => (c n).inducedMap ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toDimensionPreservingMap
    V' := V'
    asymptoticCompat := asymptoticCompat
    Ω := ⟨Ω, ⟨B.toGroupAction2, B.preservesDimension⟩, (U.pushforward2 fun n => (c n).toDimensionPreservingMap).mass2.trans O.one⟩
    U := U
    hEquivariant := fun g ι _ S => ((hB g ι _).trans (U.class_eq_of_eventually_eq ((hEquivariant g).mono fun n hn => hn ι S))).symm
    action_ultralimit_shift := fun g x hx => ?_ }⟩
  refine (U.action_ultralimitFiltration (b := B) (fun n => (O' n).a.size2 (π g n)) (hB g Unit) hx).trans ?_
  refine (U.latticeUltraproduct Unit).ultraproduct_congr ((hEquivariant g).mono fun n hn => ?_)
  rw [FiniteRankModel.mapFiltration_add]
  exact congrArg₂ _ (Filtration2.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace UltralimitFiltrationExtension
variable (T : UltralimitFiltrationExtension O Q)
def d : EquivariantDimensionMap O.a T.Ω.a := ⟨T.U.pushforward2 T.c, T.hEquivariant⟩
def low (φ : CoordDual p) (n : ℕ) : (T.N n).F := (T.c n).toFiltration3 (UpperStack Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : CoordDual p) : T.Ω.M.F := T.U.ultralimitFiltration (T.low φ)

theorem toFiltration_eq_ultralimit (x : O.M.F) : T.d.toFiltration3 x = T.U.ultralimitFiltration fun n => (T.c n).toFiltration3 x := T.U.pushforward_eq_ultralimitFiltration T.c x
private theorem gram_ultralimit_eq_zero {x y : ∀ n, (T.N n).F} (hx : Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) x) (hy : Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, pairing2 (x n) (y n) = 0) : pairing2 (T.U.ultralimitFiltration x) (T.U.ultralimitFiltration y) = 0 :=
  tendsto_nhds_unique ((T.U.latticeUltraproduct Unit).tendsto_scaled_inner hx hy) (tendsto_const_nhds.congr' (eventually_hyperfilter_of_atTop (h.mono fun _ => .symm)))

variable (hQ : Q.NonposPairingOfSwapFixed) {u v : CoordSpace p} {φ ψ : CoordDual p}
include hQ
theorem eventually_opposite_low (h : φ u ≠ 0) : ∀ᶠ n in atTop, Filtration2.IsOpposite ((T.c n).toFiltration3 (Q.F u)) (T.low φ n) :=
  (eventually_mem_initial_coord u).mono fun n hn => Top.isOpposite_vector_translated_ker_stack hQ (T.asymptoticCompat n) hn h
theorem uniformlyApproximable_low (h : φ ≠ 0) : Filtration2.uniformlyApproximableAlong (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .of_eventually_const_measure (eventually_hyperfilter_of_atTop ((T.eventually_opposite_low hQ hu).mono fun n hn => by rw [hn.marginalMeasure, law_toFiltration]))
theorem opposite_of_eval_ne_zero (h : φ u ≠ 0) : Filtration2.IsOpposite (T.d.toFiltration3 (Q.F u)) (T.H φ) := by
  have hLowApprox := T.uniformlyApproximable_low hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [Filtration2.IsOpposite, toFiltration_eq_ultralimit, H, ← ((T.U.latticeUltraproduct Unit).ultraproduct_boxplus (FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration T.c _) hLowApprox).2,
    (T.U.latticeUltraproduct Unit).ultraproduct_congr (y := fun _ => Filtration2.const 0) (eventually_hyperfilter_of_atTop (T.eventually_opposite_low hQ h)),
    ((T.U.latticeUltraproduct Unit).ultraproduct_const 0).2, Filtration2.zero_eq_const]
theorem gram_vector_vector_and_dual_zero (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    pairing2 (T.d.toFiltration3 (Q.F u)) (T.d.toFiltration3 (Q.F v)) = 0 ∧ pairing2 (T.d.toFiltration3 (Q.F u)) (T.H ψ) = 0 := by
  have level := ((eventually_mem_initial_coord u).and (eventually_mem_initial_coord v)).mono fun n hn =>
    Top.gram_vector_vector_and_dual_zero hQ (T.asymptoticCompat n) hn.1 hn.2 u0 h₀ h₁
  rw [toFiltration_eq_ultralimit, toFiltration_eq_ultralimit]
  exact ⟨T.gram_ultralimit_eq_zero (FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration T.c _) (FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration T.c _) (level.mono fun _ => And.left),
    T.gram_ultralimit_eq_zero (FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration T.c _) (T.uniformlyApproximable_low hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem dual_gram_zero_and_box_eq (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : pairing2 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.ultralimitFiltration fun n => (T.c n).toFiltration3 (UpperStack Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((eventually_mem_initial_coord u).and (eventually_mem_initial_coord v)).mono fun n hn =>
    Top.dual_gram_zero_and_box_eq hQ (T.asymptoticCompat n) hn.1 hn.2 hφ h₀ h₁
  have hLowApprox := T.uniformlyApproximable_low hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have hPsiAux := T.uniformlyApproximable_low hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.gram_ultralimit_eq_zero hLowApprox hPsiAux (level.mono fun _ => And.left), ((T.U.latticeUltraproduct Unit).ultraproduct_boxplus hLowApprox hPsiAux).2.symm.trans
    ((T.U.latticeUltraproduct Unit).ultraproduct_congr (eventually_hyperfilter_of_atTop (level.mono fun _ => And.right)))⟩
theorem dual_filtration_equivariant (g : finitaryGL p) (h : φ ≠ 0) : T.Ω.a.toFiltration3 g (T.H φ) = T.H (dualAction g φ) := by
  refine (T.action_ultralimit_shift g _ (T.uniformlyApproximable_low hQ h)).trans ((T.U.latticeUltraproduct Unit).ultraproduct_congr (eventually_hyperfilter_of_atTop ?_))
  filter_upwards [eventually_stabilizes_initial_coord g] with n hn
  rw [upperStack_equivariant hQ, map_inf_ker_of_stabilizer hn, low]
theorem map_box_of_separated_vectors (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.toFiltration3 (Q.F u ⊞₂ Q.F v) = T.d.toFiltration3 (Q.F u) ⊞₂ T.d.toFiltration3 (Q.F v) :=
  toFiltration_box_of_gram_le _ ((T.gram_vector_vector_and_dual_zero hQ u0 h₀ h₁).1.trans_le (gram_vectors_nonneg Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem filtrationPairAxioms : FiltrationPairAxioms T.Ω.a (fun v => T.d.toFiltration3 (Q.F v)) T.H where
  F_equivariant g v hWitness := by rw [← T.d.toFiltration_equivariant, Q.F_equivariant g v hWitness]
  G_equivariant g φ hφ := T.dual_filtration_equivariant hQ g hφ.1
  F_smul_invariant c v hc := by rw [Q.F_smul_invariant c v hc]
  H_smul_invariant c φ hc := congrArg T.U.ultralimitFiltration (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (firstMoment_toFiltration _ _).trans Q.mean
  isOpposite_base := T.opposite_of_eval_ne_zero hQ (by simp)
  inner_zero_left3 := (T.gram_vector_vector_and_dual_zero hQ (ψ := coordForm2 p 1) (e_ne_zero2 0) (by simp) (by simp)).1
  inner_zero_middle := (T.gram_vector_vector_and_dual_zero hQ (v := e p 1) (e_ne_zero2 0) (by simp) (by simp)).2
  inner_zero_right3 := (T.dual_gram_zero_and_box_eq hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  F_add_box_eq := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 0) h
    rw [← T.map_box_of_separated_vectors hQ (ψ := coordForm2 p 1 - coordForm2 p 0) ne (by simp) (by simp),
      ← T.map_box_of_separated_vectors hQ (ψ := coordForm2 p 1) (e_ne_zero2 0) (by simp) (by simp), Q.F_add_box_eq]
  G_add_box_eq := by
    rw [(T.dual_gram_zero_and_box_eq hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.dual_gram_zero_and_box_eq hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.ultralimitFiltration (funext fun n => congrArg (fun B => (T.c n).toFiltration3 (UpperStack Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem eval_pairing_cancels {n n' : O.M.F} (ho : Filtration2.IsOpposite n n') (hk : ∀ i, Filtration2.CancelsOnSteps n n' (Q.F (e p i))) :
    Filtration2.IsOpposite (T.d.toFiltration3 n) (T.d.toFiltration3 n') ∧ ∀ i, Filtration2.CancelsOnSteps (T.d.toFiltration3 n) (T.d.toFiltration3 n') (T.H (coordForm2 p i)) := by
  have level := fun i m => opposite_and_cancels_translated (T.asymptoticCompat m) ho (cancelsOnSteps_upperStack_coord hQ ho hk _)
    (coord_inf_ker_eq_erase (p := p) (Finset.range m) i ▸ cancelsOnSteps_upperStack_coord hQ ho hk _)
  have hOpposite : Filtration2.IsOpposite (T.d.toFiltration3 n) (T.d.toFiltration3 n') := T.U.isOpposite_of_eventually_isOpposite T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨hOpposite, fun i => (hOpposite.compatible_iff_inner_add_eq_zero _).2 ?_⟩
  have hLowApprox := T.uniformlyApproximable_low hQ (admissible_coordForm i).1
  have lim := ((T.U.latticeUltraproduct Unit).tendsto_scaled_inner hLowApprox (FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration T.c n)).add
    ((T.U.latticeUltraproduct Unit).tendsto_scaled_inner hLowApprox (FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration T.c n'))
  rw [toFiltration_eq_ultralimit, toFiltration_eq_ultralimit]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.compatible_iff_inner_add_eq_zero _).1 (level i m).2).symm)
end UltralimitFiltrationExtension

theorem exists_filtrationPair_extension (O : AdmissibleData K (finitaryGL p)) (Q : VectorFiltrationSystem O.a) (hQ : Q.NonposPairingOfSwapFixed) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (P : EquivariantFiltrationPair O'.a), (∀ v ≠ 0, P.F v = d.toFiltration3 (Q.F v)) ∧
      ∀ G : EquivariantFiltrationPair O.a, Q.CompatibleWith G → ∃ G' : EquivariantFiltrationPair O'.a, d.MapsBasePair G G' ∧ EquivariantFiltrationPair.Compatible3 G' P := by
  obtain ⟨T⟩ := exists_ultralimitFiltrationExtension hQ
  refine ⟨T.Ω, T.d, (T.filtrationPairAxioms hQ).toPair, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨hOpposite, hCancelH⟩ := T.eval_pairing_cancels hQ G.isOpposite_base (cancelsAt_zero_basis hG)
  have hCancelF := fun i => (map_cancellation_and_gram T.d.toDimensionPreservingMap hOpposite (cancelsAt_zero_basis hG i)).1
  exact ⟨G.map T.d hOpposite, EquivariantFiltrationPair.mapsBasePair_of_preservesOpposite T.d hOpposite, EquivariantFiltrationPair.Compatible3.symm ⟨hCancelF 0, hCancelH 0, hCancelF 1, hCancelH 1⟩⟩

end AuxiliaryTheory.PrimeCoordinates.Top
