/- Reading edition
Transfers reduction specifications from the finiteness branch to the descent branch and
shows that equivalent term models share point, integrality and stabilizer properties
through an induced ring map.
-/

import P.PureShimura.M.ModelReductionAndFrobeniusLiftSpecs
import P.PureShimura.G.GoodReductionIntermediateStatements
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings
import P.PureShimura.C.CongruenceReductionSeparation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.IsRelated2
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius

theorem pairModel_property (h : PureShimura2.isBoundedMeasurable2.KummerInertiaRootGeneration) : Lattice3.isBoundedMeasurable2.KummerInertiaRootGeneration := fun T m V p g A l => h T m V p g A ⟨l.1, l.2.1, l.2.2⟩
theorem hkBound6 (h : PureShimura2.isBoundedMeasurable2.LevelTransport) : Lattice3.isBoundedMeasurable2.LevelTransport := h
theorem exists_bounded_algebraic_lift (h : PureShimura2.isBoundedMeasurable2.ModelTransitionBounds) : Lattice3.isBoundedMeasurable2.ModelTransitionBounds := h
theorem full_model_reduction_transfer (h : PureShimura2.isBoundedMeasurable2.FullModelReductionAbove) : Lattice3.isBoundedMeasurable2.FullModelReductionAbove := h
theorem full_model_reduction_of_tower (h : ReductionDenominatorBound) : PureShimura2.isBoundedMeasurable2.FullModelReductionAbove := fun T m c => by
  obtain ⟨K, π, s, d, H⟩ : ∃ K₀ π s, m.IsLinearlyDisjoint K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
    m.IsLinearlyDisjoint K ∧ ForAlmostAllPrimes fun p V => m.Good V K π s p := by first | exact h T m c | exact h T m
  obtain ⟨-, N, hNSpec, a⟩ := H K le_rfl d.1
  exact ⟨N, hNSpec, fun p hp nd V lt => ⟨hp, K, π, s, d, a p hp nd V lt⟩⟩
theorem of_algebraic_integer_galois (c : F.hTwoLeC) : PureShimura2.isBoundedMeasurable2.LevelThreeActsFreely := fun _ _ h _ hy e => PureShimura2.scaleFactor5.ChartAssembly.linear_combination_not_torsion c h hy e
variable {T T' : AuxiliaryBounds} {m : T.termModel} {m' : T'.termModel} {V : ValuationSubring ℂ}
theorem derive_analytic_dimension_bound {n : ℕ} (h : n = T.n) (I : Fin (n + 1) → m.κ) (τ : T.R →ₐ[AlgNumbers] MvPowerSeries (Fin (n + 1)) ℂ) {x : T.X} (pt : m.CoordinateFamily V x)
    (c : ∃ c ∈ m.χ, V.valuation (T.ev x (m.generatorMonomial c * (m.z (I 0) * m.J fun b => I (b.cast (congrArg (· + 1) h.symm))))) = 1)
    (t : ∀ f, constantCoeff (τ f) = T.ev x f) (t' : ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b) {f : T.R}
    (H : ∀ y I τ, IsGoodPoint4 m V y I τ → rescaleRange V (τ f)) : rescaleRange V (τ f) := by
  subst h; exact H x I τ ⟨pt, c, t, t'⟩
variable (e : Ext m m')
theorem degree_le_of_bounded_shear (c : m'.κ →₀ ℕ) : m'.generatorMonomial c = e.r (m.generatorMonomial (c.mapDomain e.κ)) := by
  rw [termModel.generatorMonomial, termModel.generatorMonomial, Finsupp.prod_mapDomain_index_inj e.κ.injective, map_finsuppProd]
  simp only [map_pow, e.hFinMod.1]
theorem mapDomain_symm_mapDomain (c : m.κ →₀ ℕ) : (c.mapDomain e.κ.symm).mapDomain e.κ = c := by
  rw [← Finsupp.mapDomain_comp, e.κ.self_comp_symm, Finsupp.mapDomain_id]
theorem point2 (y : T'.X) : m'.CoordinateFamily V y ↔ m.CoordinateFamily V (e.x y) := by
  simp only [termModel.CoordinateFamily, degree_le_of_bounded_shear e, e.hFinMod.1, (e.act y).2.2, e.hFinMod.2.2.1]
  exact and_congr (e.κ.forall_congr_right (q := fun i => T.ev (e.x y) (m.z i) ∈ V))
    ⟨fun ⟨c, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨c.mapDomain e.κ.symm, by rwa [mapDomain_symm_mapDomain]⟩⟩
theorem up {f : T.R} (h : f ∈ m.A V ⊤) : e.r f ∈ m'.A V ⊤ :=
  m.aLeM (S := (m'.A V ⊤).comap e.r.toRingHom) (fun c h => by
    show e.r _ ∈ m'.A V ⊤; rw [AlgHom.commutes]; exact m'.algebraMap_mem5 h) (fun i => by
    show e.r _ ∈ m'.A V ⊤; rw [← e.κ.apply_symm_apply i, ← e.hFinMod.1]; exact m'.z_mem2 V _) h
theorem dropUnit {f : T'.R} (h : f ∈ m'.A V ⊤) : ∃ a ∈ m.A V ⊤, e.r a = f :=
  m'.aLeM (S := (m.A V ⊤).map e.r.toRingHom) (fun c h => ⟨_, m.algebraMap_mem5 h, e.r.commutes c⟩)
    (fun i => ⟨_, m.z_mem2 V _, (e.hFinMod.1 i).symm⟩) h
def levelA (V : ValuationSubring ℂ) : m.A V ⊤ →+* m'.A V ⊤ := (e.r.toRingHom.comp (Subring.subtype _)).codRestrict _ fun a => up e a.2
theorem rho2 (η : T'.G) (f : T.R) : T'.ρ η (e.r f) = e.r (T.ρ (e.g η) f) := eq_of_agree_on_eigenvectors fun y => by
  rw [ev_rho, (e.act _).2.2, (e.act _).2.2, ev_rho, (e.act y).2.1, map_inv]
theorem mem_fixed_bot {T : AuxiliaryBounds} (f : T.R) : f ∈ T.fixedPoints ⊥ := fun g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
theorem restrictedStabilizer {η : T'.G} (h : m.EquivariantBasisChanges V m (e.g η)) {f : T'.R} (i : f ∈ m'.B V ⊥) : T'.ρ η f ∈ m'.B V ⊥ :=
  m'.mem_integral_iff.2 ⟨mem_fixed_bot _, m'.isIntegral_map (T'.ρ η : T'.R →+* T'.R) (fun a ha => by
    obtain ⟨a, b, rfl⟩ := dropUnit e ha
    show IsIntegral _ (T'.ρ η _)
    rw [rho2]
    exact (m.mem_integral_iff.1 ((h.1 a).2 (m.A_top_le_B bot_le b))).2.map_of_comp_eq (levelA e V) e.r.toRingHom rfl) (m'.mem_integral_iff.1 i).2⟩
theorem exists_dual_derivations9 : extension_transfers_reduction_props := fun T T' m m' e V _ _ _ => by
  refine ⟨point2 e, fun h i => ?_, fun Δ => ⟨fun k η hη => ⟨⟨fun f => ⟨fun i => ?_, restrictedStabilizer e (k _ hη).1⟩, fun y => ?_⟩,
    fun y I τ c i => ?_⟩, fun y d a v => ?_⟩⟩
  · obtain ⟨N, a, s⟩ := h (e.κ i)
    refine ⟨N, fun c => levelA e V (a (c.mapDomain e.κ)), ?_⟩
    rw [e.hFinMod.1, ← map_pow, s, map_sum]
    refine (Finset.sum_nbij' (·.mapDomain e.κ) (·.mapDomain e.κ.symm) (fun c h => (e.hFinMod.2.2.1 c).1 h)
      (fun c h => (e.hFinMod.2.2.1 _).2 (by rwa [mapDomain_symm_mapDomain])) (fun c _ => ?_) (fun c _ => mapDomain_symm_mapDomain e c) fun c _ => ?_).symm
    · rw [← Finsupp.mapDomain_comp, e.κ.symm_comp_self, Finsupp.mapDomain_id]
    · rw [map_mul, ← degree_le_of_bounded_shear]; rfl
  · have := restrictedStabilizer e (k _ ((Δ.comap e.g.toMonoidHom).inv_mem hη)).1 i
    rwa [← rho_mul_apply, inv_mul_cancel, map_one] at this
  · rw [point2 e, point2 e, (e.act y).2.1]; exact (k _ hη).1.2 _
  · rw [e.hFinMod.1, rho2]
    obtain ⟨p, ⟨b, hb, v⟩, t, t'⟩ := c
    refine derive_analytic_dimension_bound e.n (fun b => e.κ (I b)) (τ.comp e.r) ((point2 e y).1 p) ⟨_, (e.hFinMod.2.2.1 b).1 hb, ?_⟩
      (fun f => (t _).trans ((e.act y).2.2 f)) (fun b => ?_) fun y I τ c => (k _ hη).2 y I τ c _
    · rwa [logHeight2, degree_le_of_bounded_shear e, e.hFinMod.1, e.hFinMod.2.2.2, ← map_mul, ← map_mul, (e.act y).2.2] at v
    · rw [← (e.act y).2.2, AlgHom.comp_apply, ← e.hFinMod.1, t']
  · obtain ⟨_, ha⟩ := a
    obtain ⟨a, b, rfl⟩ := dropUnit e ha
    have le : m.toFamily2 V ⊤ ≤ (m'.toFamily2 V ⊤).comap (levelA e V) := Ideal.span_le.2 (by
      rintro c ⟨q, h, h'⟩; exact Ideal.subset_span ⟨q, h, (congrArg e.r h').trans (e.r.commutes q)⟩)
    refine le (d ⟨a, b⟩ fun η hη t ht => ?_)
    have := v (e.g.symm η) (show e.g _ ∈ Δ by rwa [MulEquiv.apply_symm_apply]) t ht
    rwa [(e.act _).2.2, (e.act _).1, (e.act _).2.1, MulEquiv.apply_symm_apply] at this

end PureShimura2.Lattice3.IsRelated2
