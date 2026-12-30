import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Composition

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology
open SemidirectProduct (inr rightHom)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

variable {K : Type} [Field K] [NumberField K] {M : Model} {A : ArchFamily} {d : ℕ}

theorem fam_congr (M : Model) {γ δ : Sys K} (w : IsWeaklyAutomorphic γ) (e : γ =ᶠ[cofinite] δ) {p : Nat.Primes} (t : K →+* PadicAlgCl p) : M.fam t δ = M.fam t γ := by
  obtain ⟨φ, h⟩ := (M.aut K γ).1 w
  rw [(liftingCondition M).well K φ γ h, (liftingCondition M).well K φ δ ((((liftingCondition M).rules K).2.2.1.congr φ γ δ h).2 e)]

def bare (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] : Datum K N where
  ι := Empty
  E _ := K
  X _ := Empty
  act i := i.elim
  em i := i.elim
  embeddingEquivariant i := i.elim
  f i := i.elim
  δ i := i.elim
  has i := i.elim

theorem sum_of (fu : Functorial M.fam) (fi : FunctorialInf A) (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (r : Gal(N/K) →* UnitaryMatrixGroup₂ d) :
    ∃ (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ ∧ Y.rank = d ∧ (∀ v a, Y.HasIsobaricSatakeParameters v a ↔ Fits r v a) ∧
    (∀ (Q : Pl N) (j : ℕ) (C : Finset Gal(N/K)), 0 < j → (∀ σ, σ ∈ C ↔ IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ) → C.card * FunctorialLifts₂.ps j (lr γ (Q.under (𝓞 K))) = ∑ σ ∈ C, (r σ).val.trace) ∧
    (∀ δ, Has Y δ → Compatible M.fam A (fun σ => (r σ).val.trace) δ) ∧ ∀ l, HasIsobaricInfinitesimalCharacter₂ γ l → l = fun _ => Multiset.replicate d 0 := by
  have c : IsContinuousOnDual (r.comp rightHom : (bare K N).L →* UnitaryMatrixGroup₂ d) := continuous_const (y := r 1)
  obtain ⟨Y, γ, hY, rk, s, fa, inf, ex⟩ := (fu K N (bare K N)).2 d _ c
  have F := s_fr K N
  have api := ((liftingCondition M).rules K).1
  have s' : ∀ (Q : Pl N) σ, IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) σ → ∀ b, Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) b ↔ b = (r σ).val.charpoly.roots ∧ ∀ τ, IsFr Q 1 τ → r τ = 1 :=
    fun Q σ h => s Q (fun i => i.elim) (inr σ) (fun i => i.elim) ⟨by rw [pow_one]; exact h, fun i => i.elim⟩
  refine ⟨Y, γ, hY, rk, fun v a => ⟨?_, fun h => ?_⟩, fun Q j C hj hC => fa Q (fun i => i.elim) j C inr (fun i => i.elim) hj hC fun σ h => ⟨⟨(hC σ).1 h, fun i => i.elim⟩, rfl⟩,
    fun δ hδ => ⟨fun p e g σ h => ?_, fun e w σ h => (fi K N _ d _ Y δ c hδ s e w).2 (inr σ) ⟨h, fun i => i.elim⟩⟩, fun l hl => funext fun τ => s_ex.auxiliaryMapInjective (funext fun ζ => ?_)⟩
  · rintro h Q rfl g
    exact ⟨(F.ex Q).elim fun σ k => ((s' Q σ k a).1 h).2 g, fun k => ((s' Q g k a).1 h).1.symm⟩
  · obtain ⟨Q, rfl⟩ := F.onto v
    obtain ⟨σ, k⟩ := F.ex Q
    exact (s' Q σ k a).2 ⟨((h Q rfl σ).2 k).symm, fun τ => (h Q rfl τ).1⟩
  · have a := api.sat Y γ hY
    exact (congrFun (fam_congr M a.1 ((hY.2.and hδ.2).mono fun v x => (a.2 v _ x.1).symm.trans (a.2 v _ x.2)) _) g).trans ((ex p e).2 g (inr σ) ⟨h, fun i => i.elim⟩)
  · let := τ.toAlgebra
    obtain ⟨U, -, h⟩ := inf (fun i => i.elim) l (fun i => i.elim) hl (IsAlgClosed.lift : N →ₐ[K] ℂ).toRingHom ζ
    rw [show (IsAlgClosed.lift : N →ₐ[K] ℂ).toRingHom.comp (algebraMap K N) = τ from AlgHom.comp_algebraMap _] at h
    rw [tx, ← h, ← trace_eq_sum_roots_charpoly]
    show (r 1).val.trace = _
    simp [tx, LanglandsGroupStatements.ex]

theorem strongArtin (fu : Functorial M.fam) (fi : FunctorialInf A) (ws : CompletedRiemannHypothesisSystems K) (wf : CompletedRiemannHypothesisForms K)
    (cu : ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (d : ℕ) (r : Gal(N/K) →* UnitaryMatrixGroup₂ d) (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ → (∀ᶠ v in cofinite, Fits r v (γ v)) →
      (LanglandsGroupStatements.IsIrreducible fun σ => Unitary.toUnits (r σ)) → 0 < d → Y.r = 1) : StrongArtin M.fam A K := fun N _ _ _ _ d r => by
  obtain ⟨Y, γ, hY, rk, s, fa, co, inf⟩ := sum_of fu fi N r
  obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one K).2.2.1 Y γ hY.2
  obtain rfl := inf L hL
  replace cu := cu N d r Y γ hY (hY.2.mono fun v => (s v _).1)
  suffices ∃ T, Whole γ (∑ _τ : K →+* ℂ, Multiset.replicate d 0) T ∧ (Y.r = 1 → 2 ≤ d → T = 0) from
    this.elim fun T h => ⟨Y, γ, T, hY, rk, s, fa, co γ hY, hL, h.1, fun i => ⟨cu i, fun k => h.2 (cu i (by omega)) k⟩⟩
  by_cases h : Y.r = 1
  · obtain ⟨n, f, x⟩ := Y
    obtain rfl : n = 1 := h
    have hf : Par (f 0) (eventually_cofinite.1 hY.2).toFinset γ := fun v hv => by
      obtain ⟨b, hb, e⟩ : RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, f, x⟩ v (γ v) := by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h)
      have z : x 0 = 0 := hY.1 0
      rw [e]
      simpa [z] using hb 0
    obtain ⟨L, T, hL, -, W, -, p, -⟩ := wf _ _ _ hf
    obtain rfl := inf L hL
    have : (f 0).n = d := by simpa [RealIsobaricSum.rank] using rk
    exact ⟨T, W, fun _ k => p.resolve_right fun ⟨_, _, e, _⟩ => by omega⟩
  · exact (ws γ _ (((liftingCondition M).rules K).1.sat Y γ hY).1 hL).imp fun T W => ⟨W, fun k => absurd k h⟩

theorem factor (r : GaloisGroup K →ₜ* GL (Fin d) ℂ) (fin : (Set.range r).Finite) : ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : NumberField E) (_ : IsGalois K E)
    (r₀ : Gal(E/K) →* UnitaryMatrixGroup₂ d), (∀ σ, (r₀ (AlgEquiv.restrictNormalHom E σ)).val.trace = (r σ).val.trace) ∧ ∀ᶠ v in cofinite, ∀ a, HasPolynomial r v (pol a) → Fits r₀ v a := by
  obtain ⟨P, hP⟩ := unitarization_by_averaging _ d r.toMonoidHom fin
  let u : GaloisGroup K →* unitaryGroup (Fin d) ℂ :=
    ((Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp r.toMonoidHom)).codRestrict _ hP
  have uv : ∀ σ, (u σ).val = (P * r σ * P⁻¹).val := fun _ => rfl
  have u1 : ∀ σ, u σ = 1 ↔ r σ = 1 := fun σ => by
    rw [Subtype.ext_iff, uv]
    exact Units.val_eq_one.trans (by simp)
  have uc : ∀ σ, (u σ).val.charpoly = (r σ).val.charpoly := fun σ => by
    rw [uv, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
  have o1 : r ⁻¹' (Set.range r \ {1})ᶜ ∈ 𝓝 (1 : GaloisGroup K) :=
    ((fin.subset Set.sdiff_subset).isClosed.isOpen_compl.preimage r.continuous).mem_nhds (by simp)
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K _ _).1 o1
  have : NumberField E := NumberField.of_module_finite K E
  have : IsGalois K E := ⟨⟩
  let π : GaloisGroup K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have on : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective _
  have ker : π.ker ≤ u.ker := fun σ h => (u1 σ).2 (by
    rw [IntermediateField.restrictNormalHom_ker] at h
    simpa using hE h)
  obtain ⟨r₀, h₀⟩ : ∃ r₀ : Gal(E/K) →* unitaryGroup (Fin d) ℂ, ∀ σ, r₀ (π σ) = u σ :=
    ⟨π.liftOfSurjective on ⟨u, ker⟩, fun σ => π.liftOfRightInverse_comp_apply _ _ ⟨u, ker⟩ σ⟩
  have cm : ∀ σ (x : 𝓞 E), algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) (π σ • x) = σ • algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) x := fun σ x =>
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ E (x : E))
  have F := s_fr K E
  refine ⟨E, inferInstance, inferInstance, r₀, fun σ => ?_, F.unr.mono fun v un a h Q hQ g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · rw [h₀, trace_eq_sum_roots_charpoly, uc, ← trace_eq_sum_roots_charpoly]
  · rw [un Q hQ g hg, map_one]
  · obtain ⟨𝔓, h1, h2⟩ := abs_over E (AlgebraicClosure K) Q
    have h3 : 𝔓.LiesOver v.asIdeal := ⟨by rw [← Ideal.under_under (B := 𝓞 E), ← h2.over, ← hQ]; rfl⟩
    obtain ⟨σ, hσ⟩ := (s_abs K v).2 𝔓 h1.isPrime h3
    have dn : IsFr Q (Ideal.absNorm v.asIdeal) (π σ) := fun x => by
      rw [h2.over, Ideal.under, Ideal.mem_comap, map_sub, map_pow, cm]
      exact hσ _
    rw [mul_inv_eq_one.1 (un Q hQ _ (F.div Q _ _ _ hg dn)), h₀, uc, ← fac_pol]
    exact (h 𝔓 h1.isPrime h3 σ).2 hσ

theorem everywhere (c6 : ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], BaseChangeExists K E) {f : Form K} {S a} (hf : Par f S a) (r : GaloisGroup K →ₜ* GL (Fin d) ℂ)
    (fin : (Set.range r).Finite) (hr : ∀ᶠ v in cofinite, HasPolynomial r v (pol (a v))) (v) (hv : v ∉ S) : HasPolynomial r v (pol (a v)) := by
  obtain ⟨N, hN, rN⟩ := ArtinRepresentations₂.exists_pow r.toMonoidHom fin
  have n2 := cross_two v
  have c1 : 1 < (Ideal.absNorm v.asIdeal ^ N) ^ N := Nat.one_lt_pow hN.ne' (Nat.one_lt_pow hN.ne' n2)
  obtain ⟨M, _, _, _, _, s, ⟨ζ, hζ⟩, sN, h1, h2⟩ := LanglandsGroupStatements.s_fac unitarization_by_averaging s_abs s_fr K d r fin ((Ideal.absNorm v.asIdeal ^ N) ^ N - 1) (by omega)
  replace sN := sN N rN
  have A := s_fr K M
  have C := LanglandsGroupStatements.s_cross s_fr dirichletCharacterStep_holds s_rig K M c6 f _ _ hf d s ((hr.and h2).mono fun _ h => h.2 _ h.1)
  refine h1 v _ ?_
  rintro Q rfl
  obtain ⟨j, hj⟩ := Nat.sub_one_dvd_pow_sub_one (Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ N) N
  have one : ∀ g, IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) g → (s g).val.charpoly.roots = a (Q.under (𝓞 K)) := fun g hg => by
    simpa using C Q 1 N g (ζ ^ j) hv one_pos hN (sN g) (by rw [pow_one]; exact hζ.pow (by omega) (hj.trans (mul_comm _ _))) (by rwa [pow_one])
  refine fun g => ⟨fun hg => ?_, one g⟩
  obtain ⟨σ, hσ⟩ := A.ex Q
  have h := A.mul Q _ _ g _ one_pos hg (A.pow Q _ σ N (by omega) hσ)
  rw [one_mul] at h
  have e := C Q N N _ ζ hv hN hN (sN _) hζ h
  rw [map_mul, map_pow, sN, mul_one, ← one σ hσ] at e
  rw [← pow_one (s g), ArtinRepresentations₂.pow_eq_one_iff _ one_pos, e]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  rw [pow_one]
  exact (ArtinRepresentations₂.pow_eq_one_iff _ hN).1 (sN σ) w hw

theorem attached (fu : Functorial M.fam) (fi : FunctorialInf A) (c6 : ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], BaseChangeExists K E) (ir : ArtinIrreducible K)
    {f : Form K} {S a} (hf : Par f S a) (h : LanglandsGroupStatements.IsArtin a f.n) : ∃ r : GaloisGroup K →ₜ* GL (Fin f.n) ℂ, Attached M.fam A f a r := by
  obtain ⟨r, fin, hr⟩ := h
  refine ⟨r, fin, ir f S a r hf fin hr, fun v x hx => ?_, ?_⟩
  · have := everywhere c6 (S := S.erase v) (a := Function.update a v x) (f := f) (fun w hw => by
      rcases eq_or_ne w v with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]; exact hf w fun k => hw (Finset.mem_erase.2 ⟨n, k⟩)) r fin
      ((hr.and (eventually_cofinite_ne v)).mono fun w k => by rw [Function.update_of_ne k.2]; exact k.1) v (Finset.notMem_erase v S)
    rwa [Function.update_self] at this
  · obtain ⟨E, _, _, r₀, tr, fit⟩ := factor r fin
    obtain ⟨Y, γ, hY, -, s, -, co, -⟩ := sum_of fu fi E r₀
    obtain ⟨c1, c2⟩ := co a ⟨hY.1, (hr.and fit).mono fun v k => (s v _).2 (k.2 _ k.1)⟩
    exact ⟨fun p e g σ k => (c1 p (e.comp (algebraMap E _)) g _ fun x => (congrArg e (AlgEquiv.restrictNormal_commutes σ E x)).trans (k x)).trans (tr σ),
      fun e w σ k => (c2 (e.comp (algebraMap E _)) w _ fun x => (congrArg e (AlgEquiv.restrictNormal_commutes σ E x)).trans (k x)).trans (tr σ)⟩

theorem artinType (fu : Functorial M.fam) (fi : FunctorialInf A) (c6 : ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], BaseChangeExists K E) (ir : ArtinIrreducible K)
    (ev : ArtinEverywhere K) : HasArtin M.fam A K := fun f S _ hf hI =>
  have ⟨r, fin, h⟩ := ev f (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv⟩) hI
  attached fu fi c6 ir hf ⟨r, fin, S.eventually_cofinite_notMem.mono fun v hv => h v _ (hf v hv)⟩

open Link.Artin in
theorem quarter (fu : Functorial M.fam) (fi : FunctorialInf A) (c6 : ∀ (E : Type) [Field E] [NumberField E] [Algebra ℚ E], BaseChangeExists ℚ E) (ir : ArtinIrreducible ℚ)
    (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f) : LeastEigenvalueAtLevel M.fam A := fun n N χ l φ hφ hΔ => by
  obtain ⟨f, S, a, hn, hS, hf, hI, -, eul⟩ := s_ClassicalHecke_St_Cl1 n N χ l φ hφ
  have hl := (hI (algebraMap ℚ ℂ)).2
  have hN := hφ.2.1.2.1
  have l0 := (leastEigenvalue hC n N χ l φ hφ hΔ).1
  obtain ⟨k, hk, tor⟩ := (zeroCharacter hC f S a _ hf (by rw [show Multiset.replicate f.n (0 : ℂ) = l by rw [l0, hn]]; exact hl)).2
  obtain ⟨m, hm, hχ⟩ := dirichlet hN χ
  obtain ⟨g, hg⟩ := twists_and_conjugates_conjugation ℚ f
  obtain ⟨θ, hθ⟩ := every_place_dirichlet_statement ℚ N χ S hN fun v hv h => hv ((hS v).2 h)
  obtain ⟨e, -⟩ := rational_places_aux_one
  have : Infinite (Pl ℚ) := e.infinite_iff.1 inferInstance
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨t, -, ht, -⟩ := s_ExactTransfers_St_twI ℚ g θ (hθ v₀ hv₀).1.symm
  have hβ : Par t S fun v => (a v).map fun z => χ (Ideal.absNorm v.asIdeal) * conj z := fun v hv => by
    have := ht v _ _ (hg v _ (hf v hv)) (hθ v hv)
    simpa only [Multiset.map_map, Function.comp_def, mul_comm] using this
  have tn : t.n = n + 1 := by rw [← (hβ v₀ hv₀).1, Multiset.card_map, (hf v₀ hv₀).1, hn]
  have tor' : Torsion fun v => (a v).map fun z => χ (Ideal.absNorm v.asIdeal) * conj z := by
    refine ⟨k * m, Nat.mul_pos hk hm, (tor.and (facts hC hβ).unit).mono fun v ⟨h1, h2⟩ w hw => ?_⟩
    have h0 := h2 w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    rw [mul_pow, pow_mul', hχ _ fun h => by simp [h] at h0, pow_mul, ← map_pow, h1 z hz]
    simp
  have := attached fu fi c6 ir hβ (I.isArtin ((facts hC hβ).artin tor'))
  rw [tn] at this
  obtain ⟨r, hr⟩ := this
  refine ⟨l0, t, _, r, fun v hv => hβ v fun h => hv ((hS v).1 h), hr, fun p c hp hc => ?_⟩
  obtain ⟨v, -, hv, h⟩ := eul p c hp hc
  refine ⟨v, hv, ?_⟩
  rwa [show Ideal.absNorm v.asIdeal = p from Nat.cast_injective (R := ℝ) hv]

end GeneralLinearForms.MainTheorems₃
