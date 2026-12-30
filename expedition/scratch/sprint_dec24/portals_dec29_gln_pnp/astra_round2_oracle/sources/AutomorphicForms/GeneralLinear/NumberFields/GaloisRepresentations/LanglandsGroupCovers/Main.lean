import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupCovers.Statement

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Lie (S3)
open QuaternionForms.Weil.Numbers (res mem_place res_apply)
open Automorphic (ind)
open Automorphic.Curve (extend)
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Langlands.Cover
section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

variable {L₀ : Lin} [World L₀] [Integers.Large L₀] {Θ : Integers.Theta L₀} {Z : Flow} {N : Integers.Cover Θ Z} {ι : RealWeilGroup →ₜ* Z}

structure Built (N : Integers.Cover Θ Z) (ι : RealWeilGroup →ₜ* Z) {M : Model} (P : RealPlace M) (f : M.Z ≃ₜ* Z) : Prop where
  weak : Weak M
  pos_j_eq_deg_mul_log : ∀ p g, M.Z.pos (M.j p g) = QuaternionForms.WeilGroup.deg g.1 * Real.log p
  ipos : ∀ w, M.Z.pos (P.ι w) = QuaternionForms.WeilReal.pos w
  pos : ∀ z, Z.pos (f z) = M.Z.pos z
  real : ∀ w, f (P.ι w) = ι w
  ker : ∀ z, M.gal z = 1 ↔ z ∈ connectedComponent (1 : M.Z)
  gal : ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ p : Nat.Primes in cofinite, ∀ z, IsFrobenius N p (f z) → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * M.gal z ∈ U
  frob : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (π : Z →ₜ* G), Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite, ∀ g : LG p,
    (QuaternionForms.WeilGroup.deg g.1 = 0 → π (f (M.j p g)) = 1) ∧ (QuaternionForms.WeilGroup.deg g.1 = 1 → ∀ θ, IsFrobenius N p θ → IsConj (π θ) (π (f (M.j p g))))
  move : ∀ (K : Type) [Field K] [NumberField K] (Λ : Labels N K), ∃ (y : M.Z) (c : M.H K →ₜ* Λ.group), Function.Surjective c ∧ (∀ x, (c x : Z) = f (y * x * y⁻¹)) ∧
    ∀ (n : ℕ) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ) (α : Sys K), FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α → ∀ φ : C(M.H K, ℂ), (∀ u, φ u = (ρ (c u)).val.trace) → M.Tr φ α

omit [Integers.Large L₀] in
theorem tr_of {K : Type} [Field K] [NumberField K] {Λ : Labels N K} {n : ℕ} {ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ} {α : Sys K} (a : FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α)
    (φ : C(Λ.group, ℂ)) (h : ∀ u, φ u = (ρ u).val.trace) : TraceMatchesFrobenius Λ.IsFrob φ α :=
  ⟨⟨n, Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun u => (h u).symm⟩⟩, a.mono fun v a u hu j => by rw [h, ← a u hu, map_pow, FunctorialLifts₂.ps, uni_pow]⟩

theorem aut_of (hA : IsAbsolute N) {K : Type} [Field K] [NumberField K] (Λ : Labels N K) (γ : Sys K) : Represents Θ γ ↔ ∃ φ, TraceMatchesFrobenius Λ.IsFrob φ γ := by
  refine ⟨fun r => ?_, fun ⟨φ, ⟨d, hd⟩, hγ⟩ => ?_⟩
  · obtain ⟨d, ρ, hρ⟩ := (r.absolute hA).2 Λ
    exact ((s_tr K _ (Link.level hA Λ)).par d ρ γ hρ).imp fun _ => And.left
  · obtain ⟨α, r, hα⟩ := FormsAsCovers.Close.exists_represents Λ hd
    exact r.congr <| ((Λ.eventually_exists.and hα).and hγ).mono fun v ⟨⟨⟨u, hu⟩, a⟩, b⟩ => Mod.ps_inj fun j => (a u hu j).symm.trans (b u hu j)

theorem shifts (hι : FiniteCoverTheory.IsInfinite N ι) {K : Type} [Field K] [NumberField K] (Λ : Labels N K) (api : LocalRootRules K) (apiQ : LocalRootRules ℚ) (wt : AllWeakTransfers) {φ γ} (t : TraceMatchesFrobenius Λ.IsFrob φ γ) (w : IsWeaklyAutomorphic γ) :
    ∃ μ, FiniteCoverTheory.HasShifts (fun w => ind φ (ι w)) μ ∧ CompletedInductionHasShifts γ μ := by
  obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce Λ t
  obtain ⟨π, c, eπ⟩ := Automorphic.isChar_iff.1 hn
  obtain ⟨μ, hμ, cp⟩ := (hι.completes (.of_forall (isFrobenius_frob _))).out ⟨π, c⟩
  obtain ⟨wa, -⟩ := ((inverseRootsTwistInduction_holds K).2 api).2 apiQ (wt ℚ K).1 γ w
  obtain ⟨_, u⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr ℚ).tm _ wa
  refine ⟨μ, by rw [← eψ]; exact (funext fun w => eπ (ι w)) ▸ hμ, hμ.re_nonneg, _, cp, ?_⟩
  filter_upwards [fr, (s_deg (dirichletMeanRulesImplication_holds s_chr) ℚ).evP _ u] with p a u v hv
  refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => by simpa using s_uni _ _ 0 h) fun h => by simpa using (u v hv).2 0 h) fun j hj => ?_
  refine (uni_pow _ j).trans (Eq.trans ?_ ((a ⟨j, hj⟩).trans (((inverseRootsTwistInduction_holds K).1 γ p ⟨j, hj⟩).symm.trans (Mod.sm_eq_ps_of_mem_asIdeal _ hv j))))
  rw [← eπ, map_pow]; rfl

theorem built (us : St_usual) (me : St_mean) (wt : AllWeakTransfers) (h : ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧
    ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L), Equipped L → ∀ α : Sys K, Represents Θ α ↔ IsWeaklyAutomorphic α)
    (np : ∀ (K : Type) [Field K] [NumberField K], FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : Labels N K, Link.InfinitePlacesLabelled Λ ι)
    (hE : Equipped L₀) (hA : IsAbsolute N) (hI : FiniteCoverTheory.IsInfinite N ι) : ∃ (M : Model) (P : RealPlace M) (f : M.Z ≃ₜ* Z), Built N ι P f := by
  obtain ⟨L, _, _, _, S, hE, mo, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  have hι : FiniteCoverTheory.IsInfinite S.E.toCover ι := hI.map (FiniteCoverTheory.Join.symm_id mo)
  obtain ⟨_, j, e, je, pos_j_eq_deg_mul_log, jfr, eqn⟩ := us L Z S hE
  choose X XT X1 XF using fun p : Nat.Primes => s_one p
  have lab (K : Type) [Field K] [NumberField K] : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (ε : k ≃+* K) (Λ : Labels S.E.toCover K), S.FrobeniusCompatibleLabels ε Λ :=
    let ε : K ≃+* (IsAlgClosed.lift : K →ₐ[ℚ] Qbar).fieldRange := (AlgEquiv.ofInjectiveField _).toRingEquiv
    have := NumberField.of_ringEquiv _ _ ε
    ⟨_, this, ε.symm, nm K _ _⟩
  choose k _ ε Λ hΛ using lab
  have api (K : Type) [Field K] [NumberField K] := s_lr K fun g => ((h K).1.1 g).2.2.2.1
  have aut (K : Type) [Field K] [NumberField K] (γ : Sys K) : IsWeaklyAutomorphic γ ↔ ∃ φ, TraceMatchesFrobenius (Λ K).IsFrob φ γ := ((h K).2 L S.Θ hE γ).symm.trans (aut_of S.absolute (Λ K) γ)
  choose b hb using fun (K : Type) [Field K] [NumberField K] => np K hE S.absolute hι (Λ K)
  refine ⟨⟨Z, S.T.galois, S.T.toFrobenius.5, j, e, je, fun K _ _ => (algebraMap (k K) Qbar).comp (ε K).symm.toRingHom, fun K _ _ => (Λ K).group,
    fun K _ _ z => ((hΛ K).1 z).trans (ε K).symm.surjective.forall, fun K _ _ => (Λ K).2, fun K _ _ => (Λ K).IsFrob, fun K _ _ => (Λ K).eventually_exists,
    fun K _ _ => Mod.frobenius (hΛ K), fun K _ _ φ d hd => (FormsAsCovers.Close.exists_represents (Λ K) hd).imp fun _ a => ⟨⟨d, hd⟩, a.2⟩, aut,
    fun K _ _ φ γ t p w hw => ?_, fun K _ _ => (h K).1, wt⟩, ⟨ι, b, fun K _ _ φ γ l t hl x ζ => ?_, fun K _ _ φ γ t => ?_⟩,
    .refl _, fun K _ _ _ _ _ a b => ind_eq_of (Λ K) a b, pos_j_eq_deg_mul_log, hι.choose_spec.2.pos, fun _ => rfl, fun _ => rfl, FiniteCoverTheory.Join.galois_eq_one_iff (FiniteCoverTheory.FiniteCovers.out S),
    fun _ u => FiniteCoverTheory.Join.eventually_galois mo u, fun G _ _ _ _ _ π ns => ?_, fun K _ _ Λ' => ?_⟩
  rotate_right 2
  · filter_upwards [jfr G π ns, mo.frobenius π ns] with p ⟨h0, h1⟩ h2 g
    refine ⟨h0 g, fun d θ hθ => IsConj.trans ?_ (h1 g d)⟩
    obtain ⟨x, hx⟩ := h2 θ _ hθ (isFrobenius_frob S.E.toCover p)
    exact isConj_iff.2 ⟨π x, by rw [← map_inv, ← map_mul, ← map_mul]; exact hx.symm⟩
  · obtain ⟨y, c, s, eq, same⟩ := FiniteCoverTheory.Join.exists_relabel mo Λ' (Λ K)
    exact ⟨y, c, s, eq, fun n ρ α a φ hφ => tr_of (same a) φ hφ⟩
  rotate_left
  · obtain ⟨⟨d, hd⟩, hγ⟩ := t
    obtain ⟨ρ, c, eρ⟩ := Automorphic.isChar_iff.1 hd
    have m : x⁻¹ * ι (eW ζ) * x ∈ (Λ K).group := by simpa using FiniteCoverTheory.Join.conj_mem (Λ K).2 (ι.comp FiniteCoverTheory.toWeil) x⁻¹ (expUnit₃ ζ)
    have := hb K d ⟨ρ, c⟩ γ l (hγ.mono fun v a u hu => Mod.ps_inj fun j => (uni_pow _ j).trans <| by
      rw [← a u hu j, ← eρ, map_pow]; rfl) hl x ζ ⟨_, m⟩ rfl
    rw [tx, ← this, Automorphic.Curve.extend, dite_eq_left m, ← eρ]
    exact (by simpa using (uni_pow (ρ ⟨_, m⟩) 1).symm : (ρ ⟨_, m⟩).val.trace = (ρ ⟨_, m⟩).val.charpoly.roots.sum)
  · exact shifts hι (Λ K) (api K) (api ℚ) wt t ((aut K γ).2 ⟨φ, t⟩)
  obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) t
  obtain ⟨tr, fr'⟩ := Mod.isLogDerivTerms_and_eventually_eq_frobenius pos_j_eq_deg_mul_log jfr eqn XT X1 XF hn
  obtain ⟨wa, li⟩ := ((inverseRootsTwistInduction_holds K).2 (api K)).2 (api ℚ) (wt ℚ K).1 γ ((aut K γ).2 ⟨φ, t⟩)
  rw [← eψ, ← li]
  refine me p (X p) (XF p) (ψ.comp (j p)) n _ (hn.comp (j p).toMonoidHom (j p).continuous) ?_ fun m => ?_
  · obtain ⟨_, _, -, -, po⟩ := (api ℚ).ex _ wa w
    simpa using po 0
  · exact (s_cmp s_refl (api ℚ) _ _ wa tr ((fr.and fr').mono fun p a m => ((a.2 m).trans (a.1 m)).trans ((inverseRootsTwistInduction_holds K).1 γ p m).symm) p m).trans (Mod.sm_eq_ps_of_mem_asIdeal _ hw m)


variable {M : Model} {dg : St_deg} {P : RealPlace M} {e : Qbar →+* ℂ} {he : ∀ w a, e (M.gal (P.ι w) a) = ac w (e a)} {f : M.Z ≃ₜ* Z}

theorem ws (p : Nat.Primes) (w) (c) : (datum dg P e he).w p (res (M.e p).toRatAlgHom w) * (datum dg P e he).s p c = M.j p (w, S3.equivSU2.symm c) := by
  change wOf M p _ * M.j p (1, _) = _
  rw [wOf_res M dg, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]; rfl

theorem same (b : Built N ι P f) : Same N ι (datum dg P e he) f := by
  refine ⟨fun p σ n c h => ?_, b.ker, b.gal, fun G _ _ _ _ _ π ns => (b.frob G π ns).mono fun p k σ c => ⟨fun h => ?_, fun h => ?_⟩, fun u w => ⟨fun k => ?_, fun k => ?_⟩⟩
  · obtain ⟨w, rfl, rfl⟩ := of_deg dg h
    rw [ws, b.pos, b.pos_j_eq_deg_mul_log]
  · obtain ⟨w, d, rfl⟩ := of_deg dg h
    rw [ws]; exact (k _).1 d
  · obtain ⟨w, d, rfl⟩ := of_deg dg h
    rw [ws]; exact (k _).2 d
  · obtain rfl : w = bar u := Subtype.ext (Units.ext k)
    exact b.real _
  · obtain rfl : w = quaternionJ₃ := Subtype.ext (Units.ext k)
    exact b.real _

section
variable {D : LocalLanglandsTheory.Datum} {f : D.Z ≃ₜ* Z} {K : Type} [Field K] [NumberField K] {Λ : Labels N K} {n : ℕ} (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ) {ε : K →+* Qbar}

theorem dual_trace {z} (m : f z ∈ Λ.group) : conj (dual D f ρ z).trace = (ρ ⟨_, m⟩).val.trace := by
  rw [dual, dite_eq_left m]
  simp [Matrix.trace]

theorem trace_of {z t} (m : f z ∈ Λ.group) (h : t = conj (dual D f ρ z).trace) : Trace D f ρ z t := ⟨⟨_, m⟩, rfl, h.trans (dual_trace ρ m)⟩

theorem isRep (h : ∀ z, D.H ε z ↔ f z ∈ Λ.group) : D.IsRep ε (dual D f ρ) := by
  have v (z) (k : f z ∈ Λ.group) : dual D f ρ z = (ρ ⟨_, k⟩).val.map conj := dite_eq_left k
  refine ⟨?_, fun a b ha hb => ?_, fun a ha => ?_, ?_⟩
  · rw [v 1 (by simp), show (⟨f 1, by simp⟩ : Λ.group) = 1 from Subtype.ext (map_one f), map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [h] at ha hb
    rw [v a ha, v b hb, v _ (map_mul f a b ▸ mul_mem ha hb), ← Matrix.map_mul, ← Submonoid.coe_mul, ← map_mul ρ]
    exact congrArg (fun x => (ρ x).val.map conj) (Subtype.ext (map_mul f a b))
  · rw [v a ((h a).1 ha)]
    have := congrArg (fun X : LocalLanglandsTheory.Mat n => X.map conj) (Matrix.mem_unitaryGroup_iff'.1 (ρ ⟨_, (h a).1 ha⟩).2)
    simp only [Matrix.map_mul] at this
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : {z : D.Z | D.H ε z} => (ρ ⟨f z, (h _).1 z.2⟩).val.map conj :=
      (continuous_subtype_val.comp (ρ.continuous.comp (Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _))).matrix_map Complex.continuous_conj
    exact this.congr fun z => (v _ _).symm
end

theorem restricts {A : ArchFamily} (b : Built N ι P f) (fd : AsaiModelHypotheses M) (nt : P.Natural) (hb : ∀ (K : Type) [Field K] [NumberField K] (x : M.Z) a, P.b K x a = e (M.gal x (M.ε K a))) (g : P.Gives A)
    (a : ∀ (K : Type) [Field K] [NumberField K], IsArch (A (K := K))) (uR : EndRec) (uA : ArchUnique) (K : Type) [Field K] [NumberField K] (Λ : Labels N K) :
    ∃ ε : K →+* Qbar, (∀ z, (datum dg P e he).H ε z ↔ f z ∈ Λ.group) ∧
      ∀ (n : ℕ) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ) (α : Sys K), FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α → Restricts (datum dg P e he) f ρ M.e ε α := by
  obtain ⟨y, c, s, eq, tr⟩ := b.move K Λ
  obtain ⟨ε, hy⟩ : ∃ ε : K →+* Qbar, ∀ a, M.gal y (M.ε K a) = ε a := ⟨(M.gal y : Qbar →+* Qbar).comp (M.ε K), fun _ => rfl⟩
  have H (z : M.Z) : (datum dg P e he).H ε z ↔ f z ∈ Λ.group := by
    rw [H_iff hy]
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have := (c ⟨_, m⟩).2
      rw [eq] at this
      simpa [mul_assoc] using this
    · obtain ⟨x, hx⟩ := s ⟨_, m⟩
      obtain rfl : y * x * y⁻¹ = z := f.injective ((eq x).symm.trans (congrArg Subtype.val hx))
      simp [mul_assoc]
  refine ⟨ε, H, fun n ρ γ ev => ?_⟩
  have r := isRep (D := datum dg P e he) (f := f) ρ H
  obtain ⟨φ, h⟩ := exists_isConjugateDualCharacter hy r
  have t : M.Tr φ γ := tr n ρ γ ev φ fun u => (h.2 u).trans ((dual_trace (D := datum dg P e he) ρ ((H _).1 (H_conj hy u))).trans (congrArg (fun x => (ρ x).val.trace) (Subtype.ext (eq u).symm)))
  have wa := (M.aut K γ).2 ⟨φ, t⟩
  refine ⟨((fd.rules K).1.full γ wa).imp fun _ => And.left, fun Y hY => ⟨attached_of hy fd h r t hY, fun v x s => (unr_iff hy fd h v _).2 fun _ _ o => good fd t hY o s⟩,
    fun (x : M.Z) => ⟨fun R i p c σ fx k => ?_, fun A' i u w => ⟨fun k => ?_, fun k m => ?_⟩⟩⟩
  · obtain rfl : res (io M p x) c.1 = σ := AlgEquiv.ext fun z => (io M p x).injective ((res_apply _ _ z).trans (k z).symm)
    have m : c ∈ CompletionLanglandsSubgroup (tt ε p x) := (mem_fixer_iff_restriction_fixes _ c).2 fx
    obtain ⟨R₀, -, u⟩ := uR
    rw [loc_eq]
    refine trace_of (D := datum dg P e he) (f := f) ρ ((H _).1 (H_loc hy fd x m)) ((((u K).2.2.2 R i p _ γ wa c m).trans ((u K).2.2.2 _ fd.isRec p _ γ wa c m).symm).trans ?_)
    exact (congrFun (fd.well K φ γ t p _) c).trans (h.loc dg P he hy fd x m)
  · obtain rfl : w = bar u := Subtype.ext (Units.ext k)
    have m := (H_arch (dg := dg) (he := he) hy (hb K) nt x _).2 fun o => absurd o (inner_bar u)
    rw [uA K A' _ i (a K) _ γ wa]
    exact trace_of (D := datum dg P e he) (f := f) ρ ((H _).1 m) (arch hy (hb K) g h t x _ m)
  · obtain rfl : w = quaternionJ₃ * bar u := Subtype.ext (Units.ext k)
    have m := (H_arch (dg := dg) (he := he) hy (hb K) nt x (quaternionJ₃ * bar u)).2 fun _ => (H_arch hy (hb K) nt x quaternionJ₃).1 m outer_j
    have q := arch hy (hb K) g h t x _ m
    rw [map_mul] at m q
    rw [uA K A' _ i (a K) _ γ wa]
    exact trace_of (D := datum dg P e he) (f := f) ρ ((H _).1 m) q
end

open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.MainTheorems₃ in
theorem oneGroup : AdelicTransferComparison.Transfers → OneGroup := fun t => by
  obtain ⟨-, -, -, R, A₀, Pm⟩ := MainTheorems₃.partial_all_number_fields_of_transfers t
  refine ⟨Pm.group, ⟨R, Pm.parameters.1⟩, fun K _ _ => ⟨_, (Pm.parameters.2.2 K).1⟩, fun L _ _ Θ Z N ι hE hA hI => ?_⟩
  have pot := MainTheorems₃.potential t
  have o := analytic t
  have e := (conclusionsOfTransfersAndPotential₂ t pot).2.2.2
  obtain ⟨M, P, f, b⟩ := built s_usual s_mean (AdelicTransferComparison.toBoth t).2 (base t pot) (fun K _ _ _ _ _ _ _ _ _ hE hA hι Λ => ((e K).2.1.1 hE hA hι Λ).1) hE hA hI
  obtain ⟨G⟩ := frame t pot
  have h := liftingCondition M
  have fu : Functorial M.fam := functorial_of wreathRulesAndCycleRepresentatives_holds s_dec s_par s_cls s_sat Twisted.s_fac Twisted.s_inf G M
  have n := s_nat s_weil M P h
  obtain ⟨A, g, a⟩ := s_arch s_shifts (fun K _ _ => (o.riemann K).2.1) M P h n
  have fi : FunctorialInf A := s_exInf_of wreathRulesAndCycleRepresentatives_holds s_dec s_cls s_sat M P A h n g
  obtain ⟨c, hb, he⟩ := s_emb M P n
  have uA := Pm.parameters.2.1
  refine ⟨datum s_deg' P c he, fun K _ _ => laws h (unique M b.weak) n (hb K) g (a K) (artinType fu fi (fun E _ _ _ => (o.transfers K E).2) (e K).2.1.2.2.1 (e K).2.1.2.2.2),
    datum_compatibility h n hb g a (Local.endRec M) uA, compact b.pos_j_eq_deg_mul_log b.ipos, f, same b, M.e, fun p c => mem_place, fun K _ _ => ?_⟩
  obtain ⟨ne, fr⟩ := FiniteCoverTheory.Main.setting.labels hE hA hI K
  refine ⟨ne, fun Λ => ⟨(fr Λ).1, ?_⟩⟩
  obtain ⟨ε, H, r⟩ := restricts (dg := s_deg') (he := he) b h n hb g a (Local.endRec M) uA K Λ
  refine ⟨ε, H, r, fun m hm φ => ?_⟩
  obtain ⟨ρ, ev, irr⟩ := ((Pm.covers K).1 m hm φ L Θ Z N hE hA).2 Λ
  exact ⟨ρ, ev.mono fun _ => And.right, irr, r m ρ _ (ev.mono fun _ => And.right)⟩

end GeneralLinearForms.Langlands.Cover
