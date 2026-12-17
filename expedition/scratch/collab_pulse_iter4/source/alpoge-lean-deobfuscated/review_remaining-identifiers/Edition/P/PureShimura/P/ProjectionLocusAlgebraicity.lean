/- Reading edition
Expresses matrices built from quadratic expressions in parameters as polynomial data,
describes the resulting projection-compatible locus as an algebraic zero set, and
transports analytic flow structures through twisted coordinate blocks.
-/

import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.C.ComplexFlowFamilyDescent
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.SpecialSubvarieties.A.AnalyticFramesFromAdjointEigenspaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.G
open Matrix MvPolynomial Filter Topology Set PureShimura2.FunctionalTranscendence PureShimura2.PrimeFiltrationFamily
open Siegel2.F (coordForm embed2 hSegment gradingPoly)
open HermitianTransfer.AnalyticFrames (EntrywiseAnalyticAt)

theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support u]
  ring
theorem eq_of_close {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (y : A) : embed2 θ c₀ y = (θ y c₀)⁻¹ • θ y :=
  funext fun _ => div_eq_inv_mul _ _
theorem quadraticCombo_left_mul {n m : ℕ} (H : SquareMatrix n ℂ) (l : Option (Fin m) × Option (Fin m) → SquareMatrix n ℂ) (η : Fin m → ℂ) :
    quadraticCombination (fun a => H * l a) η = H * quadraticCombination l η := by simp only [quadraticCombination, Finset.mul_sum, mul_smul_comm]

abbrev ProjectorVars (κ : Type) (n m : ℕ) := (Option κ ⊕ (Option (Fin m) × Option (Fin m)) × Fin n × Fin n) ⊕ Fin m ⊕ Fin n × Fin n
def assembledMatrix2 {κ R : Type} [CommRing R] {n m : ℕ} (z : ProjectorVars κ n m → R) : SquareMatrix n R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def projectorLocus {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : SquareMatrix n ℂ) : Set (ProjectorVars κ n m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ some ∈ zeroLocus ℂ I ∧ (1 - π) * assembledMatrix2 z = 0 ∧ assembledMatrix2 z * (of fun p q => z (.inr (.inr (p, q)))) = π}
theorem combinedLocus_is_zero_locus {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : SquareMatrix n ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (ProjectorVars κ n m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ projectorLocus m I π := by
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ some) '' I ∪ ((range fun p : Fin n × Fin n => ((1 - π).map C * assembledMatrix2 X : SquareMatrix n (MvPolynomial (ProjectorVars κ n m) ℂ)) p.1 p.2) ∪
    range fun p : Fin n × Fin n => (assembledMatrix2 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : SquareMatrix n (MvPolynomial (ProjectorVars κ n m) ℂ)) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (assembledMatrix2 X p q) = assembledMatrix2 z p q := fun p q => by
    simp only [assembledMatrix2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (assembledMatrix2 X * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Matrix.ext_iff Matrix.ext_iff)

theorem eval_sumElim_rename_inl {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial σ ℂ) : eval (Sum.elim x y) (rename Sum.inl f) = eval x f :=
  eval_rename _ _ _
theorem eval_rename2 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial τ ℂ) : eval (Sum.elim x y) (rename Sum.inr f) = eval y f :=
  eval_rename _ _ _
def productPoint {κ ν : Type} {n : ℕ} (x : κ → ℂ) (H : SquareMatrix n ℂ) (l : ν → SquareMatrix n ℂ) : κ ⊕ ν × Fin n × Fin n → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem mem_combinedLocus_twisted_iff {κ : Type} {n m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π H : SquareMatrix n ℂ} {x : Option κ → ℂ} {l}
    {r : Fin m ⊕ Fin n × Fin n → ℂ} : Sum.elim (productPoint x H l) r ∈ projectorLocus m I π ↔ x ∘ some ∈ zeroLocus ℂ I ∧
      (1 - π) * (H * quadraticCombination l fun i => r (.inl i)) = 0 ∧ (H * quadraticCombination l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π := by
  rw [← quadraticCombo_left_mul]; rfl
theorem hMax2 {n : ℕ} {H π p : SquareMatrix n ℂ} (d : H.det ≠ 0) (scaled_C_zero_add_beta_le_C_zero_aux : π * H * p = H * p) (hInvProj : p * H⁻¹ * π = H⁻¹ * π) (Q u : SquareMatrix n ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : SquareMatrix n ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨hMinimal13, hEqProj⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨cartanForm_map_one, complement_mul_add⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← hMinimal13, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, hInvProj]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], hEqProj, scaled_C_zero_add_beta_le_C_zero_aux, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← cartanForm_map_one]
      _ = π * H * p * Q := by rw [scaled_C_zero_add_beta_le_C_zero_aux]
      _ = π * (H * Q) := by rw [mul_assoc, ← cartanForm_map_one, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [hInvProj, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [complement_mul_add, hInvProj, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem exists_flow_family_of_twisted_block {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {n : ℕ} {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → SquareMatrix n ℂ} {vecField : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → SquareMatrix n (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • vecField k v) ∧ ∀ k, AnalyticAt ℂ (vecField k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (vecField k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (vecField k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', ComplexFlowFamily Ω (fun (l : ν → SquareMatrix n ℂ) v => productPoint (x v) (H v) l) vecField a' := by
  have hAnalytic : ∀ l : ν → SquareMatrix n ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => productPoint (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, EntrywiseAnalyticAt.mul (g v u).2.2.1 (EntrywiseAnalyticAt.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (hAnalytic l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, scaled_C_zero_add_beta_le_C_zero_aux⟩ := g v u
    rw [fderiv_pi fun i => (hAnalytic l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((scaled_C_zero_add_beta_le_C_zero_aux k).2.1 o).trans (eval_sumElim_rename_inl _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (vecField k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (scaled_C_zero_add_beta_le_C_zero_aux k).2.2, Sum.elim_inr,
        map_sum, map_mul, productPoint, eval_sumElim_rename_inl, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, hvMem9, hvEq2⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (eval_sumElim_rename_inl _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, hvMem9, funext ?_⟩
    rintro (o | p)
    exacts [congrFun hvEq2 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v hvMem9).2.1.isUnit) _) _]

set_option maxHeartbeats 800000 in
theorem interp (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (n1 : Siegel2.F.hNPos4) (t1 : Siegel2.HolomorphicTranscendenceDegreeRules) : GeometryFromTransportAndInverse := by
  intro flow_dimension_from_factorization hSecondHyp hgZero2 sec analytic_charts_of_domain_properties arc_bound_of_chart_properties rel lie_domain_cover_of_algebraicity as alg lv hTransfer D M κ _ θ 𝒯 m0 hBound bs V hV
  classical
  obtain ⟨c, -⟩ := hSecondHyp D
  obtain ⟨hN, tensor2⟩ := tensor2 _ _ _ _ _ bs.model
  obtain ⟨hOneLeITwo, hAlphaLe, hOneLeConst, hScaledLe, hCubicLe⟩ := n1 _ _ _ hN
  obtain ⟨s0, hs0Spec⟩ := lie_domain_cover_of_algebraicity D M κ θ 𝒯 m0 hBound bs
  replace alg := alg D M κ θ 𝒯 m0 hBound bs
  choose 𝓡 mU r1 r2 using rel D M κ θ 𝒯 m0 hBound bs
  have hSubsetX : ∀ {Z}, Siegel2.F.Closed2 D.X (coordForm θ) Z → Z ⊆ D.X := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have hZeroLocus2 : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → Siegel2.F.Closed2 D.X (coordForm θ) {y ∈ D.X | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have hLeastEq : ∀ {W S}, IsLeast {S | uniformAuxiliaryCoordinateData D M S ∧ W ⊆ S} S → Siegel2.F.sectionMassDefect D.X (coordForm θ) (uniformAuxiliaryCoordinateData D M) W =
      (Siegel2.F.dim D.X (coordForm θ) S : ℤ) - Siegel2.F.dim D.X (coordForm θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - Siegel2.F.dim D.X (coordForm θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact hScaledLe _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, uniformAuxiliaryCoordinateData D M S → W ⊆ S → Siegel2.F.sectionMassDefect D.X (coordForm θ) (uniformAuxiliaryCoordinateData D M) W ≤
      (Siegel2.F.dim D.X (coordForm θ) S : ℤ) - Siegel2.F.dim D.X (coordForm θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have hMonoSub : ∀ {W S}, Siegel2.F.Subvariety2 D.X (coordForm θ) W → Siegel2.F.Subvariety2 D.X (coordForm θ) S → W ⊆ S →
      Siegel2.F.dim D.X (coordForm θ) S ≤ Siegel2.F.dim D.X (coordForm θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((hCubicLe W u).2 S v (x.ssubset_of_ne n)).not_ge y
  have : Countable (RationalSubspace D.n) := Function.Surjective.countable (f := fun s : Finset (Vec2 D.n ℚ) => Submodule.span ℚ (s : Set (Vec2 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  obtain ⟨en, hEnumSurj⟩ := exists_surjective_nat (RationalSubspace D.n)
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, D.TorsionMatrixCompatibility U y ∧ S n = orbitSet (D.level2 M) (D.subspaceSlice U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := hEnumSurj U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := ultrafilter_eventually_const_of_finite2 𝒰 (fun n => Siegel2.F.dim D.X (coordForm θ) (W n)) (finite_Iic _) fun n => hScaledLe _ _ (op n).2.1
  obtain ⟨m, hm⟩ := ultrafilter_eventually_const_of_finite2 𝒰 (fun n => Siegel2.F.dim D.X (coordForm θ) (S n)) (finite_Iic _) fun n => hScaledLe _ _ (hSubsetX (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨⊥, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    have o := bot_compatible (hSubsetX (op n).1.1 hy)
    have e := hMonoSub (alg ⊥ y o).1 (op n).1 (by
      rintro _ ⟨γ, g1, x, x1, rfl⟩
      obtain rfl : x = y := sub_eq_zero.1 (map_real_span_mem LinearMap.id ⊥ (fun a v => by
        rw [(Submodule.mem_bot ℚ).1 v]; exact funext fun _ => Rat.cast_zero) x1.2)
      have hMax2 := arithmetic_action_mem_domain (((lv D M).1 γ).1 g1).1 x1.1
      obtain ⟨r, -, e⟩ := (bs.sep x x1.1 _ hMax2).2 ⟨γ, g1, rfl⟩
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨hMax2, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨⊥, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, hZSpec20, hMinimal13⟩ := hN.wf {Z | Siegel2.F.Closed2 D.X (coordForm θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := hZSpec20.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, H, vecField, a, B, g1, g2, hBoundSpec, hChartSpec, hPtSpec2⟩ := hgZero2 D M κ θ 𝒯 m0 hBound bs c y₁ (hSubsetX hZSpec20.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (hMinimal13 ⟨hOneLeITwo _ _ hZSpec20.1 (hZeroLocus2 g1), (hZSpec20.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  have h0 : ∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0 := fun y u v => by
    have := hPtSpec2 _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  have hOpenComplement : ∀ {Z}, Siegel2.F.Closed2 D.X (coordForm θ) Z → ∀ v ∈ c.Ω, c.pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ c.Ω ∧ c.pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (c.pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(c.bij.1 v u).1, fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (c.op.1.mem_nhds u) (((analyticAt_aeval2 (γ := fun v => θ (c.pt v)) (fun i => hBoundSpec i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  let φ := fun (l : Option (Fin m) × Option (Fin m) → SquareMatrix D.n ℂ) (v : Fin c.N → ℂ) => productPoint (affineCoord2 θ c₀ h (c.pt v)) (H v) l
  obtain ⟨a', F⟩ : ∃ a', ComplexFlowFamily {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} φ vecField a' := exists_flow_family_of_twisted_block _ (a := a) (B := B)
    (isOpen_iff_mem_nhds.2 fun v u => (hOpenComplement (hZeroLocus2 g1) v u.1 fun x => u.2 x.2).mono fun v' x =>
      ⟨x.1, fun y => x.2 ⟨(c.bij.1 _ x.1).1, y⟩⟩) (fun z u => by
      obtain ⟨y, hvMem9, y2, hvEq2⟩ := hChartSpec z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
      rw [← (c.bij.2 y hvMem9).2.1] at y2 hvEq2
      exact ⟨_, ⟨(c.bij.2 y hvMem9).1, y2⟩, hvEq2⟩) fun v u => by
    obtain ⟨x0, x1, scaled_C_zero_add_beta_le_C_zero_aux, -, -, hInvProj⟩ := hPtSpec2 v u.1 u.2
    have r := fun i => (hBoundSpec i v u.1).div (hBoundSpec c₀ v u.1) x0
    refine ⟨?_, x1, scaled_C_zero_add_beta_le_C_zero_aux, hInvProj⟩
    rintro (_ | i)
    · exact (analyticAt_aeval2 (γ := fun v => embed2 θ c₀ (c.pt v)) r h).inv (show eval _ h ≠ 0 by
        rw [eq_of_close, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)
    · exact r i
  replace F := F.ext (ρ := Fin m ⊕ Fin D.n × Fin D.n)
  have hExistsNonzero : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (hSubsetX (op n).1.1 v.1) fun x => v.2 ⟨hSubsetX (op n).1.1 v.1, x⟩⟩
  replace k2 := (k2 _ _ _ _ _ bs.model).2 c₀
  have hZeroLocusMem : ∀ y ∈ D.X, θ y c₀ ≠ 0 → embed2 θ c₀ y ∈ zeroLocus ℂ (hSegment θ c₀ V) → y ∈ V := fun y u v x =>
    (k2.1 V hV hExistsNonzero).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (eq_of_close θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have zc : ∀ l (v : Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ), v ∘ Sum.inl ∈ c.Ω → eval (θ (c.pt (v ∘ Sum.inl))) h ≠ 0 →
      Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ projectorLocus m (hSegment θ c₀ V) (D.bracket2 D.y₀) →
      c.pt (v ∘ Sum.inl) ∈ V ∧ CongruentLevel D (c.pt (v ∘ Sum.inl)) (quadraticCombination l fun i => v (.inr (.inl i))) := fun l v u x z => by
    obtain ⟨x0, x1, -, scaled_C_zero_add_beta_le_C_zero_aux, hInvProj, -⟩ := hPtSpec2 _ u x
    exact (mem_combinedLocus_twisted_iff.1 z).imp (hZeroLocusMem _ (c.bij.1 _ u).1 x0) (hMax2 x1 scaled_C_zero_add_beta_le_C_zero_aux hInvProj _ _).1
  have G : ∀ n, Siegel2.F.dim D.X (coordForm θ) (W n) = w + 1 ∧ Siegel2.F.dim D.X (coordForm θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → SquareMatrix D.n ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ) (W' : Set (Vec2 D.n ℝ)), Siegel2.F.Closed2 D.X (coordForm θ) W' ∧
      {y ∈ D.X | eval (θ y) h = 0} ⊆ W' ∧ (∀ y ∈ V, y ∉ W' → ∀ z, CongruentLevel D y (quadraticCombination l z) → y ∈ W n) ∧ AnalyticAt ℂ s 0 ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∘ Sum.inl ∈ c.Ω ∧ c.pt (s τ ∘ Sum.inl) ∉ W') ∧
        Sum.elim (φ l (s τ ∘ Sum.inl)) (s τ ∘ Sum.inr) ∈ projectorLocus m (hSegment θ c₀ V) (D.bracket2 D.y₀) ∧
        ∀ i, embed2 θ c₀ (c.pt (s τ ∘ Sum.inl)) (j i) = embed2 θ c₀ (c.pt (s 0 ∘ Sum.inl)) (j i) + τ i := fun n ⟨e1, e2, e3⟩ => by
    obtain ⟨⟨U, y, o, hUSpec⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := hAlphaLe _ (hOneLeITwo _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨hCover, hCoverSpec⟩ := hOneLeConst _ ((f1.diff (t := {W n})).insert {y ∈ D.X | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [hZeroLocus2 g1, u.1.1.1.1])
    have hSubsetUnion := subset_sUnion_of_mem (mem_insert {y ∈ D.X | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => Siegel2.F.Subvariety2 D.X (coordForm θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec D M κ θ 𝒯 m0 hBound bs c (W n) _ c₀ U y (op n).1 hCover (fun u => by
      obtain ⟨Y, rfl | ⟨hvMem9, y2⟩, v⟩ := hCoverSpec _ (op n).1 u
      · exact e3 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y hvMem9.1.1 x (hvMem9.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (hvMem9.1.2.trans inter_subset_right))
      have scaled_C_zero_add_beta_le_C_zero_aux := (hCubicLe _ (op n).1).2 Y hvMem9.1.1 x
      rw [hLeastEq (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (hSubsetUnion ⟨u, z⟩)) o (hUSpec ▸ sub)
    rw [e1] at sc
    obtain ⟨γ, hGammaMem, j, s, a1, a2, a3, hGammaSpec⟩ := sc
    obtain ⟨o', hSub17, hCover46, -⟩ := hTransfer D D _ U y ((lv D M).2 γ (((lv D M).1 γ).1 hGammaMem).1) o
    have ch := analytic_charts_of_domain_properties D c _ _ o'
    rw [hCover46, ← (alg U y o).2, ← hUSpec, e2, ← hSub17, realMatrix_evalPolynomial_eq_cast] at ch
    obtain ⟨l, η, R, c1, c2⟩ := ch
    have hEventually := a1.continuousAt.eventually (hOpenComplement hCover _ a2 a3)
    have nz := fun v (u : v ∈ c.Ω) => mt fun z : eval (θ (c.pt v)) h = 0 => @hSubsetUnion (c.pt v) ⟨(c.bij.1 v u).1, z⟩
    refine ⟨l, j, fun τ => Sum.elim (s τ) (Sum.elim (η (s τ)) fun p => (R (s τ) * (H (s τ))⁻¹ * D.bracket2 D.y₀) p.1 p.2), _, hCover, hSubsetUnion,
      fun x u v z q => ?_, analyticAt_pi_iff.2 ?_, (hEventually.and hGammaSpec).mono fun τ u => ⟨u.1, ?_, u.2.2⟩⟩
    · obtain ⟨x', cartanForm_map_one, rfl⟩ := c1 x (hSubsetX hV.1 u) z q
      obtain ⟨Y, hvMem9, y2⟩ := f2.subset ⟨u, hUSpec.superset ⟨γ, hGammaMem, x', cartanForm_map_one, rfl⟩⟩
      exact by_contra fun nn => v ⟨Y, Or.inr ⟨hvMem9, fun e => nn (e.subset y2)⟩, y2⟩
    · have x := hPtSpec2 _ a2 (nz _ a2 a3)
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 ((c2 _ a2).1.comp a1) i,
        (((EntrywiseAnalyticAt.mul (c2 _ a2).2.1 (EntrywiseAnalyticAt.inv2 x.2.2.1 x.2.1)).mul (EntrywiseAnalyticAt.const _)) p.1 p.2).comp a1]
    obtain ⟨x0, x1, -, scaled_C_zero_add_beta_le_C_zero_aux, hInvProj, -⟩ := hPtSpec2 _ u.1.1 (nz _ u.1.1 u.1.2)
    exact mem_combinedLocus_twisted_iff.2 ⟨fun f v => v _ ⟨_, ⟨(op n).2.1 u.2.1.1, x0⟩, rfl⟩, (hMax2 x1 scaled_C_zero_add_beta_le_C_zero_aux hInvProj _ _).2 ((c2 _ u.1.1).2.2 u.2.1.2)⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s W' hOneLe11 G2 hApprox49 hTwoLeShift hLocal45 using G
  obtain ⟨j₀, hj⟩ := ultrafilter_eventually_const_of_finite2 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := exists_finite_defining_subset2 (hSegment θ c₀ V : Set (MvPolynomial κ ℂ))
  have P := hw.and (hm.and hh)
  obtain ⟨l₀, β, t₀, hBetaSpec, hScaledLe2, hCapacity, hIndexBound, b, hCostLe, hSizeLe⟩ := ultrafilter_arc_bound_complex flow_dimension_from_factorization F (Sum.inl ∘ Sum.inl ∘ some) j₀ 𝒰 l s (combinedLocus_is_zero_locus m (hSegment θ c₀ V) (D.bracket2 D.y₀))
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨hTwoLeShift n u.1, ⟨(hLocal45 n u.1).self_of_nhds.1.1, fun z => (hLocal45 n u.1).self_of_nhds.1.2
      (G2 n u.1 ⟨(c.bij.1 _ (hLocal45 n u.1).self_of_nhds.1.1).1, z⟩)⟩, (hLocal45 n u.1).mono fun τ v => ⟨v.2.1, u.2 ▸ v.2.2⟩⟩)
  have hβ : Siegel2.IsHolomorphicAtIdentity β := differentiableOn_pi.1 hScaledLe2.differentiableOn
  have hDiffCurve : D.LocalModelGrowth fun t => c.pt (β t ∘ Sum.inl) := ⟨fun i => (DifferentiableOn.fun_sum (u := Finset.univ) fun r _ =>
    (hβ (.inl r)).const_mul (c.B i r)).congr fun t u =>
      (congrFun (c.bij.2 _ (c.bij.1 _ (hIndexBound t u).1.1).1).2.2 i).symm.trans (by rw [(c.bij.1 _ (hIndexBound t u).1.1).2]; rfl),
    fun t u => (c.bij.1 _ (hIndexBound t u).1.1).1, t₀, hBetaSpec, fun e => hCapacity (congrArg (embed2 θ c₀) e)⟩
  have hPtSpec := fun t u => (hPtSpec2 _ (hIndexBound t u).1.1 (hIndexBound t u).1.2).1
  obtain ⟨U, o, u1, hUSpec2⟩ := as D M κ θ 𝒯 m0 hBound bs _ c₀ hDiffCurve hPtSpec
  have hPolyEntry : ∀ p : Fin D.n × Fin D.n, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = quadraticCombination l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [quadraticCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : Siegel2.IsHolomorphicAtIdentity (Siegel2.partitionEntropy fun t => quadraticCombination l₀ fun i => β t (.inr (.inl i))) := fun p => (hPolyEntry p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analyticAt_aeval2 (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (hScaledLe2 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  have hArcBound := hUSpec2 _ b (arc_bound_of_chart_properties D _ _ _ hDiffCurve hq (fun t u => (zc l₀ _ (hIndexBound t u).1.1 (hIndexBound t u).1.2 (hIndexBound t u).2).2)
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (card_bound _)).2 fun p => (hPolyEntry p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩,
        fun t _ => by simp [e, Siegel2.partitionEntropy]⟩)) hCostLe
  rw [Fintype.card_fin, r1 U _ o] at hArcBound
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have hRelIff : ∀ p ∈ D.X, ∀ q ∈ D.X, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡 U, eval (Sum.elim (embed2 θ c₀ p) (embed2 θ c₀ q)) f = 0) ↔
      ∃ y, D.TorsionMatrixCompatibility U y ∧ p ∈ orbitSet (D.level2 M) {y} ∧ q ∈ orbitSet (D.level2 M) (D.subspaceSlice U y)) :=
    fun p u q v x y => by rw [eq_of_close, eq_of_close]; exact r2 U p u q v _ _ (inv_ne_zero x) (inv_ne_zero y)
  refine ⟨U, (P.and hSizeLe).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, hvMem9, y2, hvEq2⟩, v⟩ := (u.2.and_eventually (hLocal45 n u.1)).exists
  have hBijMem := (c.bij.1 _ v.1.1).1
  have hZeroLocusY : ∀ q ∈ Y, q ∈ zeroLocus ℂ (hSegment θ c₀ V) := fun q x => (hA q).1 fun f y => (eval_rename2 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((eval_rename2 _ _ f).trans ((hA _).2 (hIndexBound t₀ hBetaSpec).2.1 f y)))
  have hExistsNonzeroW : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (hSubsetX (op n).1.1 v.1) fun x => v.2 ⟨hSubsetX (op n).1.1 v.1, x⟩⟩
  have hIdealLe : vanishingIdeal ℂ Y ≤ hSegment θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, hgSpec, hgZero2⟩ := exists_nonzero_poly_in_larger_ideal k1_2 (k2.1 _ (op n).1 hExistsNonzeroW).1 (left_lt_sup.2 nn) ((tensor2 _ c₀ (op n).1 hExistsNonzeroW).symm.trans u.1.1).le j₀
    refine hgSpec (hvEq2 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      (hOpenComplement (hOneLe11 n u.1) _ v.1.1 v.1.2)) g fun x hyMem22 hYMem22 hYSpec28 => (eval_rename j₀ (embed2 θ c₀ (c.pt (x ∘ Sum.inl))) g).symm.trans ?_)
    have nz : eval (θ (c.pt (x ∘ Sum.inl))) h ≠ 0 := fun z => hyMem22.2 (G2 n u.1 ⟨(c.bij.1 _ hyMem22.1).1, z⟩)
    have z := zc _ x hyMem22.1 nz hYMem22
    exact (show hSegment θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (embed2 θ c₀ (c.pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨hApprox49 n u.1 _ z.1 hyMem22.2 _ z.2, (hPtSpec2 _ hyMem22.1 nz).1⟩, rfl⟩) fun f y => y _ hYSpec28) hgZero2
  generalize hp : c.pt (s n τ ∘ Sum.inl) = p at hBijMem
  let 𝒞 := ⋃ y ∈ {y | D.TorsionMatrixCompatibility U y ∧ p ∈ orbitSet (D.level2 M) {y}},
    {Y | Maximal (fun Y => Siegel2.F.Subvariety2 D.X (coordForm θ) Y ∧ Y ⊆ V ∩ orbitSet (D.level2 M) (D.subspaceSlice U y)) Y}
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  have hCountable : 𝒞.Countable := Countable.biUnion ((countable_range fun γ : IntGL D.n => act2 γ p).mono fun y ⟨_, γ, _, _, e, e'⟩ =>
    mem_range.2 ⟨γ⁻¹, by rw [e', e]; exact (arithmeticAction_mul_apply _ _ _).symm.trans (by rw [inv_mul_cancel, arithmeticAction_one_apply])⟩)
    fun y x => (hAlphaLe _ (hOneLeITwo _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have hCoverStep : ∀ E, Siegel2.F.Subvariety2 D.X (coordForm θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, e3⟩ 𝒟 hSub17 hCover46 => by
    obtain ⟨C, rfl | x, x'⟩ := hs0Spec E _ e1 ((hCountable.mono hSub17).insert {y ∈ D.X | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [hZeroLocus2 (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (hSub17 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => hCover46 y x fun z' => z ⟨hSubsetX e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) e3, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, hCMax⟩ := hCoverStep _ (op n).1 hExistsNonzeroW {C ∈ 𝒞 | b + w ≤ Siegel2.F.dim D.X (coordForm θ) C} (sep_subset _ _) fun x x1 scaled_C_zero_add_beta_le_C_zero_aux => by
    have hStabX := hSubsetX (op n).1.1 x1
    obtain ⟨Q, cartanForm_map_one, complement_mul_add, hAdEqNeg, hZeroImp⟩ := (y2 (embed2 θ c₀ x) (hvMem9.subset fun f y => hIdealLe y _ ⟨x, ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (k2.2 Q ((show hSegment θ c₀ D.X ≤ hSegment θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨hSubsetX hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => hZeroLocusY z (hZeroImp z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 cartanForm_map_one
      ((bs.model.ratIndicator x hStabX).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [embed2, Finset.prod_eq_zero_iff, scaled_C_zero_add_beta_le_C_zero_aux] using hAdEqNeg _ y)⟩)
    have hXMem : x ∈ gradingPoly D.X θ Q := ⟨hStabX, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (eq_of_close θ c₀ x).symm).trans (hAdEqNeg f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero scaled_C_zero_add_beta_le_C_zero_aux))⟩
    obtain ⟨C, c1, c2⟩ := hCoverStep _ e1 ⟨x, hXMem, scaled_C_zero_add_beta_le_C_zero_aux⟩ 𝒞 subset_rfl fun q hZSpec20 hMinimal13 => by
      have hEvalZero := hZeroImp (a := embed2 θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨hZSpec20, hMinimal13⟩, rfl⟩
      obtain ⟨y, hyMem22, hYMem22, hYSpec28⟩ := (hRelIff p hBijMem q hZSpec20.1 (hp ▸ h0 _ (hp ▸ hBijMem) fun z => v.1.2 (G2 n u.1 ⟨hp ▸ hBijMem, z⟩)) hMinimal13).1 fun f y =>
        hp ▸ (y2 _ hEvalZero).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩)) ((hRelIff _ (hDiffCurve.2.1 0 z0) _ (hDiffCurve.2.1 t₀ hBetaSpec) (hPtSpec 0 z0) (hPtSpec t₀ hBetaSpec)).2
          ⟨_, o, subset_arithmetic_saturation _ _ rfl, subset_arithmetic_saturation _ _ (u1 t₀ hBetaSpec)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (hAlphaLe _ (hOneLeITwo _ _ hV.1 (alg U y hyMem22).1.1)).2.subset ⟨hZeroLocusMem q hZSpec20.1 hMinimal13 (hZeroLocusY _ hEvalZero), hYSpec28⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨hyMem22, hYMem22⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (complement_mul_add.trans ((tensor2 _ c₀ e1 ⟨x, hXMem, scaled_C_zero_add_beta_le_C_zero_aux⟩).trans (congrArg _ e2)).ge).trans (hScaledLe _ _ c2)⟩, c2 hXMem⟩
  obtain ⟨y, ⟨hyMem22, -⟩, hyMem⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, hyMem22, rfl⟩ (hyMem.1.2.trans inter_subset_right)
  have d2 := ((alg U y hyMem22).2.trans (r1 U y hyMem22))
  have d3 := u.1.1
  have hWnSpec := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C hyMem.1.1 (hCMax.ssubset_of_ne nn) (hyMem.1.2.trans inter_subset_left)
    rw [hLeastEq (hS n)] at this
    omega
  exact ⟨y, hyMem22, hMonoSub (s0.1 _ (hS n).1.1) (alg U y hyMem22).1 ((hS n).2 ⟨⟨U, y, hyMem22, rfl⟩, hyMem.1.2.trans inter_subset_right⟩) (by omega)⟩

end PureShimura2.G
