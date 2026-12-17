/- Reading edition
Builds polynomial incidence loci from quadratic matrix combinations and local algebraic
charts, then combines chart and countability inputs to show only finitely many families
yield optimal subvarieties.
-/

import P.PureShimura.P.ProjectionLocusAlgebraicity

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.G
open Matrix MvPolynomial Filter Topology Set
open PureShimura2.G (zariskiLimit ComplexFlowFamily ultrafilter_arc_bound_complex exists_finite_defining_subset2 exists_nonzero_poly_in_larger_ideal ultrafilter_eventually_const_of_finite2 hom eq_of_close eval_sumElim_rename_inl eval_rename2 analyticAt_aeval2 card_bound)
open Siegel2.F (coordForm embed2 hSegment gradingPoly)
open HermitianTransfer.AnalyticFrames (EntrywiseAnalyticAt)
variable {N : Type} [Fintype N] [DecidableEq N]

def quadraticCombination {m : ℕ} (c : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) : Matrix N N ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
theorem quadraticCombo_left_mul {m : ℕ} (H : Matrix N N ℂ) (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) :
    quadraticCombination (fun a => H * l a) η = H * quadraticCombination l η := by simp only [quadraticCombination, Finset.mul_sum, mul_smul_comm]

abbrev ProjectorVars (σ N : Type) (m : ℕ) := (σ ⊕ (Option (Fin m) × Option (Fin m)) × N × N) ⊕ Fin m ⊕ N × N
def assembledMatrix2 {σ R : Type} [CommRing R] {m : ℕ} (z : ProjectorVars σ N m → R) : Matrix N N R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def projectorLocus {κ σ : Type} (e : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) : Set (ProjectorVars σ N m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ e ∈ zeroLocus ℂ I ∧ ((1 - π) * assembledMatrix2 z = 0 ∧ assembledMatrix2 z * (of fun p q => z (.inr (.inr (p, q)))) = π) ∧
    ε * assembledMatrix2 z = assembledMatrix2 z * ε}
theorem combinedLocus_is_zero_locus {κ σ : Type} (e₀ : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (ProjectorVars σ N m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ projectorLocus e₀ m I π ε := by
  let P := MvPolynomial (ProjectorVars σ N m) ℂ
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ e₀) '' I ∪ (((range fun p : N × N => ((1 - π).map C * assembledMatrix2 X : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (assembledMatrix2 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (ε.map C * assembledMatrix2 X - assembledMatrix2 X * ε.map C : Matrix N N P) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (assembledMatrix2 X p q) = assembledMatrix2 z p q := fun p q => by
    simp only [assembledMatrix2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (_ * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr (and_congr Matrix.ext_iff Matrix.ext_iff) Matrix.ext_iff)

def productPoint {κ ν : Type} (x : κ → ℂ) (H : Matrix N N ℂ) (l : ν → Matrix N N ℂ) : κ ⊕ ν × N × N → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem mem_combinedLocus_twisted_iff {κ σ : Type} {e : κ → σ} {m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π ε H : Matrix N N ℂ} {x : σ → ℂ} {l}
    {r : Fin m ⊕ N × N → ℂ} : Sum.elim (productPoint x H l) r ∈ projectorLocus e m I π ε ↔ x ∘ e ∈ zeroLocus ℂ I ∧
      ((1 - π) * (H * quadraticCombination l fun i => r (.inl i)) = 0 ∧ (H * quadraticCombination l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π) ∧
      ε * (H * quadraticCombination l fun i => r (.inl i)) = (H * quadraticCombination l fun i => r (.inl i)) * ε := by
  rw [← quadraticCombo_left_mul]; rfl
theorem hMax2 {H π p : Matrix N N ℂ} (d : H.det ≠ 0) (scaled_C_zero_add_beta_le_C_zero_aux : π * H * p = H * p) (hInvProj : p * H⁻¹ * π = H⁻¹ * π) (Q u : Matrix N N ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : Matrix N N ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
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

theorem exists_flow_family_of_twisted_block {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → Matrix N N ℂ} {vecField : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → Matrix N N (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • vecField k v) ∧ ∀ k, AnalyticAt ℂ (vecField k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (vecField k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (vecField k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', ComplexFlowFamily Ω (fun (l : ν → Matrix N N ℂ) v => productPoint (x v) (H v) l) vecField a' := by
  have hAnalyticEntries : ∀ l : ν → Matrix N N ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => productPoint (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, EntrywiseAnalyticAt.mul (g v u).2.2.1 (EntrywiseAnalyticAt.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (hAnalyticEntries l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, scaled_C_zero_add_beta_le_C_zero_aux⟩ := g v u
    rw [fderiv_pi fun i => (hAnalyticEntries l v u i).differentiableAt]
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

def CongruentLevel (p ε Q : Matrix N N ℂ) : Prop := ((1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧ ε * Q = Q * ε
def HasAnalyticFrame {ι κ : Type} [Fintype ι] (O : Set (ι → ℂ)) (y : (ι → ℂ) → κ → ℂ) (p : (ι → ℂ) → Matrix N N ℂ) (π ε : Matrix N N ℂ) : Prop :=
  IsOpen O ∧ ∃ (σ : Type) (_ : Fintype σ) (e : κ → σ) (x : (ι → ℂ) → σ → ℂ) (H : (ι → ℂ) → Matrix N N ℂ) (vecField : ι → (ι → ℂ) → ι → ℂ)
    (a : ι → σ → MvPolynomial σ ℂ) (B : ι → Matrix N N (MvPolynomial σ ℂ)),
    (∀ z, (∀ f, (∀ v ∈ O, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ O, x v = z) ∧ ∀ v ∈ O,
    (x v ∘ e = y v ∧ π * H v * p v = H v * p v ∧ p v * (H v)⁻¹ * π = (H v)⁻¹ * π ∧ ε * H v = H v * ε) ∧
      (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : ι → ℂ, z = ∑ k, r k • vecField k v) ∧ ∀ k, AnalyticAt ℂ (vecField k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (vecField k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (vecField k v) = ((B k).map (eval (x v)) * H v) p q

set_option maxHeartbeats 800000 in
theorem finitely_many_optimal_families (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (n1 : Siegel2.F.hNPos4) (t1 : Siegel2.HolomorphicTranscendenceDegreeRules) (flow_dimension_from_factorization : zariskiLimit) {A κ Λ ι : Type} [Fintype κ]
    [Fintype ι] [Countable Λ] {𝒳 : Set A} {θ : A → κ → ℂ} {𝒯} {uniformAuxiliaryCoordinateData : Set A → Prop} {TorsionMatrixCompatibility : Λ → A → Prop} {ws : Λ → A → Set A}
    {relfinrank_bounds_of_orbit_card : Set A → Set A} {Ω : Set (ι → ℂ)} {pt : (ι → ℂ) → A} {pl : A → Matrix N N ℂ} {π ε : Matrix N N ℂ} {mU : Λ → ℕ}
    (hModel21 : Siegel2.F.ImportedModel 𝒳 θ 𝒯) (hAuxIff : ∀ S, uniformAuxiliaryCoordinateData S ↔ ∃ U y, TorsionMatrixCompatibility U y ∧ S = relfinrank_bounds_of_orbit_card (ws U y)) (s0 : Siegel2.F.hasSpecialClosure 𝒳 (coordForm θ) uniformAuxiliaryCoordinateData)
    (cast_val_of_dvd : ∀ W (𝒞 : Set (Set A)), Siegel2.F.Subvariety2 𝒳 (coordForm θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, Siegel2.F.Closed2 𝒳 (coordForm θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z)
    (alg : ∀ U y, TorsionMatrixCompatibility U y → Siegel2.F.Subvariety2 𝒳 (coordForm θ) (relfinrank_bounds_of_orbit_card (ws U y)) ∧ Siegel2.F.dim 𝒳 (coordForm θ) (relfinrank_bounds_of_orbit_card (ws U y)) = mU U)
    (rel : ∀ c₀ U, ∃ 𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ), ∀ p ∈ 𝒳, ∀ q ∈ 𝒳, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 →
      ((∀ f ∈ 𝓡, eval (Sum.elim (embed2 θ c₀ p) (embed2 θ c₀ q)) f = 0) ↔ ∃ y, TorsionMatrixCompatibility U y ∧ p ∈ relfinrank_bounds_of_orbit_card {y} ∧ q ∈ relfinrank_bounds_of_orbit_card (ws U y)))
    (bot : ∃ U, ∀ y ∈ 𝒳, TorsionMatrixCompatibility U y ∧ ∀ z ∈ relfinrank_bounds_of_orbit_card (ws U y), z ∈ 𝒳 ∧ Siegel2.NonzeroScalarProportional (θ y) (θ z)) (hSelfSub : ∀ S, S ⊆ relfinrank_bounds_of_orbit_card S)
    (left_independent_input_proof : ∀ U p, {y | TorsionMatrixCompatibility U y ∧ p ∈ relfinrank_bounds_of_orbit_card {y}}.Countable) (hOmegaOpen : IsOpen Ω) (mem : ∀ v ∈ Ω, pt v ∈ 𝒳)
    (hComp10 : ∀ i, AnalyticOnNhd ℂ (fun v => θ (pt v) i) Ω)
    (hgZero2 : ∀ y₁ ∈ 𝒳, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ y ∈ 𝒳, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧ ∃ 𝒪 : Set (Set (ι → ℂ)), 𝒪.Finite ∧
      (∀ v ∈ Ω, eval (θ (pt v)) h ≠ 0 → ∃ O ∈ 𝒪, v ∈ O) ∧ ∀ O ∈ 𝒪, (∀ v ∈ O, v ∈ Ω ∧ θ (pt v) c₀ ≠ 0) ∧
        HasAnalyticFrame O (fun v => embed2 θ c₀ (pt v)) (fun v => pl (pt v)) π ε)
    (sec : ∀ W W' c₀ U y, Siegel2.F.Subvariety2 𝒳 (coordForm θ) W → Siegel2.F.Closed2 𝒳 (coordForm θ) W' → ¬ W ⊆ W' → (∀ x ∈ 𝒳, x ∉ W' → θ x c₀ ≠ 0) →
      TorsionMatrixCompatibility U y → W ⊆ relfinrank_bounds_of_orbit_card (ws U y) → ∃ (l : Option (Fin (mU U)) × Option (Fin (mU U)) → Matrix N N ℂ) (j : Fin (Siegel2.F.dim 𝒳 (coordForm θ) W) → κ)
      (s : (Fin (Siegel2.F.dim 𝒳 (coordForm θ) W) → ℂ) → ι → ℂ) (η : _ → Fin (mU U) → ℂ) (R : _ → Matrix N N ℂ),
      (∀ x ∈ 𝒳, ∀ z, CongruentLevel (pl x) ε (quadraticCombination l z) → x ∈ relfinrank_bounds_of_orbit_card (ws U y)) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ EntrywiseAnalyticAt R 0) ∧ s 0 ∈ Ω ∧
      pt (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (pt (s τ) ∈ W ∧ ((1 - pl (pt (s τ))) * quadraticCombination l (η τ) = 0 ∧ quadraticCombination l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧
        ε * quadraticCombination l (η τ) = quadraticCombination l (η τ) * ε) ∧ ∀ i, embed2 θ c₀ (pt (s τ)) (j i) = embed2 θ c₀ (pt (s 0)) (j i) + τ i)
    (as : ∀ c₀ (β : ℂ → ι → ℂ) (Q : ℂ → Matrix N N ℂ) a, Siegel2.IsHolomorphicAtIdentity β → Siegel2.IsHolomorphicAtIdentity (Siegel2.partitionEntropy Q) → Siegel2.HasTranscendenceDegreeAtMost a (Siegel2.partitionEntropy Q) →
      (∀ t ∈ Metric.ball (0 : ℂ) 1, (β t ∈ Ω ∧ θ (pt (β t)) c₀ ≠ 0) ∧ CongruentLevel (pl (pt (β t))) ε (Q t)) →
      (∃ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ≠ pt (β 0)) → ∃ U, TorsionMatrixCompatibility U (pt (β 0)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ∈ ws U (pt (β 0))) ∧
        ∀ b, Siegel2.HasTranscendenceDegreeAtMost b (fun t => embed2 θ c₀ (pt (β t))) → mU U + 1 ≤ a + b)
    {V} (hV : Siegel2.F.Subvariety2 𝒳 (coordForm θ) V) : ∃ 𝒰 : Set Λ, 𝒰.Finite ∧ ∀ W, Siegel2.F.Optimal2 𝒳 (coordForm θ) uniformAuxiliaryCoordinateData V W → ∃ U ∈ 𝒰, ∃ y, TorsionMatrixCompatibility U y ∧
      IsLeast {S | uniformAuxiliaryCoordinateData S ∧ W ⊆ S} (relfinrank_bounds_of_orbit_card (ws U y)) := by
  classical
  obtain rfl : uniformAuxiliaryCoordinateData = fun S => ∃ U y, TorsionMatrixCompatibility U y ∧ S = relfinrank_bounds_of_orbit_card (ws U y) := _root_.funext fun S => propext (hAuxIff S)
  set uniformAuxiliaryCoordinateData := fun S => ∃ U y, TorsionMatrixCompatibility U y ∧ S = relfinrank_bounds_of_orbit_card (ws U y)
  obtain ⟨hN, tensor2⟩ := tensor2 _ _ _ _ _ hModel21
  obtain ⟨hOneLeITwo, hAlphaLe, hOneLeConst, hScaledLe, hCubicLe⟩ := n1 _ _ _ hN
  have hClosedSubset : ∀ {Z}, Siegel2.F.Closed2 𝒳 (coordForm θ) Z → Z ⊆ 𝒳 := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have hHomogeneousZeroClosed : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → Siegel2.F.Closed2 𝒳 (coordForm θ) {y ∈ 𝒳 | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have hDefectOfLeast : ∀ {W S}, IsLeast {S | uniformAuxiliaryCoordinateData S ∧ W ⊆ S} S → Siegel2.F.sectionMassDefect 𝒳 (coordForm θ) uniformAuxiliaryCoordinateData W =
      (Siegel2.F.dim 𝒳 (coordForm θ) S : ℤ) - Siegel2.F.dim 𝒳 (coordForm θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - Siegel2.F.dim 𝒳 (coordForm θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact hScaledLe _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, uniformAuxiliaryCoordinateData S → W ⊆ S → Siegel2.F.sectionMassDefect 𝒳 (coordForm θ) uniformAuxiliaryCoordinateData W ≤
      (Siegel2.F.dim 𝒳 (coordForm θ) S : ℤ) - Siegel2.F.dim 𝒳 (coordForm θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have hNestedSubvarieties : ∀ {W S}, Siegel2.F.Subvariety2 𝒳 (coordForm θ) W → Siegel2.F.Subvariety2 𝒳 (coordForm θ) S → W ⊆ S →
      Siegel2.F.dim 𝒳 (coordForm θ) S ≤ Siegel2.F.dim 𝒳 (coordForm θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((hCubicLe W u).2 S v (x.ssubset_of_ne n)).not_ge y
  obtain ⟨U₀, bot⟩ := bot
  have : Nonempty Λ := ⟨U₀⟩
  obtain ⟨en, hEnSurjective⟩ := exists_surjective_nat Λ
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, TorsionMatrixCompatibility U y ∧ S n = relfinrank_bounds_of_orbit_card (ws U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := hEnSurjective U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := ultrafilter_eventually_const_of_finite2 𝒰 (fun n => Siegel2.F.dim 𝒳 (coordForm θ) (W n)) (finite_Iic _) fun n => hScaledLe _ _ (op n).2.1
  obtain ⟨m, hm⟩ := ultrafilter_eventually_const_of_finite2 𝒰 (fun n => Siegel2.F.dim 𝒳 (coordForm θ) (S n)) (finite_Iic _) fun n => hScaledLe _ _ (hClosedSubset (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨U₀, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    obtain ⟨o, o'⟩ := bot y (hClosedSubset (op n).1.1 hy)
    have e := hNestedSubvarieties (alg U₀ y o).1 (op n).1 (fun x x1 => by
      obtain ⟨hMax2, r, -, e⟩ := o' x x1
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨hMax2, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨U₀, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, hZSpec20, hMinimal13⟩ := hN.wf {Z | Siegel2.F.Closed2 𝒳 (coordForm θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := hZSpec20.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, g1, g2, h0, 𝒪, hOSpec, hSizeBound, hGLe⟩ := hgZero2 y₁ (hClosedSubset hZSpec20.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (hMinimal13 ⟨hOneLeITwo _ _ hZSpec20.1 (hHomogeneousZeroClosed g1), (hZSpec20.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  choose 𝓡 hRelSpec2 using rel c₀
  have hEventuallyAvoidClosed : ∀ {Z}, Siegel2.F.Closed2 𝒳 (coordForm θ) Z → ∀ v ∈ Ω, pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ Ω ∧ pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(mem v u), fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (hOmegaOpen.mem_nhds u) (((analyticAt_aeval2 (γ := fun v => θ (pt v)) (fun i => hComp10 i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  have hExistsNonzero : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (hClosedSubset (op n).1.1 v.1) fun x => v.2 ⟨hClosedSubset (op n).1.1 v.1, x⟩⟩
  replace k2 := (k2 _ _ _ _ _ hModel21).2 c₀
  have hMemOfChartZeroLocus : ∀ y ∈ 𝒳, θ y c₀ ≠ 0 → embed2 θ c₀ y ∈ zeroLocus ℂ (hSegment θ c₀ V) → y ∈ V := fun y u v x =>
    (k2.1 V hV hExistsNonzero).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (eq_of_close θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have G : ∀ n, Siegel2.F.dim 𝒳 (coordForm θ) (W n) = w + 1 ∧ Siegel2.F.dim 𝒳 (coordForm θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → ι → ℂ) (η : _ → Fin m → ℂ) (R : _ → Matrix N N ℂ) (W' : Set A), Siegel2.F.Closed2 𝒳 (coordForm θ) W' ∧
      (∃ O ∈ 𝒪, s 0 ∈ O) ∧ (∀ y ∈ V, y ∉ W' → ∀ z, CongruentLevel (pl y) ε (quadraticCombination l z) → y ∈ W n) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ EntrywiseAnalyticAt R 0) ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∈ Ω ∧ pt (s τ) ∉ W') ∧ (pt (s τ) ∈ W n ∧ ((1 - pl (pt (s τ))) * quadraticCombination l (η τ) = 0 ∧
        quadraticCombination l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧ ε * quadraticCombination l (η τ) = quadraticCombination l (η τ) * ε) ∧
        ∀ i, embed2 θ c₀ (pt (s τ)) (j i) = embed2 θ c₀ (pt (s 0)) (j i) + τ i := fun n ⟨e1, e2, e3⟩ => by
    obtain ⟨⟨U, y, o, hUSpec⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := hAlphaLe _ (hOneLeITwo _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨hFamilySpec, hFamilyAux⟩ := hOneLeConst _ ((f1.diff (t := {W n})).insert {y ∈ 𝒳 | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [hHomogeneousZeroClosed g1, u.1.1.1.1])
    have hZeroSetSubsetUnion := subset_sUnion_of_mem (mem_insert {y ∈ 𝒳 | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => Siegel2.F.Subvariety2 𝒳 (coordForm θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec (W n) _ c₀ U y (op n).1 hFamilySpec (fun u => by
      obtain ⟨Y, rfl | ⟨hvMem9, y2⟩, v⟩ := hFamilyAux _ (op n).1 u
      · exact e3 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y hvMem9.1.1 x (hvMem9.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (hvMem9.1.2.trans inter_subset_right))
      have scaled_C_zero_add_beta_le_C_zero_aux := (hCubicLe _ (op n).1).2 Y hvMem9.1.1 x
      rw [hDefectOfLeast (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (hZeroSetSubsetUnion ⟨u, z⟩)) o (hUSpec ▸ sub)
    rw [e1, ← (alg U y o).2, ← hUSpec, e2] at sc
    obtain ⟨l, j, s, η, R, c1, a1, a2, a3, hSelectionAux⟩ := sc
    refine ⟨l, j, s, η, R, _, hFamilySpec, hSizeBound _ a2 fun z => a3 (hZeroSetSubsetUnion ⟨mem _ a2, z⟩), fun x u v z q => ?_, a1,
      (a1.1.continuousAt.eventually (hEventuallyAvoidClosed hFamilySpec _ a2 a3)).and hSelectionAux⟩
    obtain ⟨Y, hvMem9, y2⟩ := f2.subset ⟨u, c1 x (hClosedSubset hV.1 u) z q⟩
    exact by_contra fun nn => v ⟨Y, Or.inr ⟨hvMem9, fun e => nn (e.subset y2)⟩, y2⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s₀ η R W' hOneLe11 G2 hApprox49 hTwoLeShift hLocal45 using G
  obtain ⟨O, hO, P⟩ := (Ultrafilter.eventually_exists_mem_iff hOSpec).1 ((hw.and (hm.and hh)).mono fun n u =>
    (G2 n u).imp fun O v => And.intro v.1 (And.intro u v.2))
  obtain ⟨hDoubleG, hO3, σ, _, e, x₀, H, vecField, a, B, hDoubleBound, hLocalSpec⟩ := hGLe O hO
  let φ := fun (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (v : ι → ℂ) => productPoint (x₀ v) (H v) l
  obtain ⟨a', F⟩ : ∃ a', ComplexFlowFamily O φ vecField a' := exists_flow_family_of_twisted_block _ hO3 hDoubleBound fun v u => (hLocalSpec v u).2
  replace F := F.ext (ρ := Fin m ⊕ N × N)
  have hRestrictedSumElimEq : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl ∘ e =
    embed2 θ c₀ (pt (v ∘ Sum.inl)) := fun l v u => (hLocalSpec _ u).1.1
  have zc : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ projectorLocus e m (hSegment θ c₀ V) π ε →
      pt (v ∘ Sum.inl) ∈ V ∧ CongruentLevel (pl (pt (v ∘ Sum.inl))) ε (quadraticCombination l fun i => v (.inr (.inl i))) := fun l v u z => by
    obtain ⟨⟨x0, scaled_C_zero_add_beta_le_C_zero_aux, hInvProj, hDyadicRest⟩, -, x1, -⟩ := hLocalSpec _ u
    refine (mem_combinedLocus_twisted_iff.1 z).imp (fun z => hMemOfChartZeroLocus _ (mem _ (hDoubleG _ u).1) (hDoubleG _ u).2 ((congrArg (· ∈ _) x0).mp z))
      (And.imp (hMax2 x1 scaled_C_zero_add_beta_le_C_zero_aux hInvProj _ _).1 fun z => ((isUnit_iff_isUnit_det _).2 x1.isUnit).mul_left_cancel ?_)
    rwa [← mul_assoc ε, hDyadicRest, mul_assoc, mul_assoc] at z
  let s := fun n τ => Sum.elim (s₀ n τ) (Sum.elim (η n τ) fun p : N × N => (R n τ * (H (s₀ n τ))⁻¹ * π) p.1 p.2)
  have hEventuallyMemO := fun n u (v : s₀ n 0 ∈ O) => (hLocal45 n u).and ((hTwoLeShift n u).1.continuousAt.eventually (hO3.mem_nhds v))
  obtain ⟨j₀, hj⟩ := ultrafilter_eventually_const_of_finite2 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := exists_finite_defining_subset2 (hSegment θ c₀ V : Set (MvPolynomial κ ℂ))
  obtain ⟨l₀, β, t₀, hTimeMem, hBetaSpec, hTimeRelation, hPathSpec, b, hCoordPolynomial, hEndpointRelation⟩ := ultrafilter_arc_bound_complex flow_dimension_from_factorization F (Sum.inl ∘ Sum.inl ∘ e) j₀ 𝒰 l s (combinedLocus_is_zero_locus e m (hSegment θ c₀ V) π ε)
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨analyticAt_pi_iff.2 (by
      obtain ⟨a1, a2, a3⟩ := hTwoLeShift n u.1.1
      have x := (hLocalSpec _ u.1.2).2.2
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 a2 i,
        (EntrywiseAnalyticAt.mul a3 fun p q => (EntrywiseAnalyticAt.inv2 x.2.1 x.1 p q).comp a1).mul (EntrywiseAnalyticAt.const _) p.1 p.2]), u.1.2, (hEventuallyMemO n u.1.1 u.1.2).mono fun τ v => by
      obtain ⟨⟨x0, scaled_C_zero_add_beta_le_C_zero_aux, hInvProj, hDyadicRest⟩, -, x1, -⟩ := hLocalSpec _ v.2
      refine ⟨mem_combinedLocus_twisted_iff.2 ⟨fun f y => y _ ⟨_, ⟨(op n).2.1 v.1.2.1.1, (hDoubleG _ v.2).2⟩, x0.symm⟩, (hMax2 x1 scaled_C_zero_add_beta_le_C_zero_aux hInvProj _ _).2 v.1.2.1.2.1, ?_⟩, fun i =>
        (congrFun x0 _).trans ((u.2 ▸ v.1.2.2 i).trans (congrArg (· + τ i) (congrFun (hLocalSpec _ u.1.2).1.1 _).symm))⟩
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) hDyadicRest).trans ((mul_assoc _ _ _).trans
        ((congrArg _ v.1.2.1.2.2).trans (mul_assoc _ _ _).symm)))⟩)
  have hβ : Siegel2.IsHolomorphicAtIdentity β := differentiableOn_pi.1 hBetaSpec.differentiableOn
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have hPathDoubleG := fun t u => hDoubleG _ (hPathSpec t u).1
  rw [hRestrictedSumElimEq _ _ (hPathSpec 0 z0).1, hRestrictedSumElimEq _ _ (hPathSpec t₀ hTimeMem).1] at hTimeRelation hEndpointRelation
  have hEntriesPolynomial : ∀ p : N × N, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = quadraticCombination l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [quadraticCombination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : Siegel2.IsHolomorphicAtIdentity (Siegel2.partitionEntropy fun t => quadraticCombination l₀ fun i => β t (.inr (.inl i))) := fun p => (hEntriesPolynomial p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analyticAt_aeval2 (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (hBetaSpec t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  obtain ⟨U, o, u1, hNeighborhoodSpec⟩ := as c₀ (fun t => β t ∘ Sum.inl) _ _ (fun i => hβ _) hq
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (card_bound _)).2 fun p => (hEntriesPolynomial p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, z0, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩, fun t _ => by simp [e, Siegel2.partitionEntropy]⟩)
    (fun t u => ⟨hPathDoubleG t u, (zc l₀ _ (hPathSpec t u).1 (hPathSpec t u).2).2⟩) ⟨t₀, hTimeMem, fun e => hTimeRelation (congrArg (embed2 θ c₀) e)⟩
  have hPolynomialResult := hNeighborhoodSpec b fun i => (hCoordPolynomial i).imp fun f x => ⟨x.1, fun t u => by simpa only [hRestrictedSumElimEq _ _ (hPathSpec t u).1] using x.2 t u⟩
  rw [Fintype.card_fin] at hPolynomialResult
  refine ⟨U, (P.and hEndpointRelation).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, hvMem9, y2, hvEq2⟩, v, hTauSpec⟩ := (u.2.and_eventually (hEventuallyMemO n u.1.1 u.1.2)).exists
  rw [hRestrictedSumElimEq _ (s n τ) hTauSpec] at y2
  replace u := u.1
  have hPointMem : pt (s n τ ∘ Sum.inl) ∈ 𝒳 := mem _ v.1.1
  have p0 : θ (pt (s n τ ∘ Sum.inl)) c₀ ≠ 0 := (hDoubleG _ hTauSpec).2
  have hZeroLocusY : ∀ q ∈ Y, q ∈ zeroLocus ℂ (hSegment θ c₀ V) := fun q x => (hA q).1 fun f y => (eval_rename2 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((eval_rename2 _ _ f).trans ((hA _).2 (hRestrictedSumElimEq _ _ (hPathSpec t₀ hTimeMem).1 ▸ (hPathSpec t₀ hTimeMem).2.1 :) f y)))
  have hExistsNonzeroW : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (hClosedSubset (op n).1.1 v.1) fun x => v.2 ⟨hClosedSubset (op n).1.1 v.1, x⟩⟩
  have hIdealLe : vanishingIdeal ℂ Y ≤ hSegment θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, hgSpec, hgZero2⟩ := exists_nonzero_poly_in_larger_ideal k1_2 (k2.1 _ (op n).1 hExistsNonzeroW).1 (left_lt_sup.2 nn) ((tensor2 _ c₀ (op n).1 hExistsNonzeroW).symm.trans u.1.1).le j₀
    refine hgSpec (hvEq2 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      ((hEventuallyAvoidClosed (hOneLe11 n u.1) _ v.1.1 v.1.2).and (hO3.mem_nhds hTauSpec))) g fun x hyMem22 hYMem22 hYSpec28 => (congrArg (fun y => eval (y ∘ j₀) g) (hRestrictedSumElimEq _ x hyMem22.2)).trans
        ((eval_rename j₀ (embed2 θ c₀ (pt (x ∘ Sum.inl))) g).symm.trans ?_))
    have z := zc _ x hyMem22.2 hYMem22
    exact (show hSegment θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (embed2 θ c₀ (pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨hApprox49 n u.1 _ z.1 hyMem22.1.2 _ z.2, (hDoubleG _ hyMem22.2).2⟩, rfl⟩) fun f y => y _ (hRestrictedSumElimEq _ x hyMem22.2 ▸ hYSpec28)) hgZero2
  generalize pt (s n τ ∘ Sum.inl) = p at hPointMem p0 y2
  let 𝒞 := ⋃ y ∈ {y | TorsionMatrixCompatibility U y ∧ p ∈ relfinrank_bounds_of_orbit_card {y}},
    {Y | Maximal (fun Y => Siegel2.F.Subvariety2 𝒳 (coordForm θ) Y ∧ Y ⊆ V ∩ relfinrank_bounds_of_orbit_card (ws U y)) Y}
  have hFamilyCountable : 𝒞.Countable := Countable.biUnion (left_independent_input_proof U p)
    fun y x => (hAlphaLe _ (hOneLeITwo _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have hExistsCoveringMember : ∀ E, Siegel2.F.Subvariety2 𝒳 (coordForm θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, e3⟩ 𝒟 hSubfamily hChartCover => by
    obtain ⟨C, rfl | x, x'⟩ := cast_val_of_dvd E _ e1 ((hFamilyCountable.mono hSubfamily).insert {y ∈ 𝒳 | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [hHomogeneousZeroClosed (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (hSubfamily x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => hChartCover y x fun z' => z ⟨hClosedSubset e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) e3, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, hESubsetC⟩ := hExistsCoveringMember _ (op n).1 hExistsNonzeroW {C ∈ 𝒞 | b + w ≤ Siegel2.F.dim 𝒳 (coordForm θ) C} (sep_subset _ _) fun x x1 scaled_C_zero_add_beta_le_C_zero_aux => by
    have hStabX := hClosedSubset (op n).1.1 x1
    obtain ⟨Q, cartanForm_map_one, complement_mul_add, hAdEqNeg, hZeroImp⟩ := (y2 (embed2 θ c₀ x) (hvMem9.subset fun f y => hIdealLe y _ ⟨x, ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (k2.2 Q ((show hSegment θ c₀ 𝒳 ≤ hSegment θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨hClosedSubset hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => hZeroLocusY z (hZeroImp z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 cartanForm_map_one
      ((hModel21.ratIndicator x hStabX).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [embed2, Finset.prod_eq_zero_iff, scaled_C_zero_add_beta_le_C_zero_aux] using hAdEqNeg _ y)⟩)
    have hxMemLocus : x ∈ gradingPoly 𝒳 θ Q := ⟨hStabX, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (eq_of_close θ c₀ x).symm).trans (hAdEqNeg f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero scaled_C_zero_add_beta_le_C_zero_aux))⟩
    obtain ⟨C, c1, c2⟩ := hExistsCoveringMember _ e1 ⟨x, hxMemLocus, scaled_C_zero_add_beta_le_C_zero_aux⟩ 𝒞 subset_rfl fun q hZSpec20 hMinimal13 => by
      have hEvalZero := hZeroImp (a := embed2 θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨hZSpec20, hMinimal13⟩, rfl⟩
      obtain ⟨y, hyMem22, hYMem22, hYSpec28⟩ := (hRelSpec2 U p hPointMem q hZSpec20.1 p0 hMinimal13).1 fun f y => (y2 _ hEvalZero).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩))
        ((hRelSpec2 U _ (mem _ (hPathDoubleG 0 z0).1) _ (mem _ (hPathDoubleG t₀ hTimeMem).1) (hPathDoubleG 0 z0).2 (hPathDoubleG t₀ hTimeMem).2).2 ⟨_, o, hSelfSub _ rfl, hSelfSub _ (u1 t₀ hTimeMem)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (hAlphaLe _ (hOneLeITwo _ _ hV.1 (alg U y hyMem22).1.1)).2.subset ⟨hMemOfChartZeroLocus q hZSpec20.1 hMinimal13 (hZeroLocusY _ hEvalZero), hYSpec28⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨hyMem22, hYMem22⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (complement_mul_add.trans ((tensor2 _ c₀ e1 ⟨x, hxMemLocus, scaled_C_zero_add_beta_le_C_zero_aux⟩).trans (congrArg _ e2)).ge).trans (hScaledLe _ _ c2)⟩, c2 hxMemLocus⟩
  obtain ⟨y, ⟨hyMem22, -⟩, hyMem⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, hyMem22, rfl⟩ (hyMem.1.2.trans inter_subset_right)
  have d2 := (alg U y hyMem22).2
  have d3 := u.1.1
  have hWnSpec := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C hyMem.1.1 (hESubsetC.ssubset_of_ne nn) (hyMem.1.2.trans inter_subset_left)
    rw [hDefectOfLeast (hS n)] at this
    omega
  exact ⟨y, hyMem22, hNestedSubvarieties (s0.1 _ (hS n).1.1) (alg U y hyMem22).1 ((hS n).2 ⟨⟨U, y, hyMem22, rfl⟩, hyMem.1.2.trans inter_subset_right⟩) (by omega)⟩

end MixedShimura3.G
