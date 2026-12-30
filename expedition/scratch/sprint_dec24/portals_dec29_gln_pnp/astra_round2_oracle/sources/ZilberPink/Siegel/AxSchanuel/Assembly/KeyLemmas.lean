import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02
import ZilberPink.Siegel.AxSchanuel.Assembly.MatrixDerivative
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem tightIdealNormalisedOfParts_holds : TightIdealNormalisedOfParts := by
  intro j1 j3 j4 k4f a1d a4a a5 g d e _ _ h S Γ hcov hconn g' X 𝔫 hn p hp 𝔪 hm
  set L := realSpan (𝔫 : Set (Mat g' ℚ)) with hL
  let Jq : Tot g d e → Mat g' ℝ := fun q => SiegelComplexStructureOfCoords (X.pr q.2.1)
  have hsq : ∀ q ∈ S, Jq q * Jq q = -1 := fun q hq => (j1 g' _ (X.an q hq).2).2.1.1
  have hnor : ∀ q ∈ S, Normal (Jq q) L := fun q hq => hn.normal _ ⟨q, hq, rfl⟩
  have hdf : ∀ q ∈ S, Jq q - Jq p ∈ L := fun q hq => hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  obtain ⟨hi1, hi2⟩ := a5 g' (Jq p) L (hsq p hp) (a1d g' 𝔫).1 (hnor p hp)
  set 𝔦 := (L ⊓ pp (Jq p)) ⊔ commutatorSpan ((L ⊓ pp (Jq p) : Submodule ℝ _) : Set (Mat g' ℝ)) with h𝔦
  have hle : ∀ L' : Submodule ℝ (Mat g' ℝ), L ⊓ pp (Jq p) ≤ L' → (∀ a ∈ L', ∀ b ∈ L', a * b - b * a ∈ L') →
      𝔦 ≤ L' := fun L' h1 h2 => sup_le h1 (Submodule.span_le.2 (by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact h2 a (h1 ha) b (h1 hb)))
  have hiL := hle L inf_le_left (a1d g' 𝔫).1
  have him := hle _ hm (a1d g' 𝔪).1
  have hni : ∀ q ∈ S, Normal (Jq q) 𝔦 := fun q hq a ha => by
    have := 𝔦.add_mem (hi1 a ha) (hi2 _ (hdf q hq) a ha)
    convert this using 1
    noncomm_ring
  have hcont : ContinuousOn Jq S := fun q hq => ContinuousAt.continuousWithinAt <|
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      ContinuousAt.comp (f := fun q : Tot g d e => X.pr q.2.1) ((j3 g').2.1 i j _ (X.an q hq).2).continuousAt
        (ContinuousAt.comp (f := fun q : Tot g d e => q.2.1) (X.an q hq).1.continuousAt (by fun_prop))
  have hkey : ∀ q ∈ S, L ⊓ pp (Jq q) ≤ 𝔦 := fun q hq => by
    have h1 := a4a g' _ S Jq L hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, hnor x hx⟩) q hq p hp
    have h2 := a4a g' _ S Jq 𝔦 hconn.isPreconnected hcont (fun x hx => ⟨hsq x hx, hni x hx⟩) q hq p hp
    have h3 : 𝔦 ⊓ pp (Jq p) = L ⊓ pp (Jq p) :=
      le_antisymm (inf_le_inf_right _ hiL) (le_inf le_sup_left inf_le_right)
    have h4 : 𝔦 ⊓ pp (Jq q) = L ⊓ pp (Jq q) :=
      Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ hiL) (by rw [h1, h2, h3])
    rw [← h4]
    exact inf_le_left
  obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hcov.loc p.1 (hcov.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hc p hp (mem_ball_self hr)
  obtain ⟨han, hS⟩ := hB σ hσ
  have := k4f g d e h S Γ hcov hconn.isPreconnected g' X (realSpan (𝔪 : Set (Mat g' ℚ)))
    ⟨p.1, σ, han _ (mem_ball_self hr), Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => ⟨hS w hw, fun z => by
      have hφ : DifferentiableAt ℝ (fun y => X.pr (σ y).1) w :=
        ((AnalyticAt.comp (f := fun y => (σ y).1) (X.an _ (hS w hw)).1
          (analyticAt_fst.comp (han w hw))).differentiableAt).restrictScalars ℝ
      have hJ : ∀ i j, DifferentiableAt ℝ (fun y => SiegelComplexStructureOfCoords y i j) (X.pr (σ w).1) := fun i j =>
        ((j3 g').2.1 i j _ (X.an _ (hS w hw)).2).differentiableAt
      refine him (hkey _ (hS w hw) ⟨?_, ?_⟩)
      · exact matrixDeriv_mem_of_eventually_sub_mem L (f := fun y => SiegelComplexStructureOfCoords (X.pr (σ y).1)) (x := w)
          (fun i j => DifferentiableAt.comp (g := fun y => SiegelComplexStructureOfCoords y i j) w (hJ i j) hφ) (Jq p)
          (by
            filter_upwards [isOpen_ball.mem_nhds hw] with y hy
            exact hdf (y, σ y) (hS y hy)) z
      · rw [matrixDeriv_comp (φ := fun y => X.pr (σ y).1) (x := w) hJ hφ]
        exact (j4 g' _ (X.an _ (hS w hw)).2 _).2⟩⟩
  refine hn.least 𝔪 ?_
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  exact this q hq q' hq'

theorem K4_of_holds : K4_of := by
  intro j3 k4a k4b k4d k4e k4f g d e _ _ h S Γ hcov hconn g' X p _ _ R Λ hΛ
  obtain ⟨r, B, hB, hinj, hC⟩ := k4a p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  obtain ⟨hpsh, hlap⟩ := k4b g' p (Fin r) R B' hinj
  have hinv : ∀ γ : Γ, ∀ v ∈ HS g', logGramDet (polM R.Hp (SiegelComplexStructureOfCoords (actV (X.π γ) v))) B' = logGramDet (polM R.Hp (SiegelComplexStructureOfCoords v)) B' := by
    intro γ v hv
    obtain ⟨C, hC1, hC2⟩ := hC (R.ρ (X.π γ)) (R.ρ (X.π γ⁻¹))
      (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]) (fun b hb => ⟨hΛ γ b hb, hΛ γ⁻¹ b hb⟩)
    have h1 : (R.ρ (X.π γ)).map (Int.cast : ℤ → ℝ) * B' = B' * C.map (Int.cast : ℤ → ℝ) := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) hC1
      simp only [Matrix.map_mul] at this
      exact this
    have h2 : (C.map (Int.cast : ℤ → ℝ)).det ^ 2 = 1 := by
      have := (Int.castRingHom ℝ).map_det C
      rw [show C.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix C from rfl, ← this, ← map_pow, hC2, map_one]
    unfold logGramDet
    rw [← R.inv (X.π γ) v hv]
    have h3 : ∀ (H ρ : Matrix p p ℝ) (C' : Matrix (Fin r) (Fin r) ℝ), ρ * B' = B' * C' →
        B'ᵀ * (ρᵀ * H * ρ) * B' = C'ᵀ * (B'ᵀ * H * B') * C' := fun H ρ C' hh => by
      calc B'ᵀ * (ρᵀ * H * ρ) * B' = (ρ * B')ᵀ * H * (ρ * B') := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hh]; simp only [transpose_mul, Matrix.mul_assoc]
    rw [h3 _ _ _ h1, det_mul, det_mul, det_transpose, mul_right_comm, ← sq, h2, one_mul]
  obtain ⟨c, hc⟩ := k4d g d e h S Γ hcov hconn.nonempty g' X _ hpsh hinv
  obtain ⟨w0, σ, hσ, hev⟩ := k4e g d e h S Γ hcov g' X _ c hpsh.an.continuousOn hinv hc
  let L : Submodule ℝ (Mat g' ℝ) :=
    { carrier := {a | ∃ C : Matrix (Fin r) (Fin r) ℝ, R.dρ a * B' = B' * C}
      add_mem' := by
        rintro a b ⟨C, h1⟩ ⟨C', h2⟩
        exact ⟨C + C', by rw [map_add, Matrix.add_mul, Matrix.mul_add, h1, h2]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨C, h1⟩
        exact ⟨t • C, by rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, h1]⟩ }
  have key := k4f g d e h S Γ hcov hconn.isPreconnected g' X L ⟨w0, σ, hσ, by
    filter_upwards [hev.eventually_nhds, hσ.eventually_analyticAt] with w hw hσw
    refine ⟨hw.self_of_nhds.1, fun z => ?_⟩
    have hX := X.an _ hw.self_of_nhds.1
    have hφ : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
      AnalyticAt.comp (f := fun y => (σ y).1) hX.1 (analyticAt_fst.comp hσw)
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have h0 : w + (0 : ℂ) • z = w := by simp
    have hτ : AnalyticAt ℂ (fun t : ℂ => X.pr (σ (w + t • z)).1) 0 :=
      AnalyticAt.comp_of_eq (g := fun y => X.pr (σ y).1) hφ hl h0
    have hcst : (fun t : ℂ => logGramDet (polM R.Hp (SiegelComplexStructureOfCoords (X.pr (σ (w + t • z)).1))) B') =ᶠ[𝓝 0] fun _ => c := by
      have := hl.continuousAt.tendsto
      rw [h0] at this
      exact (this.eventually hw).mono fun t ht => ht.2
    have hz : ∀ s : ℂ, (fun u => fderiv ℝ
        (fun t : ℂ => logGramDet (polM R.Hp (SiegelComplexStructureOfCoords (X.pr (σ (w + t • z)).1))) B') u s) =ᶠ[𝓝 0] fun _ => 0 := fun s =>
      (hcst.fderiv (𝕜 := ℝ)).mono fun u hu => by simp [hu]
    obtain ⟨C, hC⟩ := hlap _ 0 hτ (by rw [h0]; exact hX.2) (by
      unfold lap
      rw [(hz 1).fderiv_eq, (hz I).fderiv_eq]
      simp)
    refine ⟨C, ?_⟩
    have hd : HasFDerivAt (fun t : ℂ => w + t • z)
        (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have := matrixDeriv_comp (𝕜 := ℝ) (f := fun y => SiegelComplexStructureOfCoords (X.pr (σ y).1)) (φ := fun t : ℂ => w + t • z) (x := 0)
      (fun i j => by
        rw [h0]
        exact DifferentiableAt.comp (g := fun y => SiegelComplexStructureOfCoords y i j) w ((j3 g').2.1 i j _ hX.2).differentiableAt
          (hφ.differentiableAt.restrictScalars ℝ))
      hd.differentiableAt 1
    rw [this, hd.fderiv, h0] at hC
    simpa using hC⟩
  intro q hq q' hq' b hb
  obtain ⟨C, hC⟩ := key q hq q' hq'
  obtain ⟨k, rfl⟩ := (hB b).1 hb
  have h1 : (fun i => ((B *ᵥ k) i : ℝ)) = B' *ᵥ fun j => (k j : ℝ) := by
    funext i
    simp [hB', mulVec, dotProduct]
  have h2 : ∀ t : Fin r → ℝ, B' *ᵥ t = ∑ j, t j • fun i => ((B *ᵥ Pi.single j 1) i : ℝ) := fun t => by
    funext i
    simp [hB', mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [h1, mulVec_mulVec, hC, ← mulVec_mulVec, h2]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_image_of_mem (fun (b : p → ℤ) i => (b i : ℝ)) ((hB _).2 ⟨_, rfl⟩)))

theorem K5_of_holds : K5_of := by
  intro had hsum k4 g d e _ _ h S Γ hcov hconn g' X q hq q' hq'
  obtain ⟨R, hρ, hd⟩ := had g'
  obtain ⟨R', hρ', hd'⟩ := hsum g' _ (NN g' × NN g') R
  have hblk : ∀ (K : Type) [CommRing K] (A B : Matrix (NN g' × NN g') (NN g' × NN g') K),
      (blockDiagonal fun _ : NN g' × NN g' => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((NN g' × NN g') × (NN g' × NN g') → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => R.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, R'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (R'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, hρ', hblk, map_mul]
  have key := k4 g d e h S Γ hcov hconn g' X _ R' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  set a := SiegelComplexStructureOfCoords (X.pr q.2.1) - SiegelComplexStructureOfCoords (X.pr q'.2.1) with ha
  let Φ : ((NN g' × NN g') × (NN g' × NN g') → ℝ) →ₗ[ℝ] (Mat g' ℝ → Mat g' ℝ) :=
    { toFun := fun t b => of fun i j => ∑ y : NN g' × NN g', t ((i, j), y) * b y.1 y.2
      map_add' := fun t t' => by
        funext b; ext i j
        simp only [of_apply, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c t => by
        funext b; ext i j
        simp only [of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }
  have hent : ∀ γ (x y : NN g' × NN g'), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : NN g' × NN g' => (single y.1 y.2 1 : Mat g' ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  let A : Submodule ℝ (Mat g' ℝ → Mat g' ℝ) := Submodule.span ℝ (AdR ℝ '' (X.π.range : Set (Sp g')))
  have hA : ∀ b ∈ Λ, Φ (fun i => (b i : ℝ)) ∈ A := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      refine Submodule.subset_span ⟨X.π γ, ⟨γ, rfl⟩, ?_⟩
      funext b; ext i j
      simp only [Φ, AdR, spR, LinearMap.coe_mk, AddHom.coe_mk, of_apply, hent, Matrix.mul_apply, map_apply,
        Int.cast_mul, Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    | zero =>
      convert A.zero_mem using 1
      rw [← map_zero Φ]
      congr 1
      funext i
      simp
    | add x y _ _ hx hy =>
      rw [show (fun i => (((x + y) i : ℤ) : ℝ)) = (fun i => (x i : ℝ)) + fun i => (y i : ℝ) from
        funext fun i => by simp, map_add]
      exact A.add_mem hx hy
    | smul t x _ hx =>
      rw [show (fun i => (((t • x) i : ℤ) : ℝ)) = (t : ℝ) • fun i => (x i : ℝ) from
        funext fun i => by simp, map_smul]
      exact A.smul_mem _ hx
  have h1 := Submodule.span_le (p := A.comap Φ) |>.2 (by rintro _ ⟨b, hb, rfl⟩; exact hA b hb) key
  have h2 : (fun x : (NN g' × NN g') × (NN g' × NN g') => ((R.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h2, hd', hblk, mul_one] at h1
  obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).1 h1
  classical
  refine ⟨s, fun γ => if h : γ ∈ s then c ⟨γ, h⟩ else 0, fun γ hγ => hs hγ, fun b => ?_⟩
  have := congrFun hc b
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply] at this
  rw [← Finset.sum_coe_sort]
  simp only [Finset.coe_mem, dif_pos]
  rw [this]
  ext i j
  exact (congrFun (hd a b) (i, j)).symm

end SiegelZilberPink.AxSchanuelOnArc
