import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.E.EffectiveCorrespondence
open FiniteLengthSystem PP
open AbcFoundations.JetTheory (Kb)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : BlockActionData dep)

private theorem moved_main_le {t : WittPolynomials.Var dep → ℕ} {C₀ : ℝ} (h : S.Gen t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : WittPolynomials.Var dep → Witt S.p) (T : Finset ι)
    (hmove : ∀ d (c : ℝ), c ≤ ∑ β ∈ above dep T, (S.P.A + S.P.Δ - 3 - AutomorphicFormDictionary.dr S.p (blockOrder₂ dep) S.dd d β) →
      (S.m.a.G.sub {d}).mapEnd (pv S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : WittPolynomials.Mon dep}
    (ha : WittPolynomials.generatorDegree₂ S.p (WittPolynomials.towerIndicator T) a ≤
      θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) {J : S.m.N.toPP.defEnd}
    (hJ : J ∈ WittPolynomials.piece S.p (PrimeFieldClosure₂ S.p) (dep := WittPolynomials.blockOrder dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.dd + β.1.2)) :
    (S.cell t).mapEnd (WittPolynomials.val (dep := WittPolynomials.blockOrder dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((above dep T).card * S.P.A - θ)) := by
  rw [Sub.mapEnd_mul, Sub.mapEnd_mul]
  refine (Sub.mapEnd_mono _ ((Sub.mapEnd_mono J (S.map_ϱ a t)).trans (S.map_piece hJ _))).trans ?_
  refine S.m.a.G.mapEnd_sub_le ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine hmove _ _ ?_
  have each : ∀ β ∈ above dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.dr (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.dd + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (MirrorLengths.p_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [MirrorLengths.auxOperator_add_eq S d w β, (MirrorLengths.degree_bounds_on_generatorCell_add h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum each)
  rw [← hs, MirrorLengths.blockDegree_eq_sum₂] at ha
  simp only [← MirrorLengths.chi_above, MirrorLengths.sum_chi] at ha
  have card : ((above dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittPolynomials.Var dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.Δ_ge]) (by linarith [S.Δ_ge])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem map_cell_le_movedLetter {t : WittPolynomials.Var dep → ℕ} {C₀ : ℝ} (h : S.Gen t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : WittPolynomials.Var dep → Witt S.p} {e : WittPolynomials.O (Kb S.p) dep}
    (T : Finset ι) (θ : ℝ) (htr : IsTranslation S.dd S.m.a.T S.h.ϱ e x)
    (hmove : ∀ d (c : ℝ), c ≤ ∑ β ∈ above dep T, (S.P.A + S.P.Δ - 3 - AutomorphicFormDictionary.dr S.p (blockOrder₂ dep) S.dd d β) →
      (S.m.a.G.sub {d}).mapEnd (pv S.m.a.T x) ≤ S.m.lift (Y c)) :
    (WittPolynomials.blockDegreeLE S.p dep (PrimeFieldClosure₂ S.p) (WittPolynomials.towerIndicator T)
        (θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)).map (LinearMap.mulLeft (PrimeFieldClosure₂ S.p) e) ≤
      MirrorLengths.into S t (S.m.lift (S.X.M S.P ⊓ Y ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (MirrorLengths.restrictSupport_le fun a ha => ?_)
  obtain ⟨J, hJ, err⟩ := htr
  have main := (moved_main_le S h x T hmove ha hJ).trans (MirrorLengths.lift_le_letter _)
  have small := (MirrorLengths.err_le err ((S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P))
  rw [← Sub.mapEnd_mul] at small
  have total := (Sub.mapEnd_add_le _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem mirror_tensor_cell_le_circle {t : WittPolynomials.Var dep → ℕ} {C₀ : ℝ} (h : S.Gen t C₀) {y : ι → Witt S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : IsMovedStep S y T Y) (θ : ℝ) :
    S.mt t (WittPolynomials.ann S.p dep (Kb S.p) S.P.N (WittPolynomials.indGt dep (Kb S.p) y (WittPolynomials.towerIndicator T)
        (θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ))) ≤
      S.circ t (S.X.M S.P ⊓ Y ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P) := by
  obtain ⟨x, e, fat, tr, mv⟩ := hY.move
  rw [← fat.2 _ S.N_le_p]
  refine tens_le.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.col_le_circ h φ le_sup_right (map_cell_le_movedLetter S h T θ tr mv hφ)

private theorem moved_mirror_mono {y : ι → Witt S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : IsMovedStep S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    WittPolynomials.ann S.p dep (Kb S.p) S.P.N (WittPolynomials.indGt dep (Kb S.p) y (WittPolynomials.towerIndicator T) θ) ≤
      WittPolynomials.ann S.p dep (Kb S.p) S.P.N (WittPolynomials.indGt dep (Kb S.p) y (WittPolynomials.towerIndicator T) θ') := by
  obtain ⟨x, e, fat, -⟩ := hY.move
  rw [← fat.2 _ S.N_le_p, ← fat.2 _ S.N_le_p]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrank_moved (y : ι → Witt S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (PrimeFieldClosure₂ S.p) (WittPolynomials.ann S.p dep (Kb S.p) S.P.N
        (WittPolynomials.indGt dep (Kb S.p) y (WittPolynomials.towerIndicator T) θ)) : ℝ) =
      MirrorLengths.cnt S (fun β => chi (above dep T) β) θ := by
  rw [WittPolynomials.finrank_fatPoint_eq_ncard, MirrorLengths.cnt]
  simp only [MirrorLengths.chi_above]
  exact congrArg (fun s : Set (WittPolynomials.Mon dep) => (s.ncard : ℝ))
    (Set.ext fun a => (MirrorLengths.mem_pts S _ θ a).symm)

private theorem length_movedLetter_le {y : ι → Witt S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : IsMovedStep S y T Y)
    (θ : ℝ) : lg (S.X.M S.P ⊓ Y ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P) - lg (S.X.O S.P) ≤
      (gl (blockOrder₂ dep) S.κ).real (S.P.cylinderX₂ (Reg (fun β => chi (above dep T) β)
        (θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact MirrorLengths.length_letterT_sub_le_measure_levelCylinder S.X S.P (by linarith [S.Δ_ge]) _ _ θ

theorem movedLetterOf : MovedLetterOf := by
  intro circS layerS cntS ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := MirrorLengths.wt_chi hT
  have wide : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ with hθ'
  set Z := S.X.M S.P ⊓ Y ((above dep T).card * S.P.A - θ) ⊔ S.X.O S.P with hZ
  set b := fun c : ℝ => WittPolynomials.ann S.p dep (Kb S.p) S.P.N
    (WittPolynomials.indGt dep (Kb S.p) y (WittPolynomials.towerIndicator T) c) with hb
  have below : S.mt t (b θ') ≤ S.circ t Z := mirror_tensor_cell_le_circle S h hY θ
  have below' : S.mt t (b θ') ≤ S.mt t (b θ) :=
    MirrorLengths.tensorGeneratorCell_mono S t (moved_mirror_mono S hY (show θ' ≤ θ by linarith))
  have tri := ValLat.d1_triangle (S.circ t Z) (S.mt t (b θ')) (S.mt t (b θ))
  rw [ValLat.d1_comm _ (S.mt t (b θ')), ValLat.d1_of_le below, ValLat.d1_of_le below'] at tri
  simp only [val_eq_length, MirrorLengths.length_mt_eq_finrank_mul_cell, hb, finrank_moved] at tri
  have len := (abs_le.1 (circS dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.O_le_M))).2
  have letter := length_movedLetter_le S hY θ
  have flat := (abs_le.1 (MirrorLengths.gl_near S (fun β => chi (above dep T) β)
    (θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ))).2
  have cut := (MirrorLengths.regionVolume_mono S _ (c := θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (layerS dep S _ θ' hτ)
  have low := MirrorLengths.regionVolume_le_count_mul_length h hτ θ'
  have high := cntS dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : letterTConst (nb dep) C₀ * S.P.ε * S.X.l0 S.P = cCirc (nb dep) C₀ * S.P.ε * S.X.l0 S.P +
      20 * (Fintype.card (WittPolynomials.Var dep) : ℝ) * S.P.ε * S.X.l0 S.P + layerCountConst (nb dep) * S.P.ε * S.X.l0 S.P +
      cCnt (nb dep) C₀ * S.P.ε * S.X.l0 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.l0 S.P) := by
    simp only [letterTConst, AbcNumberFields.E.EffectiveCorrespondence.nb]; ring
  show _ ≤ letterTConst (nb dep) C₀ * S.P.ε * S.X.l0 S.P
  rw [split]
  linarith

end AbcNumberFields.DegreeFree
