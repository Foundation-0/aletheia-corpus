import AbcConjecture.NumberFields.Effective.SymmetryLemma.StatementPrerequisites
import AbcConjecture.Foundations.Places.TwistBound.GridBound
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationOperations

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Spread.SymmetryLemma.Double
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Spread

theorem centre_box_comm {L : Type*} [RkLat L] (u v : Fil L) : u.ctr ⊞₂ v.ctr = (u ⊞₂ v).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

theorem dep_mono {Γ : Type} {E : NameSampleSpace → Γ} {J J' : Finset Name} (h : DependsOn E (J : Set Name)) (hJ : J ⊆ J') :
    DependsOn E (J' : Set Name) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hJ (Finset.mem_coe.1 hi)))

theorem cover {ι : Type} (W : Finset ι) (q : ι → Finset Name → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset Name, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hJ⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hJ
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem norm_step {X r D δ : ℝ} (hX0 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have h2r : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := pow_le_pow_left₀ (by positivity) h2r 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hX0 hB two_ne_zero).1 hsq

theorem norm_centre_box_smul_sq {A : Arith} (g : GG) (y : A.M.F) :
    nrm (y ⊞₂ g • y).ctr ^ 2 = 4 * nrm y.ctr ^ 2 - dist y (g • y) ^ 2 := by
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have hnm : nrm (g • y).ctr = nrm y.ctr := TwistBound.norm_centered_move g y
  have hmean : (g • y).mean = y.mean := LeveledPartitionPartyModel.mean_mv A.toLeveledPartitionPartyModel g y
  have e1 := HCone.nrm_box_sq y.ctr (g • y).ctr
  have e2 := HCone.dist_sq_eq y.ctr (g • y).ctr
  have e3 : dist y (g • y) ^ 2 = dist y.ctr (g • y).ctr ^ 2 := by
    rw [Fil.dist_sq_eq_dist_centered_sq_add hm y (g • y), hmean]; ring
  rw [← centre_box_comm]
  rw [hnm] at e1 e2
  linarith

theorem symDouble (hR : RepresentativeLaws) (hX : ExchangeIndependent) (hD : DistEqOfIndep) (hF : FarOn) : SymDouble := by
  classical
  have hT : Transfer := hR.2.2.2.1
  have hLM : LowMv := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m hLow hSym he hroom
  obtain ⟨hFin, hIL, hDy⟩ := id hLow
  have hLowMv : ∀ g : GG, S.Low (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hLM d y S.Rm g hFin hIL
    exact (show A.Fin' (g • y) ∧ HarderNarasimhan.IsIntegerLabel (g • y) S.Rm ∧ d.D (g • y) ≤ S.Dm from ⟨a, b, c.le.trans hDy⟩)
  have htr : 0 ≤ S.tr := Real.sqrt_nonneg _
  have hmv : ∀ (P : Nat.Primes) (k : GG), A.reduceFiltration P (k • y) = k • A.reduceFiltration P y := fun P k => A.reduceFil_move P k y
  obtain ⟨B1, hB1, h1⟩ := hSym
  obtain ⟨N₀, hN₀⟩ := cover S.W (fun P J => P ∉ B1 → ∃ (Γ : Type) (E : NameSampleSpace → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set Name) ∧ Indep E (JetTheory.CoordinateRestriction₂ I) ∧ (∀ h : GG, variableMap₂ h E = E → h • w = w) ∧
      dist (A.reduceFiltration P y) w ≤ e)
    (fun P J J' hJ hq hP => by
      obtain ⟨Γ, E, w, hE, hrest⟩ := hq hP
      exact ⟨Γ, E, w, dep_mono hE hJ, hrest⟩)
    (fun P hP => by
      by_cases hPB : P ∈ B1
      · exact ⟨∅, fun h => absurd hPB h⟩
      · obtain ⟨Γ, E, w, hInd, hfix, hdist⟩ := h1 P hP hPB
        obtain ⟨J, hJ⟩ := hInd.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hJ, hInd, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ B1 → ∃ (Γ : Type) (E : NameSampleSpace → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset Name) : Set Name) ∧ Indep E (JetTheory.CoordinateRestriction₂ I) ∧
      (∀ h : GG, variableMap₂ h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e := fun P hP hPB => by
    obtain ⟨Γ, E, w, hE, hrest⟩ := hN₀ P hP hPB
    exact ⟨Γ, E, w, dep_mono hE Finset.subset_union_right, hrest⟩
  obtain ⟨g, K', hK', hEx⟩ := JetTheory.exists_exchange_disjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hd1 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hd2 : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' => Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hsub1 : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have hOff : FixesNamesIn I g := by
    unfold FixesNamesIn; exact ⟨(I ∪ N₀) \ I ∪ K', hd1, (JetTheory.ExchangesNames.renaming hEx).1⟩
  obtain ⟨g', N', hNN', hfar, hmove⟩ := hF y hFin (I ∪ N₀)
  obtain ⟨B3, hB3, h3⟩ := hT S y (g' • y) hLow (hLowMv g')
  obtain ⟨P, hPW, hPB⟩ : ∃ P ∈ S.W, P ∉ B1 ∪ B3 := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ B1 ∪ B3 from fun P hP => hno P hP)
    have hc2 := Finset.card_union_le B1 B3
    have hc : (S.W.card : ℝ) ≤ B1.card + B3.card := by exact_mod_cast hc1.trans hc2
    have h0 : (0 : ℝ) ≤ B3.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at hPB
  obtain ⟨Γ, E, w, hEN, hInd, hfix, hdist⟩ := hN P hPW hPB.1
  obtain ⟨-, -, h3d, -⟩ := h3 P hPW hPB.2
  rw [hmv P g'] at h3d
  have hXg := hX E I ((I ∪ N₀) \ I) K' g hd1 hd2 (dep_mono hEN hsub1) hEx hInd
  have hInd' : Indep (variableMap₂ g' E) E := JetTheory.indep_of_disjoint (hmove E hEN) hEN hNN'.symm
  have heq := hD E w g g' hfix hXg.1 hInd'
  have hlip : dist (A.reduceFiltration P y) (A.reduceFiltration P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.lipschitz_reduceFil P).dist_le_mul y (g • y)
  rw [hmv P g] at hlip
  have a1 := dist_triangle4 w (A.reduceFiltration P y) (g • A.reduceFiltration P y) (g • w)
  have a2 := dist_triangle4 (A.reduceFiltration P y) w (g' • w) (g' • A.reduceFiltration P y)
  have b1 := _root_.dist_smul g (A.reduceFiltration P y) w
  have b2 := _root_.dist_smul g' w (A.reduceFiltration P y)
  have b3 := dist_comm w (A.reduceFiltration P y)
  have hd' : Real.sqrt 2 * nrm y.ctr ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * nrm y.ctr := mul_nonneg (Real.sqrt_nonneg _) (HCone.nrm_nonneg _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hfar, mul_pow, hs]
  have hchain : Real.sqrt 2 * nrm y.ctr - (4 * e + S.tr) ≤ dist y (g • y) := by linarith
  have hnorm : nrm (y ⊞₂ g • y).ctr ≤ Real.sqrt 2 * nrm y.ctr + (4 * e + S.tr) :=
    norm_step (HCone.nrm_nonneg _) (HCone.nrm_nonneg _) (by linarith) dist_nonneg (norm_centre_box_smul_sq g y) hchain
  obtain ⟨B2, hB2, h2⟩ := hT S y (g • y) hLow (hLowMv g)
  refine ⟨g, hOff, hnorm, ?_⟩
  unfold Sym Lev.Most
  refine ⟨B1 ∪ B2, ?_, fun Q hQ hQB => ?_⟩
  · have hc := Finset.card_union_le B1 B2
    have hc' : ((B1 ∪ B2).card : ℝ) ≤ B1.card + B2.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQB
    obtain ⟨Γ, E, w, hEN, hInd, hfix, hdist⟩ := hN Q hQ hQB.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQB.2
    rw [hmv Q g] at h2b
    have hXg := hX E I ((I ∪ N₀) \ I) K' g hd1 hd2 (dep_mono hEN hsub1) hEx hInd
    refine ⟨Γ × Γ, JetTheory.pair (variableMap₂ g E) E, w ⊞₂ g • w, hXg.2, fun h hh => ?_, ?_⟩
    · have hA : variableMap₂ h (variableMap₂ g E) = variableMap₂ g E := congrArg (fun F : NameSampleSpace → Γ × Γ => fun ω => (F ω).1) hh
      have hB : variableMap₂ h E = E := congrArg (fun F : NameSampleSpace → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hgw : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show variableMap₂ g⁻¹ (variableMap₂ h (variableMap₂ g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := LeveledPartitionPartyModel.mv_box (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hgw]
    · have hbox := HCone.dist_box (A.reduceFiltration Q y) (g • A.reduceFiltration Q y) w (g • w)
      have b1 := _root_.dist_smul g (A.reduceFiltration Q y) w
      have tri := dist_triangle (A.reduceFiltration Q (y ⊞₂ g • y)) (A.reduceFiltration Q y ⊞₂ g • A.reduceFiltration Q y) (w ⊞₂ g • w)
      linarith

theorem symDouble_of : SymDouble_of := fun _ _ hR hX hD hF => symDouble hR hX hD hF

end AbcNumberFields.E.Spread.SymmetryLemma.Double
