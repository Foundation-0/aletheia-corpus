/- Reading edition
Relates dimension of irreducible closed sets to coordinate rank, and combines independence
counts with orbit stabilizer arguments to bound sizes of injective families of group
elements.
-/

import P.PureShimura.A.AutomorphicFormClosedSetsAndOrbits

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.AutomorphicTower
open MvPolynomial hiding funext
open Siegel2.F ZeroEstimates2 AuxiliaryBounds
open HodgeDecomposition (sub2 indep_of_no_homogeneous_relation ev indep_card_le_of_dependent)

variable {G A ι : Type} [Group G] [MulAction G A] [Fintype ι] {T : AuxiliaryBounds G A} {z : A → ι → ℂ} {a b N r k w n e c : ℕ} {g : G}
  {W W' B Y : Set A}
theorem homogDense_of_scaled_cover {τ : Type} {s s' : A → τ → ℂ} (h : IsHomogeneouslyDense W s) (l : ∀ y ∈ W, ∃ y' ∈ W', ∃ c : ℂ, s y = c • s' y') : IsHomogeneouslyDense W' s' :=
  fun j P p q => h j P p fun y m => by
    obtain ⟨y', m', c, e⟩ := l y m
    rw [e]; exact (OrbitClosuresAndStabilizers.degree_scaleCols_le p c _).trans (mul_eq_zero_of_right _ (q y' m'))
def HasRankCoordinates (z : A → ι → ℂ) (W : Set A) (n : ℕ) : Prop := ∃ I : Fin n → ι, IsHomogeneouslyDense W fun y => z y ∘ I
theorem HasRankCoordinates.mono (h : HasRankCoordinates z W n) (l : W ⊆ W') : HasRankCoordinates z W' n := h.imp fun _ p => homogDense_of_scaled_cover p fun y m => ⟨y, l m, 1, (one_smul _ _).symm⟩
theorem smul_mem_orbit_of_translate (l : g ∈ T.normFiltration r) (e : a + 2 * r ≤ b) (h : ∀ x ∈ B, g • x ∈ hbMem (T.Γ a) Y) : ∀ x ∈ hbMem (T.Γ b) B, g • x ∈ hbMem (T.Γ a) Y := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  simpa [mul_smul] using smul_mem_orbit (T.conjMem2 r a b e g l γ p) (h x m)
theorem exists_stabilizer_subgroup (s : T.approxClosure a W) (l : B ⊆ W) (rowSchedule : ∀ α : G, (∀ x ∈ B, α • x ∈ W) → α ∈ T.normFiltration r) : ∃ H : Subgroup G,
    (∀ α : G, (∀ x ∈ B, α • x ∈ hbMem (T.Γ (a + 2 * r)) B) → α ∈ H) ∧ ∀ h ∈ H, ∀ x ∈ B, h • x ∈ W := by
  have c1 : ∀ h ∈ Submonoid.closure {α : G | ∀ x ∈ B, α • x ∈ hbMem (T.Γ (a + 2 * r)) B}, ∀ α : G, (∀ x ∈ B, α • x ∈ W) →
      ∀ x ∈ B, (α * h) • x ∈ W := fun h m => by
    induction m using Submonoid.closure_induction with
    | mem h m => exact fun α p x q => mul_smul α h x ▸ gammaOrbit_subset_of_closed s (smul_mem_orbit_of_translate (rowSchedule α p) le_rfl (fun x q => subset_gammaOrbit2 (p x q)) _ (m x q))
    | one => simp only [mul_one]; exact fun _ p => p
    | mul u v _ _ p q => exact fun α t => mul_assoc α u v ▸ q _ (p α t)
  have c2 := fun (h : G) m => one_mul h ▸ c1 h m 1 fun x q => (one_smul G x).symm ▸ l q
  refine ⟨⟨Submonoid.closure _, fun {δ} m => ?_⟩, fun α p => Submonoid.subset_closure p, c2⟩
  obtain ⟨S, hS⟩ := T.fin r (a + 2 * r)
  choose t t1 t2 using fun n : ℕ => hS _ (rowSchedule _ (c2 _ (pow_mem m n)))
  obtain ⟨i, j, lt, q⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem t1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem (t2 i) (inv_mem (t2 (i + j + 1)))
  rw [show δ⁻¹ = δ ^ j * (δ ^ i * (t i)⁻¹ * (δ ^ (i + j + 1) * (t (i + j + 1))⁻¹)⁻¹) by rw [← q]; group]
  exact mul_mem (pow_mem m j) (Submonoid.subset_closure fun x p => ⟨_, this, x, p, rfl⟩)
theorem exists_dimension_transfer {H : Subgroup G} (w0 : 0 < w) (hALeB2 : a ≤ b) (bN : b ≤ N) (s : T.IsIrreducibleClosed N B) (l : T.Γ b ≤ H)
    (h : ∀ δ ∈ T.Γ a, (∀ x ∈ B, δ • x ∈ hbMem (T.Γ b) B) → δ ∈ H) : ∃ C, ∀ K m, DimensionAtMost (T.F a (K + w * C)) B m →
      DimensionAtMost (T.F b K) (hbMem (T.Γ a ⊓ H) B) ((T.Γ b).relIndex (T.Γ a ⊓ H) * m) := by
  classical
  obtain ⟨σ, r1, r2, hTrace8⟩ := exists_coset_representatives2 (T.relIndex_ne_zero3 (T.gammaMemZero a) b)
  have hNotMem := (closed_gammaOrbit_and_translate bN s.1).1
  obtain ⟨y, hYMem18, y2⟩ := Set.not_subset.1 fun u => by
    obtain ⟨_, ⟨p, rfl⟩, v⟩ := (T.modular_uniform_below_budget (Set.finite_range fun p : {q // σ q ∈ H} × {q // σ q ∉ H} =>
      {x | ((σ p.2)⁻¹ * σ p.1) • x ∈ hbMem (T.Γ b) B}) (by
        rintro _ ⟨p, rfl⟩; exact approxClosure_preimage (T.gammaMemZero a _ (mul_mem (inv_mem (r1 _)) (r1 _))) bN hNotMem)).2 B s u
    exact p.2.2 (by simpa using mul_mem p.1.2 (inv_mem (h _ (mul_mem (inv_mem (r1 _)) (r1 _)) v)))
  obtain ⟨C, χ, x⟩ := exists_separating_functions (T.modular_uniform_below_budget (Set.finite_range fun q : {q // σ q ∉ H} => {x | (σ q)⁻¹ • x ∈ hbMem (T.Γ b) B}) (by
      rintro _ ⟨p, rfl⟩; exact approxClosure_preimage (T.gammaMemZero a _ (inv_mem (r1 _))) le_rfl hNotMem)).1 (fun q : {q // σ q ∈ H} => σ q • y)
    (fun q => ⟨T.mem _ _ (closed_subset_ambient2 s.1 hYMem18), by rintro ⟨_, ⟨p, rfl⟩, u⟩; exact y2 ⟨_, ⟨(q, p), rfl⟩, by simpa [mul_smul] using u⟩⟩)
    (eq_of_coset_reps_smul (β := 1) (by simpa using fun q _ => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z)
      (fun q q' u => Subtype.ext (hTrace8 _ _ u)) (closed_subset_ambient2 s.1 hYMem18)) w w0
  refine ⟨C, fun K m u => le_of_le2 (m := Fintype.card {q // σ q ∈ H} * m) (fun f hf => ?_) (Nat.mul_le_mul_right _ (card_le_relIndex_of_injective
    (T.relIndex_ne_zero3 (H := T.Γ a ⊓ H) (fun g p => T.gammaMemZero a g p.1) b) (fun q : {q // σ q ∈ H} => σ q) (fun q => ⟨r1 _, q.2⟩) fun q q' u => Subtype.ext (hTrace8 _ _ u))) subset_rfl⟩
  obtain ⟨c, c0, v⟩ := OrbitClosuresAndStabilizers.exists_common_relation_of_card_gt u _ (fun i t => trace r1 r2 hTrace8 ((T.hFinMod b).inducedMap.mul _ _ _ (hf t) _ (x i).1)) (by simp)
  have hAtZero3 := trivial_of_quartic_vanish (T.hFinMod b).inducedMap hf c
  have := eq_zero_of_triangular (T.hFinMod N).inducedMap (subvariety_integral_zero_set (T.hFinMod N) s) (fun i j : {q // σ q ∈ H} => translate_mem (T.gammaMemZero a _ (r1 j)) bN (x i).1)
    (fun j => translate_mem (T.gammaMemZero a _ (r1 j)) bN hAtZero3) hYMem18 (fun i j => (translate_eq_zero_iff (closed_subset_ambient2 s.1 hYMem18)).trans ((x i).2.2 j)) fun y m i => by
      rw [← v i y m]
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype fun q => σ q ∈ H, Finset.sum_eq_zero (s := (Finset.univ : Finset {q // σ q ∉ H}))
        fun q _ => by simp [certificateBoxes, (x i).2.1 (σ q • y) ⟨_, ⟨q, rfl⟩, subset_gammaOrbit2 (by simpa using m)⟩], add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [certificateBoxes, Pi.mul_apply, pow_add, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨c, c0, ?_⟩
  rintro _ ⟨g, p, y, m, rfl⟩
  obtain ⟨q, t⟩ := r2 g p.1
  simpa [mul_smul] using (hAtZero3.2 _ t _ (T.mem (σ q) y (closed_subset_ambient2 s.1 m))).trans (mul_eq_zero_of_right _
    ((translate_eq_zero_iff (closed_subset_ambient2 s.1 m)).1 (this ⟨q, by simpa using H.mul_mem (inv_mem (l t)) p.2⟩ y m)))

structure hApprox14 (T : AuxiliaryBounds G A) (z : A → ι → ℂ) (w : ℕ) : Prop where
  w0 : 0 < w
  coordForm : ∀ i, (z · i) ∈ T.F 0 w
  ne : ∀ y ∈ T.Ω, ∃ i, z y i ≠ 0
  int : ∀ a k, ∀ f ∈ T.F a (w * k), IsHomogeneouslyIntegral2 T.Ω k f z
  exists_indep_subcoords_of_integral : IndependenceTransferProperty
  k1_2 : AdjointPairs
  k2 : OperatorAnticommutators
variable (Z : hApprox14 T z w)
include Z
theorem le_dim_iff_rank (s : T.IsIrreducibleClosed a W) : n ≤ T.complexDimension2 a W ↔ HasRankCoordinates z W (n + 1) := by
  have M := T.hFinMod a
  refine (le_dim_iff_exists_indep Z.k1_2 Z.k2 T.tensor2 M.hFinMod.1 s n).trans ⟨fun ⟨I, p⟩ => Z.exists_indep_subcoords_of_integral _ _ _ _ _ _ _ _ _ M.inducedMap (subvariety_integral_zero_set M s) M.hFinMod.2.1 Z.w0 (fun _ => M.hFinMod.2.2 _)
    (fun i => mem_forms_of_le a.zero_le (Z.coordForm i)) p fun f q => (Z.int _ _ f q).imp fun P u => ⟨u.1, u.2.1, fun y m => u.2.2 y (closed_subset_ambient2 s.1 m)⟩,
    fun ⟨I, p⟩ => Z.exists_indep_subcoords_of_integral _ _ _ _ _ _ _ _ _ M.inducedMap (subvariety_integral_zero_set M s) Z.w0 M.hFinMod.2.1 (fun _ => mem_forms_of_le a.zero_le (Z.coordForm _)) M.hFinMod.2.2 p fun f q => ?_⟩
  obtain ⟨P, u, v⟩ := M.full _ f q
  refine ⟨_, Polynomial.monic_X_sub_C P, fun m => ?_, fun y m => by simp [v y (closed_subset_ambient2 s.1 m)]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  · simpa using u.neg
  · simpa using isHomogeneous_one _ _
  · simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _
theorem rank_of_gammaOrbit (l : B ⊆ T.Ω) (h : HasRankCoordinates z (hbMem (T.Γ a) B) n) : HasRankCoordinates z B n := h.imp fun I p => homogDense_of_scaled_cover p (by
  rintro _ ⟨γ, q, x, m, rfl⟩
  exact ⟨x, m, _, funext fun i => (Z.coordForm _).2 γ (T.anti a.zero_le q) x (l m)⟩)
theorem rank_translate (s : T.IsIrreducibleClosed N B) (l : g ∈ T.normFiltration r) (e : 2 * r ≤ N) (h : HasRankCoordinates z B n) : HasRankCoordinates (fun y i => T.certificateBoxes g w (z · i) y) B n := by
  obtain ⟨I, p⟩ := h
  refine Z.exists_indep_subcoords_of_integral _ _ _ _ _ _ _ _ _ (T.hFinMod N).inducedMap (subvariety_integral_zero_set (T.hFinMod N) s) Z.w0 Z.w0 (fun _ => mem_forms_of_le N.zero_le (Z.coordForm _))
    (fun i => translate_mem l (by omega) (Z.coordForm i)) p fun f q => (Z.int _ _ _ (translate_mem (T.inv _ _ l) le_rfl q)).imp fun P u =>
      ⟨u.1, u.2.1, fun y m => ?_⟩
  have o := closed_subset_ambient2 s.1 m
  have hNeZero45 := pow_ne_zero w (T.spliceComm g g y o).1
  have hJOne : T.J 1 y = 1 := by simpa [(T.spliceComm 1 1 y o).1] using (T.spliceComm 1 1 y o).2
  have v := u.2.2 _ (T.mem g y o)
  rw [translate_smul2 o, inv_mul_cancel, pow_mul, show z (g • y) = T.J g y ^ w • fun i => T.certificateBoxes g w (z · i) y from
    funext fun i => (mul_div_cancel₀ _ hNeZero45).symm, show T.certificateBoxes 1 (w * w) f y = f y by simp [certificateBoxes, hJOne]] at v
  exact (mul_eq_zero.1 ((OrbitClosuresAndStabilizers.sc₂ u.2.1 _ _ _).symm.trans v)).resolve_left (pow_ne_zero _ hNeZero45)
theorem exists_controlled_dimension {H : Subgroup G} {β : G} {r' : ℕ} (s : T.IsIrreducibleClosed N B) (l : ∀ h ∈ H, h ∈ T.normFiltration r ∧ β * h * β⁻¹ ∈ T.Γ 0 ∧ ∀ x ∈ B, h • x ∈ Y)
    (l' : β ∈ T.normFiltration r') (e1 : 2 * r' ≤ b) (e2 : b + 2 * r ≤ N) (rk : HasRankCoordinates z B (e + 1)) :
    ∃ C, ∀ k, hControl4 (T.F b (w * k + w * C)) Y ((T.Γ b).relIndex H * (k + e).choose e) := by
  obtain ⟨ρ, r1, r2, hTrace8⟩ := exists_coset_representatives2 (T.relIndex_ne_zero3 (fun h m => (l h m).1) b)
  obtain ⟨I, p⟩ := rank_translate Z s l' (by omega) rk
  obtain ⟨y, hYMem18⟩ := s.2.1
  obtain ⟨C, χ, x⟩ := exists_separating_functions (T.tensor2 _ _ _ _ _ (T.hFinMod b).hFinMod.1).1.empty (fun q => ρ q • y) (fun q => ⟨T.mem _ _ (closed_subset_ambient2 s.1 hYMem18), id⟩)
    (eq_of_coset_reps_smul (fun q => (l _ (r1 q)).2.1) (T.conjMem2 r' 0 b (by omega) β l') hTrace8 (closed_subset_ambient2 s.1 hYMem18)) w Z.w0
  have hZBound := fun i => translate_mem (b := b) l' (by omega) (Z.coordForm (I i))
  refine ⟨C, fun k => indep_of_no_homogeneous_relation (T.hFinMod b).inducedMap hZBound (fun i => (x i).1) fun P h v => funext fun q => p k _ (h q) fun y m => (ev _ _ y).symm.trans
    (eq_zero_of_triangular (T.hFinMod N).inducedMap (subvariety_integral_zero_set (T.hFinMod N) s) (fun j i => translate_mem (l _ (r1 j)).1 e2 (x i).1) (fun i => mem_forms_of_le (by omega) (HodgeDecomposition.mem_hom_iff_intertwines (T.hFinMod b).inducedMap hZBound (h i)))
      hYMem18 (fun j i => ((translate_eq_zero_iff (closed_subset_ambient2 s.1 hYMem18)).trans ((x i).2.2 j)).trans ne_comm) (fun y m j => ?_) q y m)⟩
  have o := closed_subset_ambient2 s.1 m
  have hNeZero45 := (T.spliceComm β (ρ j) y o).1
  have u := v _ ((l _ (r1 j)).2.2 y m)
  rw [Finset.sum_apply] at u
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ (T.J (ρ j) y ^ (w * C) * (T.J (ρ j) y ^ w) ^ k)).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u))).resolve_left (by simp [hNeZero45])
  rw [Pi.mul_apply, ev, ev, show (fun i => T.certificateBoxes β w (z · (I i)) (ρ j • y)) = T.J (ρ j) y ^ w • fun i => T.certificateBoxes β w (z · (I i)) y from
    funext fun i => translate_equivariant (Z.coordForm _) (l _ (r1 j)).2.1 o]
  refine Eq.trans ?_ (congrArg (· * _) (OrbitClosuresAndStabilizers.degree_scaleCols_le (h i) _ _)).symm
  rw [certificateBoxes, mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hNeZero45), mul_comm]; rfl
def IsStabilizerBounded (T : AuxiliaryBounds G A) (a : ℕ) (W : Set A) : Prop := ∃ r, ∀ (α : G) N B, a ≤ N → T.IsIrreducibleClosed N B → B ⊆ W → W ⊆ hbMem (T.Γ a) B →
  (∀ x ∈ B, α • x ∈ W) → α ∈ T.normFiltration r
variable (fx : ∀ H : Subgroup G, (∃ r, ∀ h ∈ H, h ∈ T.normFiltration r) → ∃ β, ∀ h ∈ H, β * h * β⁻¹ ∈ T.normFiltration c) {S : Finset G}
  (hS : ∀ g ∈ T.normFiltration c, ∃ t ∈ S, g * t⁻¹ ∈ T.Γ 0)
include fx hS
theorem stepIndex (s : T.IsIrreducibleClosed a W) (s0 : T.IsIrreducibleClosed N B) (hALeN : a ≤ N) (l : B ⊆ W) (l' : W ⊆ hbMem (T.Γ a) B) (rowSchedule : IsStabilizerBounded T a W) {τ : Type} [Fintype τ]
    (α : τ → G) (hα : ∀ i, ∀ x ∈ B, α i • x ∈ W) (inj : ∀ i j, α i * (α j)⁻¹ ∈ T.Γ a → i = j) (rk : HasRankCoordinates z W (e + 1)) :
    ∃ d C, Fintype.card τ ≤ 2 * S.card * d ∧ ∀ k, hControl4 (T.F a (w * (k + C))) W (d * (k + e).choose e) := by
  classical
  have S0 : 0 < S.card := let ⟨β, h⟩ := fx ⊥ ⟨0, fun h m => T.gammaMemZero 0 h (bot_le (a := T.Γ 0) m)⟩
    let ⟨t, m, _⟩ := hS _ (h 1 (one_mem _)); Finset.card_pos.2 ⟨t, m⟩
  rcases lt_or_ge (Fintype.card τ) S.card with lt | ge
  · obtain ⟨I, p⟩ := rk
    exact ⟨1, 0, by omega, fun k => indep_of_no_homogeneous_relation (T.hFinMod a).inducedMap (fun i => mem_forms_of_le a.zero_le (Z.coordForm (I i))) (g := fun _ _ => 1) (fun _ => (T.hFinMod a).inducedMap.constantLift 1)
      fun P h v => funext fun q => p k _ (h q) fun y m => by simpa [ev, Subsingleton.elim q 0, Function.comp_def] using v y m⟩
  obtain ⟨r, rowSchedule⟩ := rowSchedule
  obtain ⟨B₁, s1, p1, hTowerSpec2⟩ := tow (b := N + 4 * r) s0 (by omega) (approxClosure_mono (by omega) s0.1) subset_gammaOrbit2
  have hWSubset : W ⊆ hbMem (T.Γ a) B₁ := l'.trans (orbit_subset_orbit le_rfl (hTowerSpec2.trans (orbit_subset_orbit (T.anti hALeN) subset_gammaOrbit2)))
  have hRowSchedule := fun α => rowSchedule α _ _ (by omega) s1 (p1.trans l) hWSubset
  obtain ⟨H, h1, h2⟩ := exists_stabilizer_subgroup s.1 (p1.trans l) hRowSchedule
  obtain ⟨β, hβ⟩ := fx H ⟨r, fun h m => hRowSchedule h (h2 h m)⟩
  obtain ⟨r', l'⟩ := T.all β
  obtain ⟨J, hJEq⟩ : ∃ J, J = N + 4 * r + 2 * r' := ⟨_, rfl⟩
  obtain ⟨B₂, s2, p2, hTowerNext⟩ := tow (b := J + 2 * r) s1 (by omega) (approxClosure_mono (by omega) s1.1) subset_gammaOrbit2
  have hWSubsetNext : W ⊆ hbMem (T.Γ a) B₂ := hWSubset.trans (orbit_subset_orbit le_rfl (hTowerNext.trans (orbit_subset_orbit (T.anti (by omega)) subset_gammaOrbit2)))
  have toH : ∀ r₀ ≤ r, ∀ δ ∈ T.normFiltration r₀, (∀ x ∈ B₂, δ • x ∈ hbMem (T.Γ J) B₂) → δ ∈ H := fun r₀ e δ p q => h1 δ fun x m =>
    smul_mem_orbit_of_translate p (by omega) (fun x m => orbit_subset_orbit (T.anti (by omega)) (p2.trans subset_gammaOrbit2) (q x m)) x (hTowerNext m)
  have hGammaLe8 : T.Γ J ≤ H := fun γ p => toH 0 r.zero_le γ (T.gammaMemZero _ _ p) fun x m => ⟨γ, p, x, m, rfl⟩
  have hGammaLe : T.Γ J ≤ T.Γ a ⊓ H := le_inf (T.anti (by omega)) hGammaLe8
  have ref : ∀ α : G, (∀ x ∈ B₁, α • x ∈ W) → ∃ γ ∈ T.Γ a, γ * α ∈ H ∧ ∀ x ∈ B₂, (γ * α) • x ∈ hbMem (T.Γ J) B₂ := fun α p =>
    let ⟨γ, u, v⟩ := (closed_gammaOrbit_and_translate (a := a) (by omega) (closed_gammaOrbit_and_translate (by omega) s2.1).1).2 _ r α _ s2 (hRowSchedule α p) le_rfl fun x m =>
      orbit_subset_orbit le_rfl (subset_gammaOrbit2.trans subset_gammaOrbit2) (hWSubsetNext (p x (p2 m)))
    ⟨γ, u, toH _ (zero_add r).le _ (T.mul _ _ _ (T.gammaMemZero _ _ u) _ (hRowSchedule α p)) v, v⟩
  obtain ⟨C₁, lo⟩ := exists_controlled_dimension Z (H := (T.Γ 0).comap (MulAut.conj β).toMonoidHom ⊓ H) (Y := hbMem (T.Γ a ⊓ H) B₂) s2 (fun h m =>
    ⟨hRowSchedule h (h2 h m.2), m.1, fun x q => by
      obtain ⟨γ, u, v, t⟩ := ref h (h2 h m.2)
      simpa [mul_smul] using smul_mem_orbit (H := T.Γ a ⊓ H) (inv_mem ⟨u, (H.mul_mem_cancel_right m.2).1 v⟩) (orbit_subset_orbit hGammaLe subset_gammaOrbit2 (t x q))⟩)
    l' (by omega) le_rfl (rank_of_gammaOrbit Z (closed_subset_ambient2 s2.1) (rk.mono hWSubsetNext))
  obtain ⟨C₂, up⟩ := exists_dimension_transfer (a := a) Z.w0 (by omega) (by omega) s2 hGammaLe8 fun δ p => toH 0 r.zero_le δ (T.gammaMemZero _ _ p)
  have i0 := T.relIndex_ne_zero3 (fun h m => hRowSchedule h (h2 h m)) J
  have hRelIndexMul := Subgroup.relIndex_mul_relIndex _ _ H hGammaLe inf_le_right
  have hRelIndexConj := Subgroup.relIndex_mul_relIndex _ _ H (le_inf (show _ ≤ (T.Γ 0).comap (MulAut.conj β).toMonoidHom from
    T.conjMem2 r' 0 J (by omega) β l') hGammaLe8) inf_le_right
  choose γ g1 g2 _ using fun i => ref (α i) fun x m => hα i x (p1 m)
  have hInjBound := card_le_relIndex_of_injective (right_ne_zero_of_mul (hRelIndexMul ▸ i0)) _ g2 fun i j u => inj i j (by
    simpa [mul_assoc] using (T.Γ a).mul_mem ((T.Γ a).mul_mem (inv_mem (g1 i)) u.1) (g1 j))
  have hCardBound := (relIndex_le_card (K := (T.Γ 0).comap (MulAut.conj β).toMonoidHom) (S.image fun t => β⁻¹ * t * β) fun h m =>
    let ⟨t, u, v⟩ := hS _ (hβ h m); ⟨_, Finset.mem_image_of_mem _ u, by simpa [mul_assoc] using v⟩).2.trans Finset.card_image_le
  rw [Subgroup.inf_relIndex_right] at hRelIndexConj
  have d0 := Nat.div_pos ge S0
  have d1 := Nat.lt_mul_div_succ (Fintype.card τ) S0
  have d2 := Nat.mul_div_le (Fintype.card τ) S.card
  generalize Fintype.card τ / S.card = d at *
  refine ⟨d, C₁ + C₂, by nlinarith, fun k => by_contra fun n => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos d0 (Nat.choose_pos (Nat.le_add_left e k))).ne'
  rw [hm, ← dimensionAtMost_iff, ← add_assoc, mul_add, mul_add] at n
  have hUpperBound := indep_card_le_of_dependent (lo k) (up _ m (le_of_le2 n le_rfl (p2.trans (p1.trans l))))
  have hPos := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hRelIndexMul ▸ i0))
  generalize (k + e).choose e = ch at *
  refine lt_irrefl _ (calc
    _ < (T.Γ J).relIndex (T.Γ a ⊓ H) * (m + 1) * S.card := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left m.lt_succ_self hPos) S0
    _ = (T.Γ J).relIndex (T.Γ a ⊓ H) * (S.card * d) * ch := by rw [← hm]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (d2.trans hInjBound)).trans_eq (hRelIndexMul.trans hRelIndexConj.symm)).trans (Nat.mul_le_mul_left _ hCardBound))
    _ ≤ _ := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ hUpperBound)
theorem grading_rep {Y : Set A} {δ n : ℕ} {x : A} (c : T.approxClosure a Y) (s' : T.IsIrreducibleClosed N B) (m' : x ∈ B) (hALeN : a + 2 * r ≤ N) (rk : HasRankCoordinates z B (e + 1))
    (gp : ∀ (R : Finset (Set A)) (d C : Set A → ℕ), (∀ i ∈ R, (T.complexDimension2 a i = e ∧ Maximal (fun W => T.IsIrreducibleClosed a W ∧ W ⊆ Y) i) ∧
      ∀ k, hControl4 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ∑ i ∈ R, d i ≤ δ)
    (rowSchedule : ∀ (α : G) W, T.IsIrreducibleClosed a W → α • x ∈ W → W ⊆ Y → IsStabilizerBounded T a W ∧ ¬ HasRankCoordinates z W (e + 2)) (α : Fin n → G)
    (hα : ∀ j, α j ∈ T.normFiltration r ∧ ∀ x ∈ B, α j • x ∈ Y) (inj : ∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') : n ≤ 2 * S.card * δ := by
  classical
  choose C c1 c2 using fun j => comp c (hα j).1 hALeN s' (hα j).2
  have hRowSet := fun j => rowSchedule _ _ (c1 j).1.1 (c2 j _ m') (c1 j).1.2
  have hCSubset : ∀ j, C j ⊆ hbMem (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ∧ T.complexDimension2 a (C j) = e := fun j => by
    have o := irreducible_gammaOrbit_preimage s' (hα j).1 hALeN
    obtain ⟨I, p⟩ := rank_translate Z s' (hα j).1 (by omega) rk
    have u := (le_dim_iff_rank Z o).2 ⟨I, homogDense_of_scaled_cover p fun x q => ⟨α j • x, subset_gammaOrbit2 (by simpa using q), (T.J (α j) x ^ w)⁻¹,
      funext fun _ => div_eq_inv_mul _ _⟩⟩
    have t : T.complexDimension2 a (C j) ≤ e := not_lt.1 fun q => (hRowSet j).2 ((le_dim_iff_rank Z (c1 j).1.1).1 q)
    have l : hbMem (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ⊆ C j :=
      Set.Subset.trans (orbit_subset_orbit le_rfl fun x q => subset_gammaOrbit2 (by simpa using c2 j _ q)) (gammaOrbit_subset_of_closed (c1 j).1.1.1)
    have : hbMem (T.Γ a) {x | (α j)⁻¹ • x ∈ B} = C j := by_contra fun q =>
      (((T.n1 _ _ _ (T.tensor2 _ _ _ _ _ (T.hFinMod _).hFinMod.1).1).2.2.2.2 _ o).2 _ (c1 j).1.1 (l.ssubset_of_ne q)).not_ge (t.trans u)
    exact ⟨this.ge, t.antisymm (this ▸ u)⟩
  choose! D K k1_2 k2 using fun R (q : R ∈ Finset.univ.image C) => show ∃ D K, Fintype.card {j // C j = R} ≤ 2 * S.card * D ∧
      ∀ k, hControl4 (T.F a (w * (k + K))) R (D * (k + e).choose e) by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
    obtain ⟨B₀, t1, t2, hEstimate13⟩ := tow (c1 j).1.1 (by omega) (approxClosure_preimage (T.inv _ _ (hα j).1) le_rfl s'.1) (hCSubset j).1
    exact stepIndex Z fx hS (c1 j).1.1 t1 (by omega) (fun x u => by simpa using c2 j _ (t2 u)) hEstimate13 (hRowSet j).1
      (fun j' : {j' // C j' = C j} => α j' * (α j)⁻¹) (fun j' x u => j'.2.subset (mul_smul (α j') _ x ▸ c2 j' _ (t2 u)))
      (fun _ _ u => Subtype.ext (inj _ _ (T.anti (Nat.zero_le _) (by simpa [mul_assoc] using u)))) ((le_dim_iff_rank Z (c1 j).1.1).1 (hCSubset j).2.ge)
  calc n = _ := (Finset.card_fin n).symm.trans (Finset.card_eq_sum_card_image C _)
    _ ≤ ∑ R ∈ Finset.univ.image C, 2 * S.card * D R := Finset.sum_le_sum fun R q => (Fintype.card_subtype _).ge.trans (k1_2 R q)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ (gp _ D K fun R q => ⟨?_, k2 _ q⟩)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
      exact ⟨(hCSubset j).2, c1 j⟩
theorem exists_level_card_bound (hOrbit6 : FiniteDegreeClosureCardBound) {d v : ℕ} {Δ ℓ : ℕ → ℕ} {U : ℕ → Subgroup G} {f : A → ℂ} {y : A}
    (gp : ∀ a (R : Finset (Set A)) (d C : Set A → ℕ) Y e δ, (∀ i ∈ R, T.IsIrreducibleClosed a i ∧ i ⊆ Y ∧ (∀ j ∈ R, i ⊆ j → i = j) ∧
      ∀ k, hControl4 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → extendedDegree (T.F a) Y e δ → ∑ i ∈ R, d i ≤ e.factorial * (2 * w + 1) ^ e * δ)
    (top : ∀ a, T.IsIrreducibleClosed a T.Ω ∧ T.complexDimension2 a T.Ω = d ∧ extendedDegree (T.F a) T.Ω d (Δ a)) (hMono23 : Monotone U) (ln : ∀ i, ∀ α ∈ U i, α ∈ T.normFiltration (ℓ i))
    (hf : f ∈ T.F 0 v) (v0 : 0 < v) (hAtZero3 : ∃ x ∈ T.Ω, f x ≠ 0) (hy : y ∈ T.Ω) (hVanish34 : ∀ α ∈ U (d + 1), f (α • y) = 0)
    (rowSchedule : ∀ (α : G) a W, T.IsIrreducibleClosed a W → α • y ∈ W → W ≠ T.Ω → IsStabilizerBounded T a W) : ∃ i ≤ d, ∀ n (α : Fin n → G), (∀ j, α j ∈ U (i + 1)) →
      (∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') →
      n ≤ 2 * S.card * (d.factorial * (2 * w + 1) ^ d * (Δ (2 * ℓ i) * (v * w + 1) ^ d ^ 2)) := by
  obtain ⟨zeroSets, hZeroSetEq⟩ : ∃ zeroSets : ℕ → Set A, ∀ i, zeroSets i = {x ∈ T.Ω | ∀ g ∈ (T.certificateBoxes · v f) '' U i, g x = 0} := ⟨_, fun _ => rfl⟩
  have hMemZeroSet : ∀ i x, x ∈ zeroSets i ↔ x ∈ T.Ω ∧ ∀ α ∈ U i, f (α • x) = 0 := fun i x => by
    rw [hZeroSetEq]; exact and_congr_right fun m => Set.forall_mem_image.trans (forall₂_congr fun _ _ => translate_eq_zero_iff m)
  have tm : ∀ i, (T.certificateBoxes · v f) '' U i ⊆ T.F (2 * ℓ i) v := by rintro i _ ⟨α, p, rfl⟩; exact translate_mem (ln i α p) (by omega) hf
  have zc : ∀ i, T.approxClosure (2 * ℓ i) (zeroSets i) := fun i => approxClosure_iff.2 ⟨fun x m => ((hMemZeroSet i x).1 m).1, fun x m n => by_contra fun c =>
    n ((hZeroSetEq i).superset ⟨m, fun g p => by_contra fun q => c ⟨v, g, tm i p, fun x u => ((hZeroSetEq i).subset u).2 g p, q⟩⟩)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ i e, P i e ↔ ∃ (α : G) (N : ℕ) (W : Set A), T.IsIrreducibleClosed N W ∧ α • y ∈ W ∧ W ⊆ zeroSets i ∧ HasRankCoordinates z W (e + 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hDegLe : ∀ i e, P i e → e ≤ d := fun i e p => let ⟨_, _, _, s, _, _, rk⟩ := (hP _ _).1 p
    ((le_dim_iff_rank Z (top 0).1).2 (rk.mono (closed_subset_ambient2 s.1))).trans_eq (top 0).2.1
  obtain ⟨i, id, e, p1, p2⟩ : ∃ i ≤ d, ∃ e, P (i + 1) e ∧ ¬ P i (e + 1) := by_contra fun c => by
    push Not at c
    have : ∀ j i, i + j = d + 1 → P i j := fun j => by
      induction j with
      | zero =>
        rintro i (rfl : i = _)
        obtain ⟨C, u, t⟩ := ((T.n1 _ _ _ (T.tensor2 _ _ _ _ _ (T.hFinMod _).hFinMod.1).1).2.1 _ (zc _)).2.subset ((hMemZeroSet _ y).2 ⟨hy, hVanish34⟩)
        exact (hP _ _).2 ⟨1, _, C, u.1.1, by rwa [one_smul], u.1.2, (le_dim_iff_rank Z u.1.1).1 (Nat.zero_le _)⟩
      | succ j ih => exact fun i u => c i (by omega) j (ih _ (by omega))
    exact absurd (hDegLe _ _ (this _ 0 (zero_add _))) (by omega)
  obtain ⟨β, N, W, s, m, l, rk⟩ := (hP _ _).1 p1
  obtain ⟨B, s', m', l1, hTowerSpec⟩ := exists_irreducible_piece_through (b := N + 2 * ℓ i + 2 * ℓ (i + 1)) s (by omega) m
  obtain ⟨t1, t2, hEstimate13⟩ := top (2 * ℓ i)
  have hDegreeStep := hOrbit6 _ _ _ _ _ _ _ (T.hFinMod (2 * ℓ i)) _ _ v w (Δ (2 * ℓ i)) e t1 (by rwa [← t2] at hEstimate13) (tm i) v0 Z.w0
    fun x q => let ⟨j, u⟩ := Z.ne x q; ⟨_, mem_forms_of_le (Nat.zero_le _) (Z.coordForm j), u⟩
  rw [← hZeroSetEq, show dim _ _ T.Ω = d from t2] at hDegreeStep
  refine ⟨i, id, fun n α hα => grading_rep Z fx hS (zc i) s' m' (r := ℓ (i + 1)) (by omega) (rank_of_gammaOrbit Z (closed_subset_ambient2 s'.1) (rk.mono hTowerSpec))
    (fun R D K h => (gp _ R D K _ e _ (fun C q => ⟨(h C q).1.2.1.1, Set.subset_sUnion_of_mem (h C q).1, fun C' q' =>
      (h C q).1.2.eq_of_le (h C' q').1.2.1, (h C q).2⟩) hDegreeStep).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.factorial_le (hDegLe _ _ p1)) (Nat.pow_le_pow_right (by omega) (hDegLe _ _ p1))))) (fun γ C u q t => ?_) α fun j =>
    ⟨ln _ _ (hα j), fun x q => (hMemZeroSet i _).2 ⟨T.mem _ _ (closed_subset_ambient2 s'.1 q), fun γ u => ?_⟩⟩⟩
  · rw [← mul_smul] at q
    refine ⟨rowSchedule _ _ _ u q ?_, fun k => p2 ((hP _ _).2 ⟨_, _, C, u, q, t, k⟩)⟩
    rintro rfl
    obtain ⟨x, x1, hXSpec⟩ := hAtZero3
    exact hXSpec (by simpa using ((hMemZeroSet i x).1 (t x1)).2 1 (one_mem _))
  · rw [← mul_smul]; exact ((hMemZeroSet _ x).1 (l (l1 q))).2 _ (mul_mem (hMono23 i.le_succ u) (hα j))
end PureShimura2.GeometricPointStabilizers.AutomorphicTower
