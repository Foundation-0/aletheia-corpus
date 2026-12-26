/- Reading edition
Develops multiplicativity, ring-map compatibility and truncation of tower structures, a
filtration by perturbation weight, and truncated evaluations transferring perturbed Witt
polynomials with weight bounds.
-/

module
public import P.Vojta.M.ModelEliminationStatementChain
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.W.WittAdditionPullbackVariables
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
public import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate.PerturbedTowerFiltration
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement)
open ArithmeticCore.UniformSelection.SplitGadget (UniformCoordPolynomial)

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s)

theorem tower_mul {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.expTower 𝓜 (v * w) u = κ.expTower 𝓜 v u * κ.expTower 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameExponentData.expTower] <;> ring

theorem auxiliary_structure_mul {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.evalFrameMonomial 𝓜 l D (v * w) u = κ.evalFrameMonomial 𝓜 l D v u * κ.evalFrameMonomial 𝓜 l D w 1 := by
  simp [FrameExponentData.evalFrameMonomial]
  ring

theorem auxiliary_structure_of_components_add {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.evalFrameMonomial 𝓜 l (D + D') v u = κ.evalFrameMonomial 𝓜 l D v u * v κ.top ^ D' := by
  simp only [FrameExponentData.evalFrameMonomial, pow_add]
  ring

theorem tower_map_ringHom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R)
    (u : Bool → Rˣ) (i : TowerConstants2 Φ s) :
    κ.expTower 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.expTower 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameExponentData.expTower, ← map_zpow]

theorem auxiliary_structure_map_ringHom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R)
    (u : Bool → Rˣ) :
    κ.evalFrameMonomial 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.evalFrameMonomial 𝓜 l D v u) := by
  simp [FrameExponentData.evalFrameMonomial, ← map_inv, ← map_pow]

theorem tower_truncate_congr {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    {v v' : Φ → WittVector p R} (u : Bool → (WittVector p R)ˣ)
    (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g)) (i : TowerConstants2 Φ s) :
    WittVector.truncate n (κ.expTower 𝓜 v u i) = WittVector.truncate n (κ.expTower 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameExponentData.expTower, h]

theorem auxiliary_structure_coeff_zero {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ)
    (v : Φ → WittVector p R) (u : Bool → (WittVector p R)ˣ) :
    (κ.evalFrameMonomial 𝓜 l D v u).coeff 0 = (v (𝓜.twistedBlock κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [FrameExponentData.evalFrameMonomial, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ) [Fact p.Prime]

def intWeight {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) : ℤ :=
  Finsupp.weight (fun v : CoordIndex dep => (p : ℤ) ^ v.1.2) a

omit [Fact p.Prime] in
theorem int_weight_add {ι : Type} {dep : ι → ℕ} (a b : WittMultiIndex dep) :
    intWeight p (a + b) = intWeight p a + intWeight p b := map_add _ _ _

omit [Fact p.Prime] in
theorem int_weight_zero {ι : Type} {dep : ι → ℕ} : intWeight p (0 : WittMultiIndex dep) = 0 :=
  map_zero _

theorem index_weight_mul_pow_eq_mul_int_weight {ι : Type} (n : ℕ) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a * (p : ℝ) ^ n = p * (intWeight p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, intWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, coordWeight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem index_weight_le_iff_int_weight_le_mul_pow {ι : Type} {n : ℕ} (hn : 0 < n) (a : WittMultiIndex fun _ : ι => n) (k : ℝ) :
    indexWeight p 1 a ≤ k ↔ (intWeight p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := index_weight_mul_pow_eq_mul_int_weight p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (intWeight p a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le,
    fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem_weight_at_most_zero {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  classical
  rw [mem_weightAtMost_iff]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def filtrationPiece (x : ℤ) :
    AddSubgroup (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J) ∧
    (x < intWeight p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    have e : ((G + H).coeff J).coeff a = (G.coeff J).coeff a + (H.coeff J).coeff a := by simp
    refine ⟨?_, fun h => ?_⟩
    · rw [e]; exact add_mem (hG J a).1 (hH J a).1
    · rw [e, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

omit [Fact p.Prime] in
theorem mem_shifted_weight_subgroup_iff {x : ℤ} {G : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n} :
    G ∈ filtrationPiece (ι := ι) (κ := κ) p n N x ↔ ∀ J a,
      (G.coeff J).coeff a ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J) ∧
        (x < intWeight p a → (G.coeff J).coeff a = 0) := Iff.rfl

omit [Fact p.Prime] in
theorem c_c_mem_filtration_piece_of_nonneg {h : CoordPolynomial K fun _ : Φ => n} (hh : h ∈ weightAtMost p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      filtrationPiece p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · rw [coeff_C]
    split_ifs with ha
    · subst hIndexJ ha
      refine ⟨by simpa [indexWeight] using hh, fun h => ?_⟩
      rw [int_weight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

omit [Fact p.Prime] in
theorem map_c_mem_filtration_piece_zero {P : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) :
    (MvPolynomial.map C P : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      filtrationPiece p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [int_weight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem c_x_mem_filtration_piece (v : CoordIndex fun _ : ι => n) :
    (C (X v) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈
      filtrationPiece p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · subst hIndexJ
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [indexWeight] using C_mem_weight_at_most_zero p (1 : K),
        fun h => absurd h (by subst ha; simp [intWeight, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def perturbedFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := filtrationPiece p n N
  one := by simpa using c_c_mem_filtration_piece_of_nonneg (ι := ι) (κ := κ) (N := N) (C_mem_weight_at_most_zero p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hIndexJ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_weightAtMost (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← multiIndexWeight_add, hIndexJ] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, int_weight_add] at h
      rcases lt_or_ge x (intWeight p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem monotone_perturbed_filtration : Monotone (perturbedFiltration (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebra_map_mem_filtration_zero2 (c : K) :
    algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
      (perturbedFiltration p n N).F 0 := by
  have : algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact c_c_mem_filtration_piece_of_nonneg (C_mem_weight_at_most_zero p c) le_rfl

omit [Fact p.Prime] in
theorem pow_mem_filtration_zero4 {S : Type} [CommRing S] (Ψ : WittAuxiliary.Filtration2 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ}
  (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s) (n : ℕ)

def perturbedUnits (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n)) :
    CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def liftedTowerVars :
    CoordinateFamily p (TowerConstants2 Φ s) (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n) :=
  CoordinateFamily.map C (wittVariables p (fun _ : TowerConstants2 Φ s => n) (CoordPolynomial K fun _ : Φ => n))

def perturbedTransferPoly (l E : ℕ) (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n))
    (R : CoordPolynomial K fun _ : TowerConstants2 Φ s => n) :
    CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n :=
  (κ.evalFrameMonomial 𝓜 l E (perturbedUnits p n ρ) 1).coeff 0 ^ p ^ (n - 1) *
    ev K _ (liftedTowerVars p n * κ.expTower 𝓜 (perturbedUnits p n ρ) 1) R

variable {p} in
theorem tower_has_witt_degree_bound {S : Type} [CommRing S] {Ψ : WittAuxiliary.Filtration2 S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, WittAuxiliary.HasWittDegreeBound Ψ 0 m (w f)) (i : TowerConstants2 Φ s) : WittAuxiliary.HasWittDegreeBound Ψ 0 m (κ.expTower 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [FrameExponentData.expTower] using hw (𝓜.inv κ.top)
  · simpa [FrameExponentData.expTower] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [FrameExponentData.expTower] using (WittAuxiliary.HasWittDegreeBound.one2 : WittAuxiliary.HasWittDegreeBound Ψ 0 m (1 : WittVector p S))
  · simpa [FrameExponentData.expTower] using hw (𝓜.fr κ.frame i)
  · simpa [FrameExponentData.expTower] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem perturbed_transfer_mem_filtration (hn : 0 < n) (N : ℝ) (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) (l E k : ℕ)
    (R : CoordPolynomial K fun _ : TowerConstants2 Φ s => n) (hR : R ∈ weightAtMost p _ K 1 k) :
    perturbedTransferPoly p 𝓜 κ n l E ρ R ∈ (perturbedFiltration p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := perturbedFiltration (K := K) (Φ := Φ) (ι := TowerConstants2 Φ s) (κ := Fin s) p n N
  have hw : ∀ f, WittAuxiliary.HasWittDegreeBound Ψ 0 (n - 1) (perturbedUnits p n ρ f) := fun f =>
    WittAuxiliary.HasWittDegreeBound.one2.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact map_c_mem_filtration_piece_zero (hρ f j (by omega))
  have hGraded : ∀ i, WittAuxiliary.HasWittDegreeBound Ψ 1 (n - 1) (liftedTowerVars p n i) := fun i j hj => by
    rw [liftedTowerVars, CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.wittVariables_coeff (by omega : j < n),
      one_mul]
    exact c_x_mem_filtration_piece _
  have hg : WittAuxiliary.HasWittDegreeBound Ψ 0 (n - 1) (κ.evalFrameMonomial 𝓜 l E (perturbedUnits p n ρ) 1) := by
    simp only [FrameExponentData.evalFrameMonomial, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).of_eq2 (by ring)
  have hCoeffMem : (κ.evalFrameMonomial 𝓜 l E (perturbedUnits p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_filtration_zero4 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WittAuxiliary.HasWittDegreeBound Ψ 1 (n - 1) (liftedTowerVars p n i * κ.expTower 𝓜 (perturbedUnits p n ρ) 1 i) :=
    fun i => ((hGraded i).mul (tower_has_witt_degree_bound 𝓜 κ hw i)).of_eq2 (by ring)
  have hEvMem : ev K _ (liftedTowerVars p n * κ.expTower 𝓜 (perturbedUnits p n ρ) 1) R ∈
      Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le Ψ monotone_perturbed_filtration algebra_map_mem_filtration_zero2 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_) fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (index_weight_le_iff_int_weight_le_mul_pow p hn a k).1 (mem_weightAtMost_iff.1 hR a ha)
      change intWeight p a ≤ _
      exact_mod_cast this
  unfold perturbedTransferPoly
  simpa only [zero_add] using Ψ.mul hCoeffMem hEvMem
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} {s : ℕ}
  (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s)

def optionVarEmbedding (n : ℕ) : CoordPolynomial K (fun _ : Option Φ => n) →ₐ[K] CoordPolynomial K fun _ : TowerConstants2 Φ s => n :=
  ev K _ fun o => wittVariables p (fun _ : TowerConstants2 Φ s => n) K (Sum.inl o)

variable {p} in
omit [Fact p.Prime] [CharP K p] in
theorem ev_option_var_embedding {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p (TowerConstants2 Φ s) S)
    (X : CoordPolynomial K fun _ : Option Φ => n) :
    ev K _ z (optionVarEmbedding p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (optionVarEmbedding (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, optionVarEmbedding, ev_X]
    rw [AdditionPullback.wittVariables_coeff (dep := fun _ : TowerConstants2 Φ s => n) (l := Sum.inl v.1.1) v.2, ev_X]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
omit [CharP K p] in
theorem option_var_embedding_mem_weight {n : ℕ} (hn : 0 < n) {X : CoordPolynomial K fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ weightAtMost p _ K 1 c) : optionVarEmbedding (s := s) p n X ∈ weightAtMost p _ K 1 c := by
  have h : aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : TowerConstants2 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : TowerConstants2 Φ s => n) => (p : ℤ) ^ v.1.2).F
        ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ (WittAuxiliary.weightFiltration_monotone _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ a)
      (fun v : CoordIndex (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_)
      fun a ha => ?_
    · rw [AdditionPullback.wittVariables_coeff v.2]
      exact WittAuxiliary.X_mem_weightFiltration _ _
    · exact Int.le_floor.2 (by exact_mod_cast (index_weight_le_iff_int_weight_le_mul_pow p hn a c).1 (mem_weightAtMost_iff.1 hX a ha))
  have e : optionVarEmbedding (s := s) p n X = aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : TowerConstants2 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_weightAtMost_iff]
  intro b hb
  rw [index_weight_le_iff_int_weight_le_mul_pow p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem exists_cleared_tower_rep [Finite Φ] (clear : HomogeneousClearing) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n)
    (hH : ∀ a, H.coeff a ∈ weightAtMost p _ K 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < intWeight p a → H.coeff a = 0)) :
    ∃ R' : CoordPolynomial K (fun _ : TowerConstants2 Φ s => n), R' ∈ weightAtMost p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.expTower 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : CoordPolynomial K fun _ : Φ => n) (hh : h ∈ weightAtMost p _ K 1 c) => clear p K Φ n c h hn hh
  choose lift20 hLiftSpec23 hCF4 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * optionVarEmbedding p n (lift20 (H.coeff a) (hH a).1),
    sum_mem fun a ha => ?_, ?_⟩
  · have hk : indexWeight p 1 a ≤ k := by
      rw [index_weight_le_iff_int_weight_le_mul_pow p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : CoordPolynomial K fun _ : TowerConstants2 Φ s => n) ∈ weightAtMost p _ K 1 k := by
      rw [mem_weightAtMost_iff]
      intro b hb
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact hk
    have h2 := option_var_embedding_mem_weight (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (mem_weightAtMost_iff.2 fun b hb => le_of_eq (mem_exactWeight_iff.1 (hLiftSpec23 (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_weightAtMost h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : WittMultiIndex fun _ : TowerConstants2 Φ s => n) (r : CoordPolynomial K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.expTower 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : CoordIndex (fun _ : TowerConstants2 Φ s => n) =>
        (κ.expTower 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.expTower 𝓜 v u (Sum.inl o)) =
        fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, ev_option_var_embedding, e, hCF4 _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)

theorem is_point_map4 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPoint2 𝓜 c T Θ v) :
    IsPoint2 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, evaluationHom2 (fun g => f (c g)) (fun i => f (T i)) P = f (evaluationHom2 c T P) := fun P => by
    rw [evaluationHom2, evaluationHom2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalCoeffPoly (fun g => f (c g)) (fun i => f (T i)) (f Θ) a =
      f (evalCoeffPoly c T Θ a) := fun a => by
    rw [evalCoeffPoly, evalCoeffPoly, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
    fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem vanishes_on_ideal_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : VanishesOnIdeal I c) :
    VanishesOnIdeal I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Points

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem ev_witt_variables_eq_map2 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : CoordPolynomial K dep) : ev K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (wittVariables p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, AdditionPullback.witt_variable_coeff_of_lt (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_eq (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def highWeightIdeal2 : Ideal (CoordPolynomial S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ indexWeight p 1 J})

abbrev WeightTruncatedRing : Type := CoordPolynomial S (fun _ : Fin s => n) ⧸ highWeightIdeal2 p S s n t

def truncatedWittVariables2 : CoordinateFamily p (Fin s) (WeightTruncatedRing p S s n t) := CoordinateFamily.map (Ideal.Quotient.mk _) (wittVariables p _ S)

def wittVectorToTruncatedRing : WittVector p S →+* WittVector p (WeightTruncatedRing p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem ev_truncated_witt_variables {K : Type} [CommRing K] [Algebra K S] (Q : CoordPolynomial K fun _ : Fin s => n) :
    ev K _ (truncatedWittVariables2 p S s n t) Q =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← ev_witt_variables_eq_map2 p]
  exact (ev_map_eq (Ideal.Quotient.mkₐ K (highWeightIdeal2 p S s n t)) (wittVariables p _ S) Q).symm

omit [Fact p.Prime] in
theorem mk_C_eq_algebraMap2 (x : S) :
    Ideal.Quotient.mk (highWeightIdeal2 p S s n t) (C x) = algebraMap S (WeightTruncatedRing p S s n t) x := rfl

theorem coeff_eq_of_quotient_eq_of_weight_le {P P' : CoordPolynomial S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (highWeightIdeal2 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : WittMultiIndex fun _ : Fin s => n} (hIndexJ : indexWeight p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, highWeightIdeal2, mem_ideal_span_monomial_image] at h
  by_contra hNonzero
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNonzero)
  have : indexWeight p 1 J' ≤ indexWeight p 1 J := by
    rw [← add_tsub_cancel_of_le hle, multiIndexWeight_add]
    exact le_add_of_nonneg_right (indexWeight_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ indexWeight p 1 J' := hJ'
  linarith
end Trunc

section Evaluation
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
  [CommRing S] {n t : ℕ} {K : Type} [CommRing K] [Algebra K S] (κ : FrameExponentData Φ B s)

variable (n) in
def towerEvalHom (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ) :
    CoordPolynomial (CoordPolynomial K fun _ : Φ => n) (fun _ : TowerConstants2 Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def truncTowerEvalHom (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n) →ₐ[K]
      WeightTruncatedRing p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (towerEvalHom 𝓜 n κ v u))

theorem trunc_tower_eval_map_C (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ)
    (P : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n) :
    truncTowerEvalHom 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (WeightTruncatedRing p S s n t)) (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) => (truncatedWittVariables2 p S s n t x.1.1).coeff x.1.2) P := by
  have h : (truncTowerEvalHom (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (WeightTruncatedRing p S s n t)) (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) => (truncatedWittVariables2 p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [truncTowerEvalHom, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, towerEvalHom,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, mk_C_eq_algebraMap2]
      exact (ev_map_eq (IsScalarTower.toAlgHom K S (WeightTruncatedRing p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [truncTowerEvalHom, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        truncatedWittVariables2, CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.witt_variable_coeff_of_lt]
  exact DFunLike.congr_fun h P

def evalPerturbation {A : Type} [CommRing A] [Algebra K A]
    (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n)) (w : CoordinateFamily p Φ A)
    (ε : CoordinateFamily p (Fin s) A) : CoordinateFamily p Φ A := fun f =>
  1 + WittVector.map
    (eval₂Hom (ev K _ w).toRingHom fun x : CoordIndex (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem trunc_tower_eval_perturbed (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (truncTowerEvalHom (K := K) (n := n) 𝓜 t κ v u).toRingHom (perturbedUnits p n ρ f) =
      evalPerturbation ρ (fun g => wittVectorToTruncatedRing p S s n t (v g)) (truncatedWittVariables2 p S s n t) f := by
  rw [perturbedUnits, map_add, map_one, evalPerturbation]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact trunc_tower_eval_map_C 𝓜 κ v u _

theorem truncate_trunc_tower_eval (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ)
    (i : TowerConstants2 Φ s) :
    WittVector.truncate n (WittVector.map (truncTowerEvalHom (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (liftedTowerVars p n i)) = WittVector.truncate n (wittVectorToTruncatedRing p S s n t (κ.expTower 𝓜 v u i)) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittVectorToTruncatedRing, WittVector.map_coeff, liftedTowerVars, CoordinateFamily.map,
    WittVector.map_coeff, AdditionPullback.wittVariables_coeff (dep := fun _ : TowerConstants2 Φ s => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, truncTowerEvalHom, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, towerEvalHom, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, mk_C_eq_algebraMap2]
  rfl
end Evaluation

end ArithmeticCore.V.Vojta.TransferCertificate.PerturbedTowerFiltration
