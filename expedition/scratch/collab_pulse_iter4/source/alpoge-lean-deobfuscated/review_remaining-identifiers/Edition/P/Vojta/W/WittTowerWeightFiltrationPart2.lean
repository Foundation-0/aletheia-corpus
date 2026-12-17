/- Reading edition
Proves multiplicativity, naturality and truncation stability of Witt tower evaluations,
defines perturbation weights and a weighted triple filtration, and shows perturbed
transfer polynomials and cleared tower representatives respect weight bounds.
-/

module
public import P.Vojta.M.ModelEliminationStatementChainPart2
public import P.CoordinateModels.W.WittPolynomialEvaluationAndDerivatives
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality
public import P.CoordinateModels.W.WittCoordinateVariableCoefficients
public import Q.SpecialSubvarieties.W.WittVectorFilteredDegreeBounds
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)

namespace Final3

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s)

theorem tower_mul {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.expTower 𝓜 (v * w) u = κ.expTower 𝓜 v u * κ.expTower 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameExponentData.expTower] <;> ring

theorem auxiliary_mul {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.evalFrameMonomial 𝓜 l D (v * w) u = κ.evalFrameMonomial 𝓜 l D v u * κ.evalFrameMonomial 𝓜 l D w 1 := by
  simp [FrameExponentData.evalFrameMonomial]
  ring

theorem auxiliary_add_exponent {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.evalFrameMonomial 𝓜 l (D + D') v u = κ.evalFrameMonomial 𝓜 l D v u * v κ.top ^ D' := by
  simp only [FrameExponentData.evalFrameMonomial, pow_add]
  ring

theorem tower_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R) (u : Bool → Rˣ)
    (i : TowerConstants2 Φ s) : κ.expTower 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.expTower 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameExponentData.expTower, ← map_zpow]

theorem auxiliary_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.evalFrameMonomial 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.evalFrameMonomial 𝓜 l D v u) := by
  simp [FrameExponentData.evalFrameMonomial, ← map_inv, ← map_pow]

theorem truncate_tower_congr {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ) {v v' : Φ → WittVector p R}
    (u : Bool → (WittVector p R)ˣ) (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g))
    (i : TowerConstants2 Φ s) : WittVector.truncate n (κ.expTower 𝓜 v u i) = WittVector.truncate n (κ.expTower 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [FrameExponentData.expTower, h]

theorem coeff_zero_auxiliary {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ) (v : Φ → WittVector p R)
    (u : Bool → (WittVector p R)ˣ) : (κ.evalFrameMonomial 𝓜 l D v u).coeff 0 = (v (𝓜.twistedBlock κ.frame)).coeff 0 ^ l *
      (v κ.top).coeff 0 ^ D * ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [FrameExponentData.evalFrameMonomial, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ)

def pPowerWeight {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) : ℤ :=
  Finsupp.weight (fun v : CoordIndex dep => (p : ℤ) ^ v.1.2) a

theorem perturbation_weight_add {ι : Type} {dep : ι → ℕ} (a b : WittMultiIndex dep) :
    pPowerWeight p (a + b) = pPowerWeight p a + pPowerWeight p b := map_add _ _ _

theorem perturbation_weight_zero {ι : Type} {dep : ι → ℕ} : pPowerWeight p (0 : WittMultiIndex dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem indexWeight_mul_pow3 {ι : Type} (n : ℕ) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a * (p : ℝ) ^ n = p * (pPowerWeight p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, pPowerWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, coordWeight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem index_weight_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : WittMultiIndex fun _ : ι => n) (k : ℝ) :
    indexWeight p 1 a ≤ k ↔ (pPowerWeight p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := indexWeight_mul_pow3 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (pPowerWeight p a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem_weight_at_most_zero {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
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

def shiftedWeightSubgroup (x : ℤ) : AddSubgroup (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J) ∧
    (x < pPowerWeight p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem mem_filtration_of_nonneg {h : CoordPolynomial K fun _ : Φ => n} (hh : h ∈ weightAtMost p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ shiftedWeightSubgroup p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · rw [coeff_C]
    split_ifs with ha
    · subst hIndexJ ha
      refine ⟨by simpa [indexWeight] using hh, fun h => ?_⟩
      rw [perturbation_weight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem coeff_mem_weightAtMost2 {P : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) :
    (MvPolynomial.map C P : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ shiftedWeightSubgroup p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [perturbation_weight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem C_X_mem_filtration (v : CoordIndex fun _ : ι => n) :
    (C (X v) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ shiftedWeightSubgroup p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · subst hIndexJ
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [indexWeight] using C_mem_weight_at_most_zero p (1 : K),
        fun h => absurd h (by subst ha; simp [pPowerWeight, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def tripleFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := shiftedWeightSubgroup p n N
  one := by simpa using mem_filtration_of_nonneg (ι := ι) (κ := κ) (N := N) (C_mem_weight_at_most_zero p (1 : K)) le_rfl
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
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, perturbation_weight_add] at h
      rcases lt_or_ge x (pPowerWeight p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem tripleFiltration_monotone : Monotone (tripleFiltration (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMap_mem_triple (c : K) :
    algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (tripleFiltration p n N).F 0 := by
  have : algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact mem_filtration_of_nonneg (C_mem_weight_at_most_zero p c) le_rfl

theorem pow_mem_filtration_zero3 {S : Type} [CommRing S] (Ψ : WittAuxiliary.Filtration2 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)
  (κ : FrameExponentData Φ B s) (n : ℕ)

def shiftedFamily2 (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n)) :
    CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def liftedWittVariables2 : CoordinateFamily p (TowerConstants2 Φ s) (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n) :=
  CoordinateFamily.map C (wittVariables p (fun _ : TowerConstants2 Φ s => n) (CoordPolynomial K fun _ : Φ => n))

def auxiliaryTowerEval (l E : ℕ) (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n)) (R : CoordPolynomial K fun _ : TowerConstants2 Φ s => n) :
    CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n :=
  (κ.evalFrameMonomial 𝓜 l E (shiftedFamily2 p n ρ) 1).coeff 0 ^ p ^ (n - 1) * ev K _ (liftedWittVariables2 p n * κ.expTower 𝓜 (shiftedFamily2 p n ρ) 1) R

variable {p} in
theorem hasWittDegreeBound_tower {S : Type} [CommRing S] {Ψ : WittAuxiliary.Filtration2 S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, WittAuxiliary.HasWittDegreeBound Ψ 0 m (w f)) (i : TowerConstants2 Φ s) : WittAuxiliary.HasWittDegreeBound Ψ 0 m (κ.expTower 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [FrameExponentData.expTower] using hw (𝓜.inv κ.top)
  · simpa [FrameExponentData.expTower] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [FrameExponentData.expTower] using (WittAuxiliary.HasWittDegreeBound.one2 : WittAuxiliary.HasWittDegreeBound Ψ 0 m (1 : WittVector p S))
  · simpa [FrameExponentData.expTower] using hw (𝓜.fr κ.frame i)
  · simpa [FrameExponentData.expTower] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem auxiliaryTowerEval_mem_filtration (hn : 0 < n) (N : ℝ) (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) (l E k : ℕ)
    (R : CoordPolynomial K fun _ : TowerConstants2 Φ s => n) (hR : R ∈ weightAtMost p _ K 1 k) :
    auxiliaryTowerEval p 𝓜 κ n l E ρ R ∈ (tripleFiltration p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := tripleFiltration (K := K) (Φ := Φ) (ι := TowerConstants2 Φ s) (κ := Fin s) p n N
  have hw : ∀ f, WittAuxiliary.HasWittDegreeBound Ψ 0 (n - 1) (shiftedFamily2 p n ρ f) := fun f =>
    WittAuxiliary.HasWittDegreeBound.one2.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact coeff_mem_weightAtMost2 (hρ f j (by omega))
  have hGraded : ∀ i, WittAuxiliary.HasWittDegreeBound Ψ 1 (n - 1) (liftedWittVariables2 p n i) := fun i j hj => by
    rw [liftedWittVariables2, CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.wittVariables_coeff (by omega : j < n), one_mul]
    exact C_X_mem_filtration _
  have hg : WittAuxiliary.HasWittDegreeBound Ψ 0 (n - 1) (κ.evalFrameMonomial 𝓜 l E (shiftedFamily2 p n ρ) 1) := by
    simp only [FrameExponentData.evalFrameMonomial, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).of_eq2 (by ring)
  have hCoeffMem : (κ.evalFrameMonomial 𝓜 l E (shiftedFamily2 p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_filtration_zero3 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, WittAuxiliary.HasWittDegreeBound Ψ 1 (n - 1) (liftedWittVariables2 p n i * κ.expTower 𝓜 (shiftedFamily2 p n ρ) 1 i) := fun i =>
    ((hGraded i).mul (hasWittDegreeBound_tower 𝓜 κ hw i)).of_eq2 (by ring)
  have hEvMem : ev K _ (liftedWittVariables2 p n * κ.expTower 𝓜 (shiftedFamily2 p n ρ) 1) R ∈ Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le Ψ tripleFiltration_monotone algebraMap_mem_triple (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
      fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (index_weight_le_iff p hn a k).1 (mem_weightAtMost_iff.1 hR a ha)
      change pPowerWeight p a ≤ _
      exact_mod_cast this
  unfold auxiliaryTowerEval
  simpa only [zero_add] using Ψ.mul hCoeffMem hEvMem
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s)

def optionVarsToTower (n : ℕ) : CoordPolynomial K (fun _ : Option Φ => n) →ₐ[K] CoordPolynomial K fun _ : TowerConstants2 Φ s => n :=
  ev K _ fun o => wittVariables p (fun _ : TowerConstants2 Φ s => n) K (Sum.inl o)

variable {p} in
theorem ev_optionVarsToTower {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p (TowerConstants2 Φ s) S)
    (X : CoordPolynomial K fun _ : Option Φ => n) : ev K _ z (optionVarsToTower p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (optionVarsToTower (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, optionVarsToTower, ev_X]
    rw [AdditionPullback.wittVariables_coeff (dep := fun _ : TowerConstants2 Φ s => n) (l := Sum.inl v.1.1) v.2, ev_X]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
theorem optionVarsToTower_mem_weightAtMost {n : ℕ} (hn : 0 < n) {X : CoordPolynomial K fun _ : Option Φ => n} {c : ℝ} (hX : X ∈ weightAtMost p _ K 1 c) :
    optionVarsToTower (s := s) p n X ∈ weightAtMost p _ K 1 c := by
  have h : aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : TowerConstants2 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : TowerConstants2 Φ s => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ (WittAuxiliary.weightFiltration_monotone _) (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ a)
      (fun v : CoordIndex (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [AdditionPullback.wittVariables_coeff v.2]
      exact WittAuxiliary.X_mem_weightFiltration _ _
    · exact Int.le_floor.2 (by exact_mod_cast (index_weight_le_iff p hn a c).1 (mem_weightAtMost_iff.1 hX a ha))
  have e : optionVarsToTower (s := s) p n X = aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : TowerConstants2 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_weightAtMost_iff]
  intro b hb
  rw [index_weight_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem exists_tower_clearing (clear : HomogeneousClearing) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n)
    (hH : ∀ a, H.coeff a ∈ weightAtMost p _ K 1 c ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < pPowerWeight p a → H.coeff a = 0)) :
    ∃ R' : CoordPolynomial K (fun _ : TowerConstants2 Φ s => n), R' ∈ weightAtMost p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.expTower 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have hc := fun (h : CoordPolynomial K fun _ : Φ => n) (hh : h ∈ weightAtMost p _ K 1 c) => clear p K Φ n c h hn hh
  choose liftCoeff3 hLiftSpec21 hCF4 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * optionVarsToTower p n (liftCoeff3 (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : indexWeight p 1 a ≤ k := by
      rw [index_weight_le_iff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : CoordPolynomial K fun _ : TowerConstants2 Φ s => n) ∈ weightAtMost p _ K 1 k := by
      rw [mem_weightAtMost_iff]
      intro b hb
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := optionVarsToTower_mem_weightAtMost (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (mem_weightAtMost_iff.2 fun b hb => le_of_eq (mem_exactWeight_iff.1 (hLiftSpec21 (H.coeff a) (hH a).1) b hb))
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
    have e : (fun o : Option Φ => κ.expTower 𝓜 v u (Sum.inl o)) = fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, ev_optionVarsToTower, e, hCF4 _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

end Final3
end ArithmeticCore.V.WittConstruction
