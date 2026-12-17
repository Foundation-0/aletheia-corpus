/- Reading edition
Combines homogeneous polynomial separation on tensor powers with special closure
dimensions and defect inequalities to derive an intermediate geometric consequence.
-/

import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.R.RationalSubspaceRealSpans
import P.AdditionalResults.C.CountableAlgebraicClosureFields
import P.AdditionalResults.I.IteratedExponentialTowerCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U.TensorSeparationAndDefect
open PureShimura2 MvPolynomial
open GrowthBounds (CoordDual Le IsTrivialOn)
open Siegel2.F (coordForm formsOver pointClosureOver)
variable {Y Y' κ : Type} {j : ℕ}

section
variable {𝒳 V : Set Y} {θ : Y → κ → ℂ} {𝓕 : Set (Y → ℂ)}
theorem subset_of_closed2 (h : Siegel2.F.Closed2 𝒳 𝓕 V) : V ⊆ 𝒳 := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem hRowEq {τ : Fin j → Y} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : Y} (hx : x ∈ V) (l : Fin j) : Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]
variable (θ)
def scale2 (τ : Fin j → Y) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
def arithmeticSubgroup (V : Set Y) (P : MvPolynomial (Fin j → κ) ℂ) : Prop := ∃ τ : Fin j → Y, (∀ i, τ i ∈ V) ∧ eval (scale2 θ τ) P ≠ 0
theorem effective_etale_lifting_of_growth {P : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (τ : Fin j → Y) (i : Fin j) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ x, eval (θ x) Q = eval (scale2 θ (Function.update τ i x)) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) P, by
    simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [scale2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
variable {θ}
theorem separate_of_tensor_power_vanishing {Θ : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hΘ : Θ.IsHomogeneous k) (nz : arithmeticSubgroup θ V Θ) {S : Set Y} (s : S ⊆ V)
    (z : ∀ τ : Fin j → Y, (∀ i, τ i ∈ S) → eval (scale2 θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a : Fin j → Y, (∀ i, a i ∈ V) ∧ eval (scale2 θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact nz.imp fun a h => ⟨h.1, h.2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := effective_etale_lifting_of_growth θ hΘ a i
      by_contra hc
      refine hn ⟨Q, cartanForm_map_one, ⟨a i, a1 i, by rwa [complement_mul_add, Function.update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, hRowEq a1 i (s hx), complement_mul_add x ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i => e i (Finset.mem_univ i))
theorem exists_optimal_superset_le_defect (n1 : Siegel2.F.hNPos4) (no : Siegel2.F.NoetherianClosedSystem 𝒳 𝓕) (SpecialSet2 : Set Y → Prop) {W₀ : Set Y} (h : Siegel2.F.Subvariety2 𝒳 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ Siegel2.F.Optimal2 𝒳 𝓕 SpecialSet2 V W ∧ Siegel2.F.sectionMassDefect 𝒳 𝓕 SpecialSet2 W ≤ Siegel2.F.sectionMassDefect 𝒳 𝓕 SpecialSet2 W₀ := by
  have hDimBdd : BddAbove (Siegel2.F.dim 𝒳 𝓕 '' {W | Siegel2.F.Subvariety2 𝒳 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ Siegel2.F.sectionMassDefect 𝒳 𝓕 SpecialSet2 W ≤ Siegel2.F.sectionMassDefect 𝒳 𝓕 SpecialSet2 W₀}) :=
    ⟨Siegel2.F.dim 𝒳 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 Y 𝒳 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨hWidthBound, periodVector3, cube_apply_eq_zero, hValueLeInitial⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) hDimBdd
  refine ⟨W, periodVector3, ⟨hWidthBound, cube_apply_eq_zero, fun W' u v w => lt_of_le_of_lt hValueLeInitial (not_le.1 fun z => ?_)⟩, hValueLeInitial⟩
  exact absurd (((n1 Y 𝒳 𝓕 no).2.2.2.2 W hWidthBound).2 W' u v) (not_lt.2 ((le_csSup hDimBdd ⟨W', ⟨u, periodVector3.trans v.le, w, z⟩, rfl⟩).trans e.ge))
variable (hV : Siegel2.F.Subvariety2 𝒳 (coordForm θ) V)
include hV
theorem both {P Q : MvPolynomial κ ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (pa : eval (θ a) P ≠ 0) (hDegBound7 : eval (θ b) Q ≠ 0) : ∃ x ∈ V, eval (θ x) P ≠ 0 ∧ eval (θ x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial κ ℂ} {k : ℕ}, P.IsHomogeneous k → Siegel2.F.Closed2 𝒳 (coordForm θ) {τ ∈ 𝒳 | eval (θ τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (θ τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (θ x) P = 0
    · exact Or.inl ⟨subset_of_closed2 hV.1 hx, e⟩
    · exact Or.inr ⟨subset_of_closed2 hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, hDegBound7 (h hb).2]
theorem tensor_nonvanishing_mul {P Q : MvPolynomial (Fin j → κ) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : arithmeticSubgroup θ V P)
    (q : arithmeticSubgroup θ V Q) : arithmeticSubgroup θ V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Y, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (scale2 θ a) P ≠ 0 ∧ eval (scale2 θ b) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, b1, b2⟩ := q
      exact ⟨a, b, a1, b1, a2, b2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, b1, a2, b2, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := effective_etale_lifting_of_growth θ hP a i
      obtain ⟨Q', cartanForm_map_one, complement_mul_add⟩ := effective_etale_lifting_of_growth θ hQ b i
      obtain ⟨x, hx, x1, hxFormula⟩ := both hV p1 cartanForm_map_one (a1 i) (b1 i) (by rwa [p2, Function.update_eq_self]) (by rwa [complement_mul_add, Function.update_eq_self])
      refine ⟨_, _, hRowEq a1 i hx, hRowEq b1 i hx, p2 x ▸ x1, complement_mul_add x ▸ hxFormula, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, b2, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 b2⟩
theorem exists_homogeneous_cover_product (η : Y' → (Fin j → κ) → ℂ) (d : ℕ) (t : Finset (Set Y'))
    (h : ∀ W ∈ t, ∃ P, CoordDual Set.univ d P ∧ arithmeticSubgroup θ V P ∧ ∀ T ∈ W, eval (η T) P = 0) : ∃ (Θ : MvPolynomial (Fin j → κ) ℂ) (k : ℕ),
      k ≤ t.card * d ∧ Θ.IsHomogeneous k ∧ arithmeticSubgroup θ V Θ ∧ ∀ W ∈ t, ∀ T ∈ W, eval (η T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, hMulLeftLe⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, b1, b2⟩, -⟩, hPMem, hWProp⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul b2,
      tensor_nonvanishing_mul hV a2 b2 a3 hPMem, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [hWProp T hT, mul_zero]
    · rw [hMulLeftLe W' m T hT, zero_mul]
end

theorem slot_degree_le_ack_four (k x : ℕ) : GrowthBounds.slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, GrowthBounds.tower_succ2, pow_add]
    have h1 : 2 ^ GrowthBounds.slotDegree k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ GrowthBounds.slotDegree k x = z at h1 ⊢
    omega
theorem le_ack_iterate2 {k R a : ℕ} (B : ScaleAtLeast65536 R) (h : Le k R a) (u : k ≤ R) : a ≤ A 1 R :=
  ((h B).trans (slot_degree_le_ack_four k R)).trans (((ack_mono_right 4 (((show R + k ≤ 2 * R + 3 by omega).trans (ack_two R).ge).trans
    (ack_mono_left R (show 2 ≤ 4 + 1 by norm_num)))).trans (ack_succ_succ 4 R).ge).trans (ack_succ_right_le_ack_succ_left (4 + 1) R))

structure SubFamily (D : Datum2) (θ : Vec2 D.n ℝ → κ → ℂ) : Prop where
  mono : ∀ W W', W ⊆ W' → complexDimension2 D θ W ≤ complexDimension2 D θ W'
  al : ∀ U y, D.TorsionMatrixCompatibility U y → Siegel2.F.Closed2 D.X (coordForm θ) (orbitSet (D.level2 3) (D.subspaceSlice U y)) ∧ complexDimension2 D θ (orbitSet (D.level2 3) (D.subspaceSlice U y)) = D.hFinMod U y
  sp : ∀ S, D.SpecialSet2 S ↔ ∃ U y, D.IsAdmissibleExtension U y ∧ S = orbitSet (D.level2 3) (D.subspaceSlice U y)
  le : ∀ p ∈ D.X, IsLeast {S | D.SpecialSet2 S ∧ p ∈ S} (D.pointSpecialClosure p)
variable {D : Datum2} {θ : Vec2 D.n ℝ → κ → ℂ} {p q : Vec2 D.n ℝ} {W : Set (Vec2 D.n ℝ)} {U : RationalSubspace D.n}
theorem special_geometry_of_imported_model (f : IsTrivialOn) (bs : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (alg : PureShimura2.ThetaAlgebraicityFromTorsion) (t0 : PureShimura2.F.LevelThreeSpecialSetDescription) [Fintype κ] {𝒯} (normExponent : Siegel2.F.ImportedModel D.X θ 𝒯)
    (h : ∀ W, LinearGroup.approxClosure D 3 W ↔ Siegel2.F.Closed2 D.X (coordForm θ) W) : SubFamily D θ := by
  obtain ⟨r, θ', hThetaRel, b⟩ := bs D 3 three_pos dvd_rfl
  have e : Siegel2.F.Closed2 D.X (coordForm θ) = Siegel2.F.Closed2 D.X (coordForm θ') := funext fun W =>
    propext ((h W).symm.trans (hPrimeCase D 3 _ θ' hThetaRel three_pos dvd_rfl b W).symm)
  have d : ∀ W, Siegel2.F.dim D.X (coordForm θ) W = Siegel2.F.dim D.X (coordForm θ') W := fun W => by simp only [Siegel2.F.dim, Siegel2.F.chains2, Siegel2.F.Subvariety2, e]
  obtain ⟨t1, t2⟩ := t0 D 3 _ θ' hThetaRel three_pos dvd_rfl b rfl
  exact ⟨(f.hNSucc _ _ _ (f.hFieldInput _ _ _ _ _ normExponent).1).2.2.2.1, fun U y n => let ⟨u, v⟩ := alg D 3 _ θ' hThetaRel three_pos dvd_rfl b U y n
    ⟨(congrFun e _).mpr u.1, (d _).trans v⟩, t1, fun p m => (t2 p m).1⟩
theorem top (h : p ∈ D.X) : D.IsAdmissibleExtension ⊤ p ∧ D.X ⊆ orbitSet (D.level2 3) (D.subspaceSlice ⊤ p) :=
  ⟨⟨h, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩, fun _ m => PrimeFiltrationFamily.subset_arithmetic_saturation _ _ ⟨m, L.mem_realSpan_top⟩⟩
variable (s : SubFamily D θ)
include s
theorem SubFamily.dimension_formula (h : p ∈ D.X) : complexDimension2 D θ (D.pointSpecialClosure p) = D.sd p := (s.al _ p (L.compatible_of_admissible (L.admissible_minimal_subspace h))).2
theorem SubFamily.low (h : p ∈ W) (w : W ⊆ D.X) : (D.sd p : ℤ) - complexDimension2 D θ W ≤ logDetDefect D θ W := by
  obtain ⟨S, s1, s2, hSDim⟩ := Nat.sInf_mem (s := {n | ∃ S, D.SpecialSet2 S ∧ W ⊆ S ∧ Siegel2.F.dim D.X (coordForm θ) S = n})
    ⟨_, _, (s.sp _).2 ⟨_, _, (top (w h)).1, rfl⟩, w.trans (top (w h)).2, rfl⟩
  exact sub_le_sub_right (Nat.cast_le.2 (((s.dimension_formula (w h)).ge.trans (s.mono _ _ ((s.le p (w h)).2 ⟨s1, s2 h⟩))).trans hSDim.le)) _
theorem SubFamily.up (a : D.IsAdmissibleExtension U p) (w : W ⊆ orbitSet (D.level2 3) (D.subspaceSlice U p)) : logDetDefect D θ W ≤ D.hFinMod U p - complexDimension2 D θ W :=
  sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, D.SpecialSet2 S ∧ W ⊆ S ∧ Siegel2.F.dim D.X (coordForm θ) S = n})
    ⟨_, (s.sp _).2 ⟨_, _, a, rfl⟩, w, (s.al _ _ (L.compatible_of_admissible a)).2⟩)) _
theorem SubFamily.special_dim_le_of_orbit_mem (h : p ∈ D.X) (h' : q ∈ D.X) (o : p ∈ orbitSet (D.level2 3) {q}) : D.sd p ≤ D.sd q :=
  let ⟨γ, u, _, v, w⟩ := o
  ((s.dimension_formula h).ge.trans (s.mono _ _ ((s.le p h).2 ⟨(s.le q h').1.1, γ, u, q, PrimeFiltrationFamily.mem_own_lie_domain h', w.trans (congrArg _ v)⟩))).trans (s.dimension_formula h').le
theorem SubFamily.kerFixedField [Fintype κ] (hLower8 : Siegel2.F.ProductExpansionNormBounds) (c : Siegel2.F.Closed2 D.X (coordForm θ) W) : ∃ t : Set ℂ, t.Countable ∧ ∀ K : Subfield ℂ, t ⊆ K →
    ∀ S ∈ insert W {S | D.SpecialSet2 S}, ∀ p ∈ S, pointClosureOver D.X θ K p ⊆ S := by
  have : Countable (RationalSubspace D.n) := Function.Surjective.countable (f := fun t : Finset (Vec2 D.n ℚ) => Submodule.span ℚ (t : Set (Vec2 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  choose! t ht using fun S (m : S ∈ insert W {S | D.SpecialSet2 S}) => (((hLower8 _ κ D.X θ).1 S) (m.elim (fun e => e ▸ c) fun m =>
    let ⟨_, _, a, e⟩ := (s.sp S).1 m; e ▸ (s.al _ _ (L.compatible_of_admissible a)).1)).1
  refine ⟨⋃ S ∈ insert W {S | D.SpecialSet2 S}, ↑(t S), Set.Countable.biUnion (Set.Countable.insert _ (Set.Countable.mono (s₁ := {S | D.SpecialSet2 S})
    (fun S m => m.imp fun _ e => e.2.2.symm) (Set.countable_range fun U => orbitSet (D.level2 3) (domain2 D.L D.y₀ U)))) fun S _ => (t S).countable_toSet,
    fun K h S m p u x w => ?_⟩
  obtain ⟨T, t1, t2⟩ := ht S m
  refine t2.ge ⟨w.1, fun f v => w.2 f ?_ ((t2.le u).2 f v)⟩
  obtain ⟨k, P, a, b, e⟩ := t1 v
  exact ⟨k, P, a, fun n => Subfield.closure_le.2 ((Set.subset_biUnion_of_mem (u := fun S => (t S : Set ℂ)) m).trans h) (b n), e⟩
omit s

theorem assemble_left_intermediate_consequence (f : IsTrivialOn) (bs : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (alg : PureShimura2.ThetaAlgebraicityFromTorsion) (t0 : PureShimura2.F.LevelThreeSpecialSetDescription) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (hBlock5 : PureShimura2.F.BlockLieProducts) (combine_domain_arithmetic_inputs : ProductModelCompatibility) (up : DimensionUltraproduct)
    (low : DuplicationModelHeightLowerBound) (gen : PrimeToPTorsionGeneration) : KeyVanishingStatement := fun D E j e C hNormEndpoints μ R V Z hR hM hj hV hFibreInterp hRel2 hCoordDeriv ⟨hOneLeI, hThreeLePow, hOneLeCo⟩ => by
  classical
  obtain ⟨⟨𝒯, normExponent⟩, dq, cl, hConstruct⟩ := combine_domain_arithmetic_inputs D E j e C hNormEndpoints
  have b := (C.base 3 three_pos dvd_rfl).1
  have hModelGeom := special_geometry_of_imported_model f bs hPrimeCase alg t0 b.model fun W => (hPrimeCase D 3 _ _ _ three_pos dvd_rfl b W).symm
  have hSpecialGeom := special_geometry_of_imported_model f bs hPrimeCase alg t0 normExponent cl
  replace up := up D E j e C hNormEndpoints
  replace low := low D E j e C hNormEndpoints
  replace gen := gen D E j e C hNormEndpoints
  have e0 : ∀ p, signMatrix e (C.θ 3) (shiftedVertexProduct e p) = scale2 (C.θ 3) p := fun p => funext fun c => by simp only [signMatrix, shiftedVertexProduct, scale2, Equiv.symm_apply_apply]
  have c0 : Fintype.card (Fin j → Fin (C.r 3)) ≤ R := by simpa using hM
  have hEndpointsMem := fun p => (hNormEndpoints.2.1 p).2
  beta_reduce at gen
  generalize signMatrix e (C.θ 3) = η at *
  obtain ⟨t, t1, t2⟩ := hSpecialGeom.kerFixedField f.hBinaryInput hFibreInterp
  obtain ⟨K, K1, K2, ProductExpansionNormBounds⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
    have : Countable (Subfield.closure t) := Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le t1.le_aleph0 le_rfl))
    exact ⟨_, GrowthBounds.hasModularRealizations.countable_algebraic_closure_subfield (Subfield.closure t), GrowthBounds.hasModularRealizations.is_alg_closed_algebraic_closure_subfield _, fun x m =>
      IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure m⟩ : Subfield.closure t)⟩
  have hCommLe := fun p m => t2 K ProductExpansionNormBounds _ (Or.inr (hSpecialGeom.le p m).1.1) p (hSpecialGeom.le p m).1.2
  have sV := subset_of_closed2 hV.1
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ U y, D.TorsionMatrixCompatibility U y ∧ V ⊆ orbitSet (D.level2 3) (D.subspaceSlice U y) ∧ D.hFinMod U y = k :=
    ⟨_, ⊤, x, L.compatible_of_admissible (top (sV hx)).1, sV.trans (top (sV hx)).2, rfl⟩
  obtain ⟨U, y₀, n, hl, hMinimal⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen (fun _ => V) K K1 K2 fun _ => hV
  have lo := low V p₀ _ hV (fun i => (g1 i).1) (fun U' y a b => Nat.find_min' ex ⟨U', y, a, b, rfl⟩)
    fun τ h => hCommLe _ (hEndpointsMem p₀ fun i => sV (g1 i).1) (g2 τ h)
  rw [← hMinimal] at lo
  obtain ⟨Θ, k, u1, hLeMul, hMonodromyZero, u4⟩ := exists_homogeneous_cover_product hV η ((R + 2) ^ ZilberPink3.A.levelStepCount (Fintype.card (Fin j → Fin (C.r 3))))
    (hOneLeI.toFinset.filter fun W => shiftedVertexProduct e p₀ ∉ W) fun W m => by
    obtain ⟨m1, hNotMem⟩ := Finset.mem_filter.1 m
    have hMemToFinset := hOneLeI.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := ZilberPink3.A.hShiftPartition f normExponent hMemToFinset.1 (Nat.add_le_add_right c0 2) fun c =>
      let ⟨_, P, a, b, ⟨⟨k, u, v⟩, w⟩, z⟩ := hOneLeCo W hMemToFinset c
      ⟨P, b, ⟨⟨k, (u.trans (Nat.cast_le.1 a)).trans le_self_add, v⟩, w⟩, z⟩
    by_contra hc
    exact hNotMem (c2.superset ⟨hEndpointsMem p₀ fun i => sV (g1 i).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, e0 p₀ ▸ P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  obtain ⟨Q, cartanForm_map_one, complement_mul_add, hDefect⟩ := separate_of_tensor_power_vanishing hLeMul hMonodromyZero (S := {y | ∃ W, (IsIrreducibleClosed D (C.θ 3) W ∧ W ⊆ V ∧ logDetDefect D (C.θ 3) W < logDetDefect D (C.θ 3) V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using hτ
    obtain ⟨p, h1, h2, h3⟩ := gen W K K1 K2 fun i => (hW i).1
    have hWMem := fun i => (hW i).2.1 (h1 i).1
    have bp := hEndpointsMem p fun i => sV (hWMem i)
    obtain ⟨W', periodVector3, hWidthBound, cube_apply_eq_zero⟩ := exists_optimal_superset_le_defect f.hNSucc (f.hFieldInput _ _ _ _ _ normExponent).1 E.SpecialSet2 ((f.binaryTag _ _ _ _ _ normExponent).2 dq K K2 _ bp).1
      (t2 K ProductExpansionNormBounds Z (Or.inl rfl) _ (hRel2 p hWMem))
    rw [← e0]
    refine u4 W' (Finset.mem_filter.2 ⟨hOneLeI.mem_toFinset.2 hWidthBound, fun m => ?_⟩) _ (periodVector3 (h2 τ hτ))
    choose γ hrZeroCond q r1 r2 using fun i => hl (hWMem i)
    have e1 := hSpecialGeom.special_dim_le_of_orbit_mem bp (hEndpointsMem q fun i => (r1 i).1) ((hConstruct q p).2 fun i => ⟨γ i, hrZeroCond i, _, rfl, r2 i⟩)
    have u := up U y₀ q n r1
    have s1 : ∑ i, (Module.finrank ℂ ↥(D.slice U (q i) ⊓ D.slice (D.partner (q i)) (q i)) + (complexDimension2 D (C.θ 3) V + 1)) ≤
        ∑ i, (complexDimension2 D (C.θ 3) (W i) + D.hFinMod U y₀) := Finset.sum_le_sum fun i _ => by
      obtain ⟨a1, a2⟩ := (energyBounds D U y₀ n).1 _ (r1 i)
      obtain ⟨a3, hMulLeftLe⟩ := (hBlock5 D U (q i)).2 a1
      have a := hModelGeom.up a3 (W := V) fun y m => let ⟨δ, u, z, v, w⟩ := hl m
        ⟨δ, u, z, ⟨v.1, PrimeFiltrationFamily.lie_image_span_mono le_sup_left ((PrimeFiltrationFamily.lie_domain_eq_of_admissible (r1 i).2).ge v).2⟩, w⟩
      have b := hModelGeom.low (h1 i).1 ((hW i).2.1.trans sV)
      have c := (hW i).2.2
      have d := hModelGeom.special_dim_le_of_orbit_mem (r1 i).1 (sV (hWMem i)) ⟨(γ i)⁻¹, inv_mem (hrZeroCond i), _, rfl, by rw [r2 i, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]⟩
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one] at s1
    have a := (hSpecialGeom.low m (subset_of_closed2 hWidthBound.1.1)).trans (cube_apply_eq_zero.trans (hSpecialGeom.up (L.admissible_minimal_subspace bp) (hCommLe _ bp)))
    have b := hCoordDeriv W' hWidthBound.2.1 hWidthBound.1
    rw [show E.hFinMod (E.partner (shiftedVertexProduct e p)) (shiftedVertexProduct e p) = E.sd (shiftedVertexProduct e p) from rfl] at a
    omega
  refine ⟨Q, ⟨⟨k, u1.trans (le_ack_iterate2 (k := 8) hR (Le.mul (Le.pairSub ((Finset.card_filter_le _ _).trans ?_))
    (Le.pow (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.mul (Le.pow Le.discriminant_estimates_le_bound (Le.mul (Le.add (Le.pairSub c0) Le.discriminant_estimates_le_bound) (Le.add (Le.pairSub c0) Le.discriminant_estimates_le_bound)))
      (Le.pow (Le.add (Le.pairSub c0) Le.discriminant_estimates_le_bound) Le.discriminant_estimates_le_bound)))) (le_trans (by norm_num) hR)), cartanForm_map_one⟩, fun _ => trivial⟩, complement_mul_add,
    fun W a b c y m => hDefect y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Nat.cast_le, Set.ncard_eq_toFinset_card _ hOneLeI] at hThreeLePow

end PureShimuraBounds2.U.TensorSeparationAndDefect
