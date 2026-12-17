/- Reading edition
Constructs finite powers of period domains and transfers homogeneous polynomial
representations, closed set criteria and congruence orbit membership to tensor product
coordinates.
-/

import P.PureShimura.P.ProductModularFormSlices
import P.PureShimura.P.ProductsOfThetaBases
import P.Siegel.G.GaloisTorsionFieldStatements

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds2.U.PeriodDomainPowers
open PureShimura2 PureShimura2.LinearGroup.isChartPlace Matrix MvPolynomial Function
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
variable {D E E' : Datum2} {j : ℕ} {κ : Type}
section
variable (u : Fin j → κ → ℂ) (c : Fin j → κ)
theorem hRowEq (i t) : ∏ l, u l (update c i t l) = (∏ l ∈ Finset.univ.erase i, u l (c l)) * u i t := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem prod_mul_pow_eq_prod_updates (c' : Fin j → κ) : (∏ l, u l (c' l)) * (∏ l, u l (c l)) ^ j = (∏ l, u l (c l)) * ∏ i, ∏ l, u l (update c i (c' i) l) := by
  rw [← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hRowEq, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; ring
variable {u}
theorem proportional_prod {v : Fin j → κ → ℂ} (h : ∀ i, NonzeroScalarProportional (u i) (v i)) : NonzeroScalarProportional (fun c : Fin j → κ => ∏ i, u i (c i)) fun c => ∏ i, v i (c i) := by
  choose s n h using h
  exact ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => n i, funext fun c => by simp [h, Finset.prod_mul_distrib]⟩
end
theorem exists_imported_model_tensor_power [Fintype κ] {A B : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : Siegel2.F.ImportedModel X θ 𝒯) {Y : Set B} {π : B → Fin j → A}
    (h : ∀ z ∈ Y, ∀ i, π z i ∈ X) (h' : ∀ p, (∀ i, p i ∈ X) → ∃ z ∈ Y, π z = p) :
    ∃ blockFamily2, Siegel2.F.ImportedModel Y (fun z (c : Fin j → κ) => ∏ i, θ (π z i) (c i)) blockFamily2 := by
  classical
  refine ⟨Finset.univ.image fun p : (Fin j → κ) × (Fin j → 𝒯) => insert p.1 (Finset.univ.biUnion fun i => (p.2 i).1.image (update p.1 i)),
    fun z a => ?_, fun z a => ?_, ?_⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    exact ne_iff.2 ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => n i⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    choose T t k using fun i => m.ratIndicator _ (h z a i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c, fun i => ⟨T i, t i⟩)), Finset.prod_ne_zero_iff.2 fun d o => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at o
    rcases o with rfl | ⟨i, -, s, o, rfl⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => n i
    · rw [hRowEq fun i => θ (π z i)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) (Finset.prod_ne_zero_iff.1 (k i) s o)
  · rintro x - ⟨_, o, k⟩ r
    obtain ⟨⟨c, T⟩, -, rfl⟩ := Finset.mem_image.1 o
    rw [Finset.prod_ne_zero_iff] at k
    have n := k c (Finset.mem_insert_self _ _)
    choose p a s s0 hs using fun i => m.image (x ∘ update c i) (ne_iff.2 ⟨c i, by simpa using n⟩)
      ⟨_, (T i).2, Finset.prod_ne_zero_iff.2 fun t o => k _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩))⟩ fun l P q v => (eval_rename _ _ _).symm.trans
      (r l _ q.rename_isHomogeneous fun z b => by
        rw [eval_rename, show (fun c : Fin j → κ => ∏ i, θ (π z i) (c i)) ∘ update c i = (∏ l ∈ Finset.univ.erase i, θ (π z l) (c l)) • θ (π z i) from
          _root_.funext (hRowEq (fun i => θ (π z i)) c i), TranscendenceData.toFiltration_smul2 q, v _ (h z b i), mul_zero])
    obtain ⟨z, b, rfl⟩ := h' p a
    refine ⟨z, b, x c * (∏ i, s i) / x c ^ j, div_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => s0 i)) (pow_ne_zero _ n),
      _root_.funext fun d => ?_⟩
    have q := IsHomogeneous.prod Finset.univ _ _ fun i _ => isHomogeneous_X ℂ (update c i (d i))
    rw [Fin.sum_const, smul_eq_mul, mul_one] at q
    have := r _ _ (((isHomogeneous_X ℂ d).mul (isHomogeneous_X_pow c j)).sub ((isHomogeneous_X ℂ c).mul q)) fun z _ => by simp only [map_sub, map_mul, map_pow, map_prod, eval_X, prod_mul_pow_eq_prod_updates (fun i => θ (π z i)), sub_self]
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X, sub_eq_zero, show ∀ i, x (update c i (d i)) = s i * θ (π z i) (d i) from
      fun i => congrFun (hs i) _, Finset.prod_mul_distrib] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
theorem exists_homogeneous_tensor_product [Fintype κ] {m : ℕ} {Q : MvPolynomial κ ℂ} {R : MvPolynomial (Fin j → κ) ℂ} (q : Q.IsHomogeneous m) (r : R.IsHomogeneous m) :
    ∃ H : MvPolynomial (Fin (j + 1) → κ) ℂ, H.IsHomogeneous m ∧
      ∀ x x', eval (fun c => x (c 0) * x' (Fin.tail c)) H = eval x Q * eval x' R := by
  obtain ⟨ι, _, c, a, h⟩ := LinearGroup.ThetaProductConstruction.binaryEquiv q
  obtain ⟨ι', _, c', a', h'⟩ := LinearGroup.ThetaProductConstruction.binaryEquiv r
  obtain ⟨H, k, e⟩ := LinearGroup.ThetaProductConstruction.exists_homogeneous_form2 (fun p : ι × ι' => c p.1 * c' p.2) fun p l => (Fin.cons (a p.1 l) (a' p.2 l) : Fin (j + 1) → κ)
  refine ⟨H, k, fun x x' => ?_⟩
  simp only [e, h, h', Fin.cons_zero, Fin.tail_cons, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib, mul_mul_mul_comm]

section
variable (e : Fin j × Fin D.n ≃ Fin E.n)
def shiftedVertexProduct {R : Type} (p : Fin j → Vec2 D.n R) : Vec2 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def PowerOfTwoConstraints : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (shiftedVertexProduct e x) *ᵥ shiftedVertexProduct e y = shiftedVertexProduct e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, shiftedVertexProduct e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = shiftedVertexProduct e fun _ => D.y₀
def signMatrix (θ : Vec2 D.n ℝ → κ → ℂ) (z : Vec2 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
theorem shifted_vertex_product_apply {R : Type} (p : Fin j → Vec2 D.n R) (i a) : shiftedVertexProduct e p (e (i, a)) = p i a := by simp [shiftedVertexProduct]
theorem exists_flatten_blocks {R : Type} (z : Vec2 E.n R) : ∃ p, z = shiftedVertexProduct e p := ⟨fun i a => z (e (i, a)), funext fun k => by simp [shiftedVertexProduct]⟩
theorem tensor_coordinates_flatten (θ : Vec2 D.n ℝ → κ → ℂ) (p) : signMatrix e θ (shiftedVertexProduct e p) = fun c => ∏ i, θ (p i) (c i) := funext fun c => by simp only [signMatrix, shifted_vertex_product_apply]
theorem PowerOfTwoConstraints.c (h : PowerOfTwoConstraints e) (k l m) : E.L.c k l m = 0 ∨ ∃ a b d, E.L.c k l m = D.L.c a b d := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective m
  have s : ∀ i a, shiftedVertexProduct e (Pi.single i (Pi.single a (1 : ℤ))) = Pi.single (e (i, a)) 1 := fun i a => funext (e.surjective.forall.2 fun p => by
    rw [shifted_vertex_product_apply]; simp only [Pi.single_apply, ite_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, ite_and, Pi.zero_apply])
  have t : ∀ {n} (L : LieLattice2 n) a b d, (ad L ℤ (Pi.single a 1) *ᵥ Pi.single d 1) b = L.c a b d := fun L a b d => by
    simp [ad, Pi.single_apply, -zsmul_eq_mul]
  have := congrFun (h.1 ℤ (Pi.single i (Pi.single a 1)) (Pi.single i'' (Pi.single d 1))) (e (i', b))
  rw [s, s, t, shifted_vertex_product_apply] at this
  by_cases o : i' = i
  · by_cases o' : i' = i''
    · exact .inr ⟨a, b, d, by rw [this, ← o, ← o', Pi.single_eq_same, Pi.single_eq_same, t]⟩
    · exact .inl (by rw [this, Pi.single_eq_of_ne o', mulVec_zero]; rfl)
  · exact .inl (by rw [this, Pi.single_eq_of_ne o, L.ad_zero, zero_mulVec]; rfl)
def degreeBlock : Fin D.n ⊕ Fin E.n ≃ Fin (j + 1) × Fin D.n where
  toFun := Sum.elim (fun a => (0, a)) fun k => ((e.symm k).1.succ, (e.symm k).2)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (e (i, p.2))) p.1
  left_inv := by rintro (a | k) <;> simp
  right_inv := by rintro ⟨i, a⟩; cases i using Fin.cases <;> simp
variable (e' : Fin (j + 1) × Fin D.n ≃ Fin E'.n)
theorem flatten_eq_append_head_tail {R : Type} (p : Fin (j + 1) → Vec2 D.n R) : shiftedVertexProduct e' p = hJT ((degreeBlock e).trans e') (p 0) (shiftedVertexProduct e (Fin.tail p)) :=
  vec_ext_of_parts ((degreeBlock e).trans e') (fun _ => by rw [concat_apply_equiv]; exact shifted_vertex_product_apply _ _ _ _) fun _ => by rw [concat_apply_equiv]; exact shifted_vertex_product_apply _ _ _ _
theorem append_flatten_eq_flatten_cons {R : Type} (x : Vec2 D.n R) (p) : hJT ((degreeBlock e).trans e') x (shiftedVertexProduct e p) = shiftedVertexProduct e' (Fin.cons x p) := (flatten_eq_append_head_tail e e' (Fin.cons x p)).symm
variable {e e'}
theorem PowerOfTwoConstraints.levelPowerOperator_prod (h : PowerOfTwoConstraints e) : LinearGroup.IsProductDatum ((degreeBlock e).trans e') ↔ PowerOfTwoConstraints e' := by
  refine ⟨fun k => ⟨fun R _ x y => ?_, fun p => ?_, ?_⟩, fun k => ⟨fun R _ x x' => toLin'.injective (LinearMap.ext fun y => ?_), fun x x' => ?_, ?_⟩⟩
  · rw [flatten_eq_append_head_tail e, flatten_eq_append_head_tail e, flatten_eq_append_head_tail e, ad_concat_mulVec k, h.1]; rfl
  · rw [flatten_eq_append_head_tail e, concat_mem_domain_iff k, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [flatten_eq_append_head_tail e, base_point_concat k, h.2.2]; rfl
  · obtain ⟨y, y', rfl⟩ := exists_concat_eq ((degreeBlock e).trans e') y
    obtain ⟨p, rfl⟩ := exists_flatten_blocks e x'
    obtain ⟨q, rfl⟩ := exists_flatten_blocks e y'
    rw [toLin'_apply, toLin'_apply, shifted_product_eq_block_diag, block_diag_mulVec_concat, baseChangePointMap_eq, append_flatten_eq_flatten_cons, append_flatten_eq_flatten_cons, k.1, flatten_eq_append_head_tail e, h.1]; rfl
  · obtain ⟨p, rfl⟩ := exists_flatten_blocks e x'
    rw [baseChangePointMap_eq, append_flatten_eq_flatten_cons, k.2.1, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [k.2.2, flatten_eq_append_head_tail e, h.2.2]; rfl
end
theorem scale2 (D : Datum2) (j : ℕ) : ∃ (E : Datum2) (e : Fin j × Fin D.n ≃ Fin E.n), PowerOfTwoConstraints e := by
  induction j with
  | zero =>
    have m : (0 : Vec2 0 ℝ) ∈ periodPoints2 ⟨Fin.elim0, (·.elim0), (·.elim0)⟩ := ⟨Subsingleton.elim _ _, by convert PosDef.one (n := Fin 0) (R := ℝ); exact Subsingleton.elim _ _⟩
    exact ⟨⟨0, _, 0, m⟩, Equiv.equivOfIsEmpty _ (Fin 0), fun _ _ _ _ => funext (·.elim0),
      fun p => ⟨fun _ => (·.elim0), fun _ => Set.mem_of_eq_of_mem (funext (·.elim0)) (mem_connectedComponentIn m)⟩, funext (·.elim0)⟩
  | succ j ih =>
    obtain ⟨E, e, h⟩ := ih
    obtain ⟨E', ε, k⟩ := posDef_succ_smul_sub_of_form_le D E
    exact ⟨E', (degreeBlock e).symm.trans ε, h.levelPowerOperator_prod.1 (by rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans])⟩

variable (ch : N.BoundedFrobeniusPrime) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {k M : ℕ} (base_ad_cube_mul_vec : 3 ∣ M)
include ch cn lv base_ad_cube_mul_vec
theorem inv2 (hHomogRep : ∀ m f, D.IsAutomorphicForm M (k * m) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous m ∧ ∀ y ∈ D.X, f y = eval (θ y) P) (j : ℕ) :
    ∀ (E : Datum2) (e : Fin j × Fin D.n ≃ Fin E.n), PowerOfTwoConstraints e → (∀ i, ∀ g ∈ D.polynomialGrowthFunctions, (fun z : Vec2 E.n ℝ => g fun a => z (e (i, a))) ∈ E.polynomialGrowthFunctions) ∧
      (∀ m f, E.IsAutomorphicForm M (k * m) f → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous m ∧ ∀ z ∈ E.X, f z = eval (signMatrix e θ z) P) ∧
      ∀ p q, shiftedVertexProduct e q ∈ orbitSet (E.level2 M) {shiftedVertexProduct e p} ↔ ∀ i, q i ∈ orbitSet (D.level2 M) {p i} := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨(·.elim0), fun m f _ => ⟨C (f 0) * X default ^ m, (isHomogeneous_X_pow _ _).C_mul _, fun z _ => by simp [signMatrix, Subsingleton.elim z 0]⟩,
      fun p q => ⟨fun _ => (·.elim0), fun _ => ⟨1, one_mem _, _, rfl, Subsingleton.elim _ _⟩⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := scale2 D j
    obtain ⟨a, b, c⟩ := ih E e h
    have h := h.levelPowerOperator_prod.2 h'
    refine ⟨fun i g m => ?_, fun m f u => ?_, fun p q => ?_⟩
    · cases i using Fin.cases with
      | zero => exact growth_pullback_left h ch m
      | succ i => simpa [degreeBlock] using growth_pullback_right h ch (a i g m)
    · obtain ⟨N, Q, R, ho, q⟩ := TranscendenceData.exists_finite_expansion D.X E.X θ (signMatrix e θ) (fun p q => f (hJT ((degreeBlock e).trans e') p q)) m m
        (fun q hq => hHomogRep _ _ (homogeneous_left_slice h ch lv base_ad_cube_mul_vec u cn hq)) fun p hp => b _ _ (homogeneous_right_slice h ch lv base_ad_cube_mul_vec u cn hp)
      choose H h1 h2 using fun i => exists_homogeneous_tensor_product (ho i).1 (ho i).2
      refine ⟨∑ i, H i, .sum _ _ _ fun i _ => h1 i, fun z o => ?_⟩
      obtain ⟨p, rfl⟩ := exists_flatten_blocks e' z
      rw [tensor_coordinates_flatten, flatten_eq_append_head_tail e] at *
      rw [show f _ = _ from q _ ((concat_mem_domain_iff h _ _).1 o).1 _ ((concat_mem_domain_iff h _ _).1 o).2, map_sum]
      simp only [← h2, tensor_coordinates_flatten, Fin.prod_univ_succ]; rfl
    · rw [flatten_eq_append_head_tail e, flatten_eq_append_head_tail e, Fin.forall_fin_succ]
      refine .trans ⟨?_, ?_⟩ (and_congr_right fun _ => c (Fin.tail p) (Fin.tail q))
      · rintro ⟨γ, g, _, rfl, o⟩
        obtain ⟨α, s, β, t, rfl⟩ := (mem_congruence_product_iff h lv base_ad_cube_mul_vec γ).1 g
        rw [action_pair_concat, concat_inj_iff] at o
        exact ⟨⟨α, s, _, rfl, o.1⟩, β, t, _, rfl, o.2⟩
      · rintro ⟨⟨α, s, _, rfl, o⟩, β, t, _, rfl, o'⟩
        exact ⟨_, (mem_congruence_product_iff h lv base_ad_cube_mul_vec _).2 ⟨α, s, β, t, rfl⟩, _, rfl, by rw [action_pair_concat, o, o']⟩
theorem approx_closure_iff_closed (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (m0 : 0 < M) {𝒯} (B : D.Base M θ 𝒯) {e : Fin j × Fin D.n ≃ Fin E.n} (h : PowerOfTwoConstraints e) (W) :
    LinearGroup.approxClosure E M W ↔ Siegel2.F.Closed2 E.X (coordForm (signMatrix e θ)) W := by
  obtain ⟨k, hKSpec, hHomogRep⟩ := B.full
  obtain ⟨a, b, c⟩ := inv2 ch cn lv base_ad_cube_mul_vec (fun m f => (hHomogRep m f).1) j E e h
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 base_ad_cube_mul_vec
    obtain ⟨T, hT, rfl⟩ := (hPrimeCase E M _ Θ 𝒮 m0 base_ad_cube_mul_vec A W).2 cl
    obtain ⟨l, -, hFullA⟩ := A.full
    have key : ∀ F ∈ T, ∃ G ∈ coordForm (signMatrix e θ), ∀ z ∈ E.X, F z = 0 ↔ G z = 0 := fun F hF => by
      obtain ⟨i, P, hP, -, rfl⟩ := hT hF
      obtain ⟨Q, q, s⟩ := b (l * i) (fun u => eval (Θ u) (P ^ k)) (by
        rw [show k * (l * i) = l * (i * k) by ring]; exact (hFullA _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩)
      exact ⟨_, ⟨_, Q, q, fun _ => trivial, rfl⟩, fun z o => by simp only [← s z o, map_pow, pow_eq_zero_iff hKSpec.ne']⟩
    choose! G hG hMemIff18 using key
    exact ⟨G '' T, by rintro _ ⟨F, a, rfl⟩; exact hG F a, Set.ext fun z => and_congr_right fun o =>
      (forall₂_congr fun F a => hMemIff18 F a z o).trans (by simp)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F o => ?_, rfl⟩, Set.Subset.antisymm ?_ (PrimeFiltrationFamily.subset_arithmetic_saturation _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT o
      exact mem_growth_of_poly_eval (s := signMatrix e θ) (fun d => EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((EntrywiseAnalyticAt.P.relMatrix E).prod_mem (t := Finset.univ) fun i _ => a i _ (B.holomorphic (d i)))
        fun _ _ => by simp [signMatrix]) P
    · rintro _ ⟨γ, g, z, ⟨o, t⟩, rfl⟩
      have o' := PrimeFiltrationFamily.arithmetic_action_mem_domain (((lv E M).1 γ).1 g).1 o
      refine ⟨o', fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      obtain ⟨p, rfl⟩ := exists_flatten_blocks e z
      obtain ⟨q, w⟩ := exists_flatten_blocks e (act2 γ (shiftedVertexProduct e p))
      rw [w] at o' ⊢
      obtain ⟨s, -, hs⟩ := proportional_prod fun i => (B.sep _ ((h.2.1 p).1 o i) _ ((h.2.1 q).1 o' i)).2
        (let ⟨δ, d, _, x, y⟩ := (c p q).1 ⟨γ, g, _, rfl, w.symm⟩ i; ⟨δ, d, x ▸ y⟩)
      have := t _ hF
      simp only [tensor_coordinates_flatten] at this ⊢
      rw [hs, TranscendenceData.toFiltration_smul2 hP, this, mul_zero]
theorem combine_domain_arithmetic_inputs (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (m0 : 0 < M) (C : D.ThetaFamilyData) {e : Fin j × Fin D.n ≃ Fin E.n} (h : PowerOfTwoConstraints e) :
    (∃ 𝒯, Siegel2.F.ImportedModel E.X (signMatrix e (C.θ M)) 𝒯) ∧ Siegel2.F.idealDefinedOver (signMatrix e (C.θ M)) Siegel2.F.AlgNumbers E.X ∧
    (∀ W, LinearGroup.approxClosure E M W ↔ Siegel2.F.Closed2 E.X (coordForm (signMatrix e (C.θ M))) W) ∧
    ∀ p q, shiftedVertexProduct e q ∈ orbitSet (E.level2 M) {shiftedVertexProduct e p} ↔ ∀ i, q i ∈ orbitSet (D.level2 M) {p i} := by
  obtain ⟨B, z⟩ := C.base M m0 base_ad_cube_mul_vec
  obtain ⟨k, -, hHomogRep⟩ := B.full
  refine ⟨exists_imported_model_tensor_power B.model (π := fun (z : Vec2 E.n ℝ) i a => z (e (i, a))) (fun z o => ?_) fun p o => ⟨_, (h.2.1 p).2 o, by simp only [shifted_vertex_product_apply]⟩,
    dq _ _ _ _ Siegel2.F.AlgNumbers ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype fun σ s x o => ?_, approx_closure_iff_closed ch cn lv base_ad_cube_mul_vec base hPrimeCase m0 B h,
    (inv2 ch cn lv base_ad_cube_mul_vec (fun m f => (hHomogRep m f).1) j E e h).2.2⟩
  · obtain ⟨p, rfl⟩ := exists_flatten_blocks e z
    simpa only [shifted_vertex_product_apply] using (h.2.1 p).1 o
  · obtain ⟨p, rfl⟩ := exists_flatten_blocks e x
    obtain ⟨a, b⟩ := C.ex M σ m0 base_ad_cube_mul_vec (s _ (mem_algebraicClosure_iff.2 z))
    choose q u m c using fun i => a _ ((h.2.1 p).1 o i)
    refine ⟨shiftedVertexProduct e q, o, (h.2.1 q).2 fun i => (b _ _ _ (m i) (c i)).2.1, ?_⟩
    simp only [tensor_coordinates_flatten, map_prod]
    exact proportional_prod (u := fun i l => σ (C.θ M (p i) l)) fun i => (b _ _ _ (m i) (c i)).2.2

end PureShimuraBounds2.U.PeriodDomainPowers
