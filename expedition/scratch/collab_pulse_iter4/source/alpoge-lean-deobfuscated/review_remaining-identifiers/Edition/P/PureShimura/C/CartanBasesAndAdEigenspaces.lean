/- Reading edition
Extracts simple Lie algebras and Cartan bases from idempotent projections onto matrix Lie
algebras and characterises adjoint eigenspaces, concluding a dichotomy for even weight
spaces of a semisimple element.
-/

import P.PureShimura.L.LieRepresentationComplexStructures

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Complex Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT PureShimura2.E.Estimates31
open LieAlgebra (IsSimple)
open SubdataAndModularForms (hMem8)
open Submodule (map comap)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤}
theorem exists_basis_of_isCartan (_ : H.IsCartanSubalgebra) : ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) := by
  classical
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) := ⟨_, inferInstance,
    (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  have g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.5, by
    rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.6, b.7.comp g g.injective, nondegenerate_of_det_ne_zero (by
      rw [det_submatrix_equiv_self]; exact b.8.det_ne_zero), fun _ => b.9 _, fun _ _ => b.10 _ _, fun _ _ => b.11 _ _,
    fun _ _ => b.12 _ _, fun _ _ d => b.13 _ _ (g.injective.ne d)⟩⟩⟩
theorem right_independent_of_basis_change (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  exists_basis_of_isCartan ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
theorem lie_lie_eq_zero_of_root_vectors {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) (s : b.A.IsSymm) {x y : 𝔤} (h : ∀ t : H, (∃ z : ℂ, ⁅t.1, x⁆ = z • x) ∧
    ∃ z : ℂ, ⁅t.1, y⁆ = z • y) (u : x ∉ H) (v : ⁅x, y⁆ ∉ H) : ⁅x, ⁅x, y⁆⁆ = 0 := by_contra fun d => by
  obtain ⟨J, _, B, w, W⟩ := exists_weightBasis b
  obtain ⟨N, hNSpec⟩ := exists_dualPairing (eligible_cartanMatrix b) s
  let P := fun (y : 𝔤) (v : Fin r → ℤ) => ∀ t : H, ⁅t.1, y⁆ = (∑ k, v k * b.baseSupp k t) • y
  have ex : ∀ y ≠ 0, ∃ j, B.repr y j ≠ 0 := fun y n => Finsupp.ne_iff.1 ((map_ne_zero_iff _ B.repr.injective).2 n)
  have p0 : ∀ y ≠ 0, (∀ t : H, ∃ z : ℂ, ⁅t.1, y⁆ = z • y) → ∃ v, P y v := fun y n k => (ex y n).elim fun j m =>
    ⟨w j, fun t => (k t).elim fun z e => W.sup2 e m ▸ e⟩
  have p1 : ∀ {y y' v v'}, P y v → P y' v' → P ⁅y, y'⁆ (v + v') := fun a a' t => by
    simp only [leibniz_lie t.1, a t, a' t, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_smul]
  have p2 : ∀ {y v}, P y v → y ≠ 0 → v ⬝ᵥ b.A *ᵥ v ≤ 2 ∧ (y ∉ H → v ⬝ᵥ b.A *ᵥ v = 2) := fun {y v} a n => by
    obtain ⟨j, m⟩ := ex y n
    by_cases z : v = 0
    · exact ⟨by simp [z], fun k => absurd (mem_of_basis_support_mem (W := H.toSubmodule) B fun j m => W.tor j ((W.wt a m).trans z)) k⟩
    · exact have := hNSpec.norm_eq_two_of_isRoot (W.wt a m ▸ W.mem_roots_map_of_eval_eq_zero j (W.wt a m ▸ z) :); ⟨this.le, fun _ => this⟩
  have n1 : x ≠ 0 := fun e => u (e ▸ zero_mem H)
  have neg_one_zpow_mul_self3 : y ≠ 0 := fun e => d (by simp [e])
  obtain ⟨p, a⟩ := p0 x n1 fun t => (h t).1
  obtain ⟨q, a'⟩ := p0 y neg_one_zpow_mul_self3 fun t => (h t).2
  have hFormAtA := (p2 a n1).2 u
  have hFormAtOtherA := (p2 a' neg_one_zpow_mul_self3).1
  have hFormAtSum := (p2 (p1 a a') fun e => v (e ▸ zero_mem H)).2 v
  have hFormAtDoubleAdd := (p2 (p1 a (p1 a a')) d).1
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at hFormAtSum hFormAtDoubleAdd
  omega
end

variable {n : ℕ} {L : LieLattice2 n} {S T T₀ : Submodule ℂ (Vec2 n ℂ)} {e ε : SquareMatrix n ℂ}
theorem hasBoundedSpanningSet.top (s : hasBoundedSpanningSet L S) : hasBoundedSpanningSet L ⊤ := ⟨fun _ _ _ _ => trivial, fun x k a _ => by
  rw [bounded_generated_field_properties, killing_eq_trace_ad_mul, show ad L ℂ x = 0 from ext_iff_mulVec.2 fun b => by
    rw [ad_mul_vec_antisymm, show _ *ᵥ x = 0 from k b trivial, neg_zero, zero_mulVec], zero_mul, trace_zero],
  s.inv.imp fun _ h => ⟨h.1, fun _ _ => trivial, h.2.2⟩⟩
theorem RestIndex.uniform_points_of_bounds (h : RestIndex L S e) (s : hasBoundedSpanningSet L S) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤)
    (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] Vec2 n ℂ) (p : Vec2 n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧
      ∀ x y, j ⁅x, y⁆ = monoElt L (j x) (j y) := by
  letI := hModLoc L ℂ
  letI := la L ℂ
  let K : LieSubalgebra ℂ (Vec2 n ℂ) := { LinearMap.eqLocus e.mulVecLin LinearMap.id with
    lie_mem' := fun {a b} (u : e *ᵥ a = a) v => h.defectIdeal a (u ▸ h.le a) b v }
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := h.ex
  refine ⟨K, _, _, inferInstance, ⟨fun I => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun b _ => ?_, fun a => scaled_C_zero_add_beta_le_C_zero_aux (h.eq_zero_of_bracket_zero_on_range s x1
    fun b u => congrArg Subtype.val (a.trivial ⟨b, u⟩ ⟨x, x1⟩))⟩, K.incl.toLinearMap, e.mulVecLin.codRestrict K.toSubmodule h.hIdem4,
    fun x => Subtype.ext x.2, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, hZMem, hZNeZero⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 d)
  obtain ⟨c, c1, c2⟩ := h.min (I.toSubmodule.map K.incl.toLinearMap) (fun a u _ ⟨c, v, w⟩ t => ⟨⁅(⟨_, h.hIdem4 a⟩ : K), c⁆,
    I.lie_mem v, (congrArg (monoElt L _) w).trans (h.act2 s (s.sub a u) t).symm⟩) z ⟨z, hZMem, rfl⟩ z.2 (fun d => hZNeZero (Subtype.ext d)) b
  exact (Subtype.ext (c2.trans b.2) : c = b) ▸ c1
variable (L S T) in
def IsCartanLike : Prop := (∀ t ∈ T, (∀ b ∈ S, monoElt L t b ∈ S) ∧ ∀ t' ∈ T, monoElt L t t' = 0) ∧ ∀ z ∈ S, (∀ t ∈ T, monoElt L t (monoElt L t z) = 0) → z ∈ T
theorem RestIndex.tor (h : RestIndex L S e) (s : hasBoundedSpanningSet L S) (c : IsCartanLike L S T) : ∀ t ∈ T, e *ᵥ t ∈ T := fun t u => c.2 _ (h.le t) fun a v => by
  rw [← h.mul_eq_smul_one_of_reverse s (c.1 a v).1, (c.1 a v).2 t u, mulVec_zero, monoElt, mulVec_zero]
theorem RestIndex.right_independent_of_basis_change (h : RestIndex L S e) (s : hasBoundedSpanningSet L S) (c : IsCartanLike L S T) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤)
    (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] Vec2 n ℂ) (p : Vec2 n ℂ →ₗ[ℂ] 𝔤) (H : LieSubalgebra ℂ 𝔤) (r : ℕ)
    (_ : LieAlgebra.Basis (Fin r) H), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧ (∀ x, e *ᵥ j x = j x) ∧
      (∀ x, x ∈ H ↔ j x ∈ T) ∧ ∀ a, (∀ b ∈ S, monoElt L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = monoElt L a (j y) := by
  obtain ⟨𝔤, _, _, _, _, j, p, hFirstCond, hSum8, hStep53⟩ := h.uniform_points_of_bounds s
  have hFixed53 : ∀ x, e *ᵥ j x = j x := fun x => by rw [← hSum8, hFirstCond]
  have hBracket4 : ∀ a, (∀ b ∈ S, monoElt L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = monoElt L a (j y) := fun a u y => by rw [hStep53, hSum8, ← h.act2 s u (hFixed53 y)]
  have hCommute21 : ∀ x y, j x ∈ T → j y ∈ T → ⁅x, y⁆ = 0 := fun x y u v => by rw [← hFirstCond ⁅x, y⁆, hStep53, (c.1 _ u).2 _ v, map_zero]
  obtain ⟨r, ⟨b⟩⟩ := R.right_independent_of_basis_change (H := ⟨T.comap j, fun u v => Set.mem_of_eq_of_mem (hCommute21 _ _ u v) (zero_mem (T.comap j))⟩)
    (fun x u y v => hCommute21 x y u v) fun y k => c.2 _ (hFixed53 y ▸ h.le _) fun t u => by
      rw [← hBracket4 t (c.1 t u).1, ← hBracket4 t (c.1 t u).1, k _ (show j (p t) ∈ T from hSum8 t ▸ h.tor s c t u), map_zero]
  exact ⟨𝔤, _, _, ‹_›, ‹_›, j, p, _, r, b, hFirstCond, hSum8, hFixed53, fun _ => Iff.rfl, hBracket4⟩
variable (L) in
abbrev adEigenspace (a : Vec2 n ℂ) (z : ℂ) := Module.End.eigenspace (ad L ℂ a).mulVecLin z
variable (L e) in
abbrev rangeCentralizer := ⨅ a ∈ LinearMap.range e.mulVecLin, LinearMap.ker (ad L ℂ a).mulVecLin
theorem mem_ad_eigenspace_iff {a y : Vec2 n ℂ} {z : ℂ} : y ∈ adEigenspace L a z ↔ monoElt L a y = z • y := Module.End.mem_eigenspace_iff

theorem even_weight_space_dichotomy (ty : ClassificationStatement) (hFinMod : Lie.DefiningMatrixHeightBound) (s : hasBoundedSpanningSet L S) (h : RestIndex L S e) (h₀ : RestIndex L ⊤ ε) (hIdem4 : ε * e = e) (c : IsCartanLike L ⊤ T) (c₀ : IsCartanLike L S T₀)
    (l : T₀ ≤ T) {m : (ℂ ≃+* ℂ) → Vec2 n ℂ} (m1 : ∀ σ, m σ ∈ T₀ ∧ ∀ y, monoElt L (m σ) (monoElt L (m σ) (monoElt L (m σ) y)) = monoElt L (m σ) y)
    (add7 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ), (∀ a, R (e *ᵥ a) = R a) →
      (∀ a, (∀ b ∈ S, monoElt L a b ∈ S) → ∀ b, R (monoElt L a b) = R a * R b - R b * R a) →
      (∀ σ, ∃ X, X * X = -1 ∧ ∀ b, X * R b - R b * X = (2 * I) • R (monoElt L (m σ) b)) → R = 0) :
    (∀ y, (∀ t ∈ T₀, e *ᵥ t = t → monoElt L t y = 0) → y ∈ LinearMap.range e.mulVecLin ⊔ rangeCentralizer L e) ∧
    4 ≤ finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ T₀) ∧ ∃ σ ν, (∀ a b c, ε *ᵥ a = a → (∀ s ∈ T, (∃ z, a ∈ adEigenspace L s z) ∧
      ∃ z, b ∈ adEigenspace L s z) → a ∉ T → c = monoElt L a b → c ∉ T → monoElt L a c = 0) ∧ ν ∈ T ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, adEigenspace L ν i = ⊤ ∧
      finrank ℂ ↥(rangeCentralizer L e ⊓ adEigenspace L (ε *ᵥ m σ) 1) < finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ adEigenspace L (ε *ᵥ m σ) 1) ∧
      ((ε *ᵥ m σ ∈ LinearMap.range e.mulVecLin ∧ ⨆ i : ℤ, adEigenspace L ν (2 * i) = LinearMap.range e.mulVecLin ⊔ rangeCentralizer L e) ∨
        ((adEigenspace L ν 0).map ε.mulVecLin = LinearMap.range e.mulVecLin ⊔ T.map ε.mulVecLin ∧ finrank ℂ (T.map ε.mulVecLin) ≤ 7)) := by
  obtain ⟨𝔤, _, _, _, _, j, p, H, r, b, hFirstCond, hSum8, hStep53, hFixed53, hBracket4⟩ := h₀.right_independent_of_basis_change s.top c
  obtain ⟨𝔰, _, _, _, _, i, q, H', r', b', hISpec, hQSpec, hBasisRelation, hMapRelation, hBracketRelation⟩ := h.right_independent_of_basis_change s c₀
  replace hBracket4 := fun a => hBracket4 a fun _ _ => trivial
  have hJInjective : Function.Injective j := Function.LeftInverse.injective hFirstCond
  have ii : Function.Injective i := Function.LeftInverse.injective hISpec
  have hCommute21 : ∀ x y, monoElt L (j x) y = j ⁅x, p y⁆ := fun x y => by rw [← lie_skew, map_neg, hBracket4, monoElt, ad_mul_vec_antisymm]
  have hQBracket : ∀ a, (∀ b ∈ S, monoElt L a b ∈ S) → ∀ y, q (monoElt L a y) = ⁅q a, q y⁆ := fun a u y => ii (by rw [hBracketRelation a u, hQSpec, hQSpec, h.mul_eq_smul_one_of_reverse s u])
  have hJPOnRangeI : ∀ z, j (p (i z)) = i z := fun z => by rw [hSum8, ← hBasisRelation, mulVec_mulVec, hIdem4]
  obtain ⟨f, f1⟩ : ∃ f : 𝔰 →ₗ⁅ℂ⁆ 𝔤, ∀ z, j (f z) = i z := ⟨⟨p.comp i, fun {x y} => hJInjective (show j (p (i _)) = j ⁅p (i x), p (i y)⁆ by
    rw [hJPOnRangeI, hBracket4, hJPOnRangeI, ← hBracketRelation _ (s.sub _ (hBasisRelation x ▸ h.le _)), hISpec])⟩, hJPOnRangeI⟩
  have hFInjective : Function.Injective f := fun x y u => ii (by rw [← f1, u, f1])
  have ac : ∀ σ, IntertwinesBracket f (p (m σ)) (⟨q (m σ), (hMapRelation _).2 (hQSpec _ ▸ h.tor s c₀ _ (m1 σ).1)⟩ : H') := fun σ y =>
    hJInjective (by rw [hBracket4, f1, f1, hBracketRelation _ (c₀.1 _ (m1 σ).1).1])
  have hAdCubeEqSelf : ∀ σ, LieAlgebra.ad ℂ 𝔤 (p (m σ)) ^ 3 = LieAlgebra.ad ℂ 𝔤 (p (m σ)) := fun σ => LinearMap.ext fun y =>
    hJInjective (show j ⁅_, ⁅_, ⁅_, y⁆⁆⁆ = j ⁅_, y⁆ by simp only [hBracket4, (m1 σ).2])
  have hSubmoduleEqComap : rangeCentralizer L e = (lieCentralizer f).comap p := Submodule.ext fun y => by
    simp only [lieCentralizer, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, ← map_eq_zero_iff j hJInjective,
      ← hCommute21, f1]
    exact ⟨fun k z => k _ ⟨_, hBasisRelation z⟩, fun k _ ⟨a, u⟩ => ((hQSpec a).trans u) ▸ k (q a)⟩
  have hMulVecRangeEqMap : LinearMap.range e.mulVecLin = f.range.toSubmodule.map j := le_antisymm (fun _ ⟨a, u⟩ =>
    ⟨_, ⟨q a, rfl⟩, (f1 _).trans ((hQSpec a).trans u)⟩) fun _ ⟨_, ⟨z, u⟩, v⟩ => ⟨i z, (hBasisRelation z).trans ((f1 z).symm.trans ((congrArg j u).trans v))⟩
  have hMapSupComap : ∀ A B : Submodule ℂ 𝔤, A.map j ⊔ B.comap p = (A ⊔ B).comap p := fun A B => le_antisymm (sup_le (fun _ ⟨a, u, v⟩ =>
    v ▸ Submodule.mem_comap.2 ((hFirstCond a).symm ▸ Submodule.mem_sup_left u)) (Submodule.comap_mono le_sup_right)) fun y u => by
      obtain ⟨a, v, d, w, t⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 u)
      exact Submodule.mem_sup.2 ⟨_, ⟨a, v, rfl⟩, y - j a, Submodule.mem_comap.2 (by
        rwa [map_sub, hFirstCond, ← t, add_sub_cancel_left]), add_sub_cancel _ _⟩
  have hEigenspaceMapBounds : ∀ x z, (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).map j ≤ adEigenspace L (j x) z ∧
      adEigenspace L (j x) z ≤ (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).comap p := fun x z =>
    ⟨fun _ ⟨y, u, v⟩ => v ▸ mem_ad_eigenspace_iff.2 (by rw [hCommute21, hFirstCond, ← map_smul]; exact congrArg j (Module.End.mem_eigenspace_iff.1 u)),
      fun y u => Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← mem_ad_eigenspace_iff.1 u, hCommute21, hFirstCond]; rfl)⟩
  have hISupEigenspaces : ∀ x, ⨆ k : ℤ, adEigenspace L (j x) k = (Lie.adIntEigenspaceSum x).comap p := fun x => le_antisymm
    (iSup_le fun k => (hEigenspaceMapBounds x k).2.trans (Submodule.comap_mono (le_iSup (fun k : ℤ => Module.End.eigenspace _ (k : ℂ)) k))) (by
      rw [← sup_bot_eq (Lie.adIntEigenspaceSum x), ← hMapSupComap, Lie.adIntEigenspaceSum, Submodule.map_iSup]
      exact sup_le (iSup_mono fun k => (hEigenspaceMapBounds x k).1) (le_iSup_of_le 0 fun y (u : p y = 0) => mem_ad_eigenspace_iff.2 (by simp [hCommute21, u])))
  have hEigenspaceOneEqMap : ∀ x, adEigenspace L (j x) 1 = (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1).map j := fun x => le_antisymm (fun y u =>
    ⟨_, (hEigenspaceMapBounds x 1).2 u, by rw [← one_smul ℂ y, ← mem_ad_eigenspace_iff.1 u, hCommute21, hFirstCond]⟩) (hEigenspaceMapBounds x 1).1
  have hComapInfMap : ∀ A B : Submodule ℂ 𝔤, A.comap p ⊓ B.map j = (A ⊓ B).map j := fun A B => Submodule.ext fun y =>
    ⟨fun ⟨u, z, v, w⟩ => ⟨z, ⟨hFirstCond z ▸ w ▸ Submodule.mem_comap.1 u, v⟩, w⟩, fun ⟨z, v, w⟩ =>
      ⟨w ▸ Submodule.mem_comap.2 ((hFirstCond z).symm ▸ v.1), z, v.2, w⟩⟩
  have hFinrankMapJ : ∀ A : Submodule ℂ 𝔤, finrank ℂ (A.map j) = finrank ℂ A := fun A => (Submodule.equivMapOfInjective j hJInjective A).finrank_eq.symm
  have hMapTEqMapH : T.map ε.mulVecLin = H.toSubmodule.map j := le_antisymm (fun _ ⟨t, u, v⟩ => ⟨p t, (hFixed53 _).2 (hSum8 t ▸ h₀.tor s.top c t u),
    (hSum8 t).trans v⟩) fun _ ⟨x, u, v⟩ => ⟨j x, (hFixed53 x).1 u, (hStep53 x).trans v⟩
  have n1 : ∃ x ∈ Set.range fun σ => p (m σ), x ∉ lieCentralizer f := by
    by_contra! k
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := h.ex
    have := LinearMap.congr_fun (add7 _ ((adLinear L ℂ).comp e.mulVecLin) (fun a => congrArg (ad L ℂ) (h.hIdem4 a)) (fun a u y =>
      (congrArg (ad L ℂ) (h.hom s u y)).trans (ad_bracket_eq_commutator _ _)) fun σ => ⟨I • 1, by simp [smul_smul], fun y => by
        rw [LinearMap.comp_apply _ _ (monoElt L _ _), mulVecLin_apply, h.mul_eq_smul_one_of_reverse s (c₀.1 _ (m1 σ).1).1, ← hQSpec, ← f1, ← hBracket4,
          LT.mem_centralizer_iff2.1 (k _ ⟨σ, rfl⟩)]
        simp⟩) x
    exact scaled_C_zero_add_beta_le_C_zero_aux (h.eq_zero_of_bracket_zero_on_range s x1 fun y _ => by rw [monoElt, ad_mul_vec_antisymm, ← x1, show ad L ℂ (e *ᵥ x) = 0 from this, zero_mulVec, neg_zero])
  have neg_one_zpow_mul_self3 : ¬ Lie.Ab b'.A (extensionCandidates (fun i => f (b'.e i)) (Set.range fun σ => p (m σ))) := fun a => by
    obtain ⟨t, ρ, hNe, r1, r2⟩ := exists_rep_with_complex_structure hFinMod b' a
    refine hNe (LinearMap.ext fun z => hISpec z ▸ LinearMap.congr_fun (add7 t (ρ.comp q) (fun a => congrArg ρ (by rw [← hQSpec, hISpec]))
      (fun a u y => (congrArg ρ (hQBracket a u y)).trans (r1 _ _)) fun σ => ?_) (i z))
    obtain ⟨μ, v, -⟩ := (ac σ).min (b' := b') hFInjective (hAdCubeEqSelf σ)
    exact (r2 _ μ ⟨_, ⟨σ, rfl⟩, fun k => ((ac σ).hEq6 k).1.trans (by rw [v, Int.cast_smul_eq_zsmul])⟩ v).imp fun X k =>
      ⟨k.1, fun y => (k.2 _).trans (congrArg (fun z => (2 * I) • ρ z) (hQBracket _ (c₀.1 _ (m1 σ).1).1 y).symm)⟩
  obtain ⟨t1, t2, -, hPairRelation, _, ⟨σ, rfl⟩, ν, hNuSpec, hNuRelation, hNuCondition, hConclusion⟩ := ty 𝔤 H r b 𝔰 H' r' b' f _
    (fun z => n1.elim fun x u => u.2 (LT.mem_centralizer_iff2.2 fun y => by simp [z]))
    (fun _ ⟨z, u, v⟩ => (hFixed53 _).2 (((congrArg j v).symm.trans (f1 z)) ▸ l ((hMapRelation z).1 u))) (Set.forall_mem_range.2 fun σ =>
      ⟨(hFixed53 _).2 (hSum8 _ ▸ h₀.tor s.top c _ (l (m1 σ).1)), hAdCubeEqSelf σ, (LieSubalgebra.mem_normalizer_iff _ _).2 fun _ ⟨z, u⟩ =>
        ⟨_, (ac σ z).symm.trans (congrArg _ u)⟩⟩) n1 neg_one_zpow_mul_self3
  refine ⟨fun y k => ?_, t2.trans ((Submodule.equivMapOfInjective i ii H'.toSubmodule).finrank_eq.trans_le (Submodule.finrank_mono
    fun _ ⟨z, u, v⟩ => v ▸ ⟨⟨_, hBasisRelation z⟩, (hMapRelation z).1 u⟩)), σ, j ν, fun a y d u v w e' w' => ?_, (hFixed53 ν).1 hNuSpec, hStep53 ν, ?_, ?_,
    hConclusion.imp (fun t => ⟨hMulVecRangeEqMap.ge ⟨_, t.1, hSum8 _⟩, ?_⟩) fun t => ⟨?_, hMapTEqMapH ▸ (hFinrankMapJ _).trans_le t.2⟩⟩
  · rw [hSubmoduleEqComap, hMulVecRangeEqMap, hMapSupComap]
    exact hPairRelation _ fun x u => hJInjective (by rw [← hCommute21, f1, k _ ((hMapRelation x).1 u) (hBasisRelation x), map_zero])
  · obtain ⟨a, rfl⟩ : ∃ x, j x = a := ⟨p a, (hSum8 a).trans u⟩
    rw [hCommute21] at e'
    subst e'
    rw [hCommute21, hFirstCond, lie_lie_eq_zero_of_root_vectors b t1 (fun t => (v _ ((hFixed53 _).1 t.2)).imp (Exists.imp fun z k => hFirstCond a ▸ Module.End.mem_eigenspace_iff.1
      ((hEigenspaceMapBounds _ z).2 k)) (Exists.imp fun z k => Module.End.mem_eigenspace_iff.1 ((hEigenspaceMapBounds _ z).2 k))) (mt (hFixed53 _).1 w) (mt (hFixed53 _).1 w'),
      map_zero]
  · rw [hISupEigenspaces, hNuRelation, Submodule.comap_top]
  · rwa [← hSum8, hEigenspaceOneEqMap, hSubmoduleEqComap, hMulVecRangeEqMap, hComapInfMap, ← Submodule.map_inf _ hJInjective, hFinrankMapJ, hFinrankMapJ]
  · rw [hSubmoduleEqComap, hMulVecRangeEqMap, hMapSupComap, ← t.2, ← hISupEigenspaces]
    refine iSup_congr fun k => Submodule.ext fun y => ?_
    rw [mem_ad_eigenspace_iff, mem_ad_eigenspace_iff, map_smul, monoElt, monoElt, ad_smul, smul_mulVec, inv_smul_eq_iff₀ two_ne_zero, smul_smul]
  · rw [hMulVecRangeEqMap, hMapTEqMapH, ← Submodule.map_sup, ← t.1, ← Module.End.eigenspace_zero]
    exact le_antisymm (fun _ ⟨y, u, v⟩ => ⟨_, (hEigenspaceMapBounds ν 0).2 u, (hSum8 y).trans v⟩) fun _ ⟨y, u, v⟩ =>
      ⟨_, (hEigenspaceMapBounds ν 0).1 ⟨y, u, rfl⟩, (hStep53 y).trans v⟩

end PureShimura2.GeometricPointStabilizers.R
