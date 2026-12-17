/- Reading edition
Describes subspaces of a product datum given as graphs of rational linear maps, separating
real vectors by rational functionals and characterizing when the graph satisfies the
subspace condition at a concatenated point.
-/

import P.PureShimura.P.ProductDatumBlockConstructions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.isChartPlace
open Matrix PureShimura2.L
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {U : RationalSubspace D.n} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {G : RationalSubspace E.n}

theorem rat_dual_comp_concat (φ : ℝ →ₗ[ℚ] ℚ) (a : Vec2 D.n ℝ) (b : Vec2 D'.n ℝ) : φ ∘ hJT e a b = hJT e (φ ∘ a) (φ ∘ b) := map_concat_comp a b φ
theorem eq_of_rat_dual_comp_eq {n : ℕ} {a b : Vec2 n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub]; exact sub_eq_zero.2 (congrFun (h φ) i))
variable (e α) in
def graphEmbedding : Vec2 D.n ℚ →ₗ[ℚ] Vec2 E.n ℚ := (concatLinear ℚ e).comp (LinearMap.id.prod α.mulVecLin)
theorem mem_graph_iff2 (g : IsMatrixGraph e U α G) {a : Vec2 D.n ℚ} {b : Vec2 D'.n ℚ} : hJT e a b ∈ G ↔ a ∈ U ∧ b = α *ᵥ a :=
  (g _).trans ⟨fun ⟨x, c, q⟩ => by
    obtain ⟨rfl, rfl⟩ := (concat_inj_iff a x b (α *ᵥ x)).1 q
    exact ⟨c, rfl⟩, fun ⟨c, q⟩ => ⟨a, c, by rw [q]; rfl⟩⟩
theorem mem_span_graph_iff (g : IsMatrixGraph e U α G) {a : Vec2 D.n ℝ} {b : Vec2 D'.n ℝ} : hJT e a b ∈ project2 G ↔ a ∈ project2 U ∧ b = realMatrix α *ᵥ a := by
  simp only [L.mem_real_span_iff_rho_add_central, rat_dual_comp_concat, mem_graph_iff2 g, forall_and, ← functional_comp_realMatrix_mulVec]
  exact and_congr_right fun _ => ⟨eq_of_rat_dual_comp_eq, fun q _ => by rw [q]⟩
theorem concat_mem_pp_iff (h : IsProductDatum e) {y a : Vec2 D.n ℝ} {y₁ b : Vec2 D'.n ℝ} : hJT e a b ∈ E.pp (hJT e y y₁) ↔ a ∈ D.pp y ∧ b ∈ D'.pp y₁ := by
  constructor
  · rintro ⟨z, q⟩
    obtain ⟨u, v, rfl⟩ := exists_concat_eq e z
    rw [mulVecLin_apply, ad_concat_mulVec h, concat_inj_iff] at q
    exact ⟨⟨u, q.1⟩, v, q.2⟩
  · rintro ⟨⟨u, rfl⟩, v, rfl⟩
    exact ⟨hJT e u v, ad_concat_mulVec h _ _ _ _⟩
theorem product_condition_graph_iff (h : IsProductDatum e) (g : IsMatrixGraph e U α G) {y : Vec2 D.n ℝ} {y₁ : Vec2 D'.n ℝ} : E.TorsionMatrixCompatibility G (hJT e y y₁) ↔ D.TorsionMatrixCompatibility U y ∧ y₁ ∈ D'.X ∧
    ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
      ad D'.L ℝ y₁ *ᵥ countable_algebraicClosure_rat (α *ᵥ x) = realMatrix α *ᵥ (ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x) := by
  constructor
  · rintro ⟨a, b, c⟩
    have b' := fun x (u : x ∈ U) x' (u' : x' ∈ U) =>
      (mem_graph_iff2 g).1 (ad_concat_mulVec h x x' _ _ ▸ b _ ((mem_graph_iff2 g).2 ⟨u, rfl⟩) _ ((mem_graph_iff2 g).2 ⟨u', rfl⟩))
    have c' : ∀ x ∈ U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x ∈ project2 U ∧ ad D'.L ℝ y₁ *ᵥ countable_algebraicClosure_rat (α *ᵥ x) = realMatrix α *ᵥ (ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x) := fun x u => by
      have := c _ ((mem_graph_iff2 g).2 ⟨u, rfl⟩)
      rwa [cast_concat, ad_concat_mulVec h, mem_span_graph_iff g] at this
    exact ⟨⟨((concat_mem_domain_iff h _ _).1 a).1, fun x u x' u' => (b' x u x' u').1, fun x u => (c' x u).1⟩, ((concat_mem_domain_iff h _ _).1 a).2,
      fun x u => ⟨fun x' u' => (b' x u x' u').2.symm, (c' x u).2⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨(concat_mem_domain_iff h _ _).2 ⟨a.1, b⟩, fun z u z' u' => ?_, fun z u => ?_⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      obtain ⟨x', v', rfl⟩ := (g z').1 u'
      rw [baseChangePointMap_eq, baseChangePointMap_eq, ad_concat_mulVec h, mem_graph_iff2 g]
      exact ⟨a.2.1 x v x' v', ((c x v).1 x' v').symm⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      rw [baseChangePointMap_eq, cast_concat, ad_concat_mulVec h, mem_span_graph_iff g]
      exact ⟨a.2.2 x v, (c x v).2⟩

theorem productCompatibility_holds : ProductCompatibility3 := by
  intro D D' E e h
  have hMapRel : ∀ U α, IsMatrixGraph e U α (U.map (graphEmbedding e α)) := fun U α z => ⟨fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩, fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩⟩
  let p : Vec2 E.n ℚ →ₗ[ℚ] Vec2 D.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inl i)
  let p' : Vec2 E.n ℚ →ₗ[ℚ] Vec2 D'.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inr i)
  have hp : ∀ a b, p (hJT e a b) = a := concat_left_part
  have hp' : ∀ a b, p' (hJT e a b) = b := concat_right_part
  refine ⟨fun U α => ⟨_, hMapRel U α⟩, fun G z => ?_, fun U α G g => ⟨?_, fun _ _ => mem_span_graph_iff g, fun y y₁ => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (p.comp G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨w, a⟩ q => by
      obtain ⟨u, v, rfl⟩ := exists_concat_eq e w
      obtain rfl : u = 0 := (hp u v).symm.trans q
      obtain rfl : v = 0 := z v a
      exact Subtype.ext concat_zero)
    have k : ∀ u v, hJT e u v ∈ G → LinearMap.toMatrix' (p'.comp (G.subtype.comp s)) *ᵥ u = v := fun u v a => by
      have := congrArg (fun w : G => p' w.1) (LinearMap.congr_fun hs ⟨_, a⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, hp', LinearMap.id_apply] at this
      rw [← toLin'_apply, toLin'_toMatrix']
      exact this
    refine ⟨G.map p, LinearMap.toMatrix' (p'.comp (G.subtype.comp s)), fun w => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨u, v, rfl⟩ := exists_concat_eq e w
      exact ⟨u, ⟨_, a, hp u v⟩, by rw [k u v a]; rfl⟩
    · rintro ⟨_, ⟨w', a, rfl⟩, rfl⟩
      obtain ⟨u, v, rfl⟩ := exists_concat_eq e w'
      rwa [hp, k u v a]
  · obtain rfl : G = U.map (graphEmbedding e α) := Submodule.ext fun z => (g z).trans (hMapRel U α z).symm
    exact (Submodule.equivMapOfInjective _ (fun a b q => ((concat_inj_iff _ _ _ _).1 q).1) U).finrank_eq.symm
  rw [baseChangePointMap_eq]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, b⟩ := (product_condition_graph_iff h g).1 t.1
    refine ⟨⟨a, fun V s l x u => ?_⟩, b⟩
    refine hp x (α *ᵥ x) ▸ t.2 (V.comap p) (fun z c z' c' => ?_) (fun z c => ?_) ((mem_graph_iff2 g).2 ⟨u, rfl⟩)
    · obtain ⟨v, w, rfl⟩ := exists_concat_eq e z
      obtain ⟨v', w', rfl⟩ := exists_concat_eq e z'
      rw [Submodule.mem_comap, hp] at c c'
      rw [ad_concat_mulVec h, Submodule.mem_comap, hp]
      exact s v c v' c'
    · obtain ⟨v, w, rfl⟩ := exists_concat_eq e z
      refine L.mem_real_span_iff_rho_add_central.2 fun φ => ?_
      rw [rat_dual_comp_concat, Submodule.mem_comap, hp]
      exact L.mem_real_span_iff_rho_add_central.1 (l ⟨((mem_span_graph_iff g).1 c.1).1, ((concat_mem_pp_iff h).1 c.2).1⟩) φ
  · have hPart := (product_condition_graph_iff h g).2 ⟨t.1.1, t.2⟩
    refine ⟨hPart, fun V s l z u => ?_⟩
    obtain ⟨x, v, rfl⟩ := (g z).1 u
    refine (t.1.2 (U ⊓ V.comap (graphEmbedding e α)) (fun a c a' c' => ⟨t.1.1.2.1 a c.1 a' c'.1, ?_⟩) (fun a c => ?_) v).2
    · have := s _ c.2 _ c'.2
      change ad E.L ℚ (hJT e a (α *ᵥ a)) *ᵥ hJT e a' (α *ᵥ a') ∈ V at this
      rwa [ad_concat_mulVec h, ← (t.2.2 a c.1).1 a' c'.1] at this
    · have k : ∀ b ∈ project2 U, ad D'.L ℝ y₁ *ᵥ (realMatrix α *ᵥ b) = realMatrix α *ᵥ (ad D.L ℝ y *ᵥ b) := fun b d => by
        have := PrimeFiltrationFamily.ad_mulVec_mem_real_span hPart ((mem_span_graph_iff g).2 ⟨d, rfl⟩)
        rw [ad_concat_mulVec h, mem_span_graph_iff g] at this
        exact this.2
      have m : hJT e a (realMatrix α *ᵥ a) ∈ project2 V := l ⟨(mem_span_graph_iff g).2 ⟨c.1, rfl⟩, (concat_mem_pp_iff h).2 ⟨c.2, -(realMatrix α *ᵥ (ad D.L ℝ y *ᵥ a)), by
        rw [mulVecLin_apply, mulVec_neg, k _ (PrimeFiltrationFamily.ad_mulVec_mem_real_span t.1.1 c.1), ad_sq_on_pp_eq_neg t.1.1.1 c.2, mulVec_neg, neg_neg]⟩⟩
      refine L.mem_real_span_iff_rho_add_central.2 fun φ => ⟨L.mem_real_span_iff_rho_add_central.1 c.1 φ, ?_⟩
      have := L.mem_real_span_iff_rho_add_central.1 m φ
      rwa [rat_dual_comp_concat, functional_comp_realMatrix_mulVec] at this

end PureShimura2.LinearGroup.isChartPlace
