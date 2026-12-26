/- Reading edition
Proves that Galois transport of Witt families respects equivalence, closeness, chart
points, left and right multiplication and composition, and assembles Galois conjugation
properties from these.
-/

import P.PureShimura.G.GaloisTransportOfPeriodCoordinates
import P.PureShimura.I.IsogenyCollisionStatements
import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex SubFamily inSomeLocalChart GaussianRayAgreement)
section
variable {n l m : ℕ} {H : Transfer4.WeightedLieData n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
theorem map_mem_G3 {Λ : FiniteGrowthAlgebra.AuxVar2 l} (h2 : IsUnit (2 : A)) (φ : A →+* B) {g : SquareMatrix n A} (h : g ∈ FiniteGrowthAlgebra.G H Λ ⊤) : g.map φ ∈ FiniteGrowthAlgebra.G H Λ ⊤ :=
  (sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν u _ _ => Submonoid.mem_comap.2 ((FiniteGrowthAlgebra.mapMatrix_tensorPow φ ν u).symm ▸ FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T ν trivial trivial)))
    (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i a b x _ => Submonoid.mem_comap.2 ((FiniteGrowthAlgebra.mapMatrix_root φ h2 i x).symm ▸ FiniteGrowthAlgebra.rootElt_mem_G a b trivial)) :
      FiniteGrowthAlgebra.G H Λ ⊤ ≤ (FiniteGrowthAlgebra.G H Λ ⊤).comap φ.mapMatrix) h
theorem primrecBoundedIndex_map {a : LocalAlgebraicChart n m R} (f : A →+* B) {π : A} {x x' : R →+* A} {Y} (h : IsPrimrecBoundedIndex H a (Ideal.span {π}) x x' Y) :
    IsPrimrecBoundedIndex H a (Ideal.span {f π}) (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨u, q, v, w⟩ := h
  have l : Ideal.span {π} ≤ (Ideal.span {f π}).comap f := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun g => by simpa only [Ideal.mem_comap, map_sub, RingHom.comp_apply] using l (u g), f ∘ q, fun J => by
    simpa only [map_nsmul, map_prod, map_pow, map_sub, RingHom.comp_apply, Function.comp_apply] using congrArg f (v J), fun k => (w k).mono fun N t i j => ?_⟩
  simpa only [Ideal.mem_comap, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, RingHom.comp_apply, Function.comp_apply] using
    ((Ideal.pow_right_mono l k).trans (Ideal.le_comap_pow f k)) (t i j)
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q P' Q' : CoordinateFamily e} {y y' : Vec2 D.n ℝ}
  {a u η : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {c : GaussianRayAgreement e.w C e.s 3} {h : SquareMatrix e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (P P' τ τ') in
def TransportedAlongFrobenius : Prop := ∃ c ∈ e.𝒜 3, ∃ x y a E y' u E', ∃ h : SquareMatrix e.s.N ℂ, Eq P ⟨y, a, h * E⟩ ∧ a ∈ LinearGroup D p ∧ c.On2 x y E ∧ IsTaggedLimit C y y' u τ ∧
  c.On2 (τ'.comp x) y' E' ∧ Eq ⟨y', u * a, h.map τ * E'⟩ P'
theorem trans_eq2 (s : HasBoundedDuplicationModel τ P P') (t : Eq P' Q') : HasBoundedDuplicationModel τ P Q' :=
  let ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s; ⟨c, x, x', h, u, eq_of_heightBound v t, w, y', k, k', E, m, l, eq_trans r t⟩
theorem chartPoint_left_mul {x} (u : FieldInequalityAt P c x h) (g) : FieldInequalityAt (P.survives g) c x (g.map e.K.subtype * h) :=
  let ⟨_, _, _, w, k, o⟩ := chartPoint_exists_witness u; heightBound_of_chart u.1 (by rw [Matrix.mul_assoc]; exact eq_left_mul w g) k o
theorem transport_left_mul (s : HasBoundedDuplicationModel τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (g) : HasBoundedDuplicationModel τ (P.survives g) (P'.survives (g.map ψ)) := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  refine ⟨c, x, x', _, chartPoint_left_mul u g, ?_, w, y', k, k', _, m, l, eq_left_mul r _⟩
  rw [Matrix.map_mul, show (g.map e.K.subtype).map τ = (g.map ψ).map e.K.subtype from Matrix.ext fun i j => (co _).symm]
  exact chartPoint_left_mul v _
variable (h3 : 3 < p) (fn : GaloisTransportOfHomomorphisms) (G : TaggedIndex e τ τ')
include h3 fn G
theorem related_of_transport_pair (s : HasBoundedDuplicationModel τ P P') (t : HeckeRelated P.y P.a y a) (m : IsTaggedLimit C y y' u τ) : HeckeRelated P'.y P'.a y' (u * a) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, k, l, r⟩ := s; (related_of_eq r).symm.trans (related_of_transport h3 fn t (G.relation_of_limit h3 k l) m)
theorem eq_of_transport_consistent (s : TransportedAlongFrobenius P P' τ τ') (s' : TransportedAlongFrobenius Q Q' τ τ') (t : Eq P Q) : Eq P' Q' := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, -, o, r, o', v⟩ := s
  obtain ⟨c₁, m₁, x₁, y₁, a₁, E₁, hE, u₁, E₁', h₁, w₁, -, o₁, r₁, hO, v₁⟩ := s'
  obtain ⟨d, cd, α, hk, (rfl : y₁ = translateWitt α y), (rfl : a₁ = auxWidth p α * a), f⟩ := eq_trans (eq_symm w) (eq_trans t w₁)
  obtain ⟨k, -, -, j⟩ := translationBound_of_isogeny h3 m m₁ cd hk o o₁
  obtain rfl : h = h₁ * k.map e.w.V.subtype :=
    left_cancel_of_onChart o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [j, Matrix.mul_assoc])))
  obtain ⟨β, hk', rfl, q⟩ := exists_isogeny_of_transport h3 fn hk r r₁
  refine eq_trans (eq_symm v) (eq_trans ⟨d, cd, β, hk', rfl, ?_, ?_⟩ v₁)
  · change u₁ * _ = _ * (u * a)
    rw [← mul_assoc, ← q, mul_assoc]
  · change _ * E₁' * _ = _ * E'
    rw [Matrix.mul_assoc, G.sg c m c₁ m₁ d α β x x₁ y y' u u₁ E E₁ E' E₁' _ hk o o₁ r r₁ q o' hO j, Matrix.map_mul, Matrix.mul_assoc]
theorem consistent_of_transport (s : HasBoundedDuplicationModel τ P P') : TransportedAlongFrobenius P P' τ τ' := by
  obtain ⟨c, x, x', h, u, v, w, -⟩ := id s
  obtain rfl : x' = τ'.comp x := RingHom.ext fun f => Subtype.ext ((w f).trans (G.co _).symm)
  obtain ⟨y, a, E, t, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨z, b, F, t', k', o'⟩ := chartPoint_exists_witness v
  obtain ⟨y', j, r⟩ := G.ex (mem_domain_of_inChart (inChart_of_onChart o))
  obtain ⟨γ, g, (rfl : z = _), (rfl : b = _)⟩ := ((related_of_transport_pair h3 fn G s (related_of_eq t) r).symm.trans (related_of_eq t')).level2 h3 (levelSet_mul_mem r.1 k) k'
  exact ⟨c, u.1, x, y, a, E, y', j, _, h, t, k.1, o, r, chart_of_action g o', eq_trans (eq_of_congruence_subgroup g rfl rfl (Matrix.mul_assoc _ _ _)) (eq_symm t')⟩
theorem exists_transport_of_chartPoint {x} (u : FieldInequalityAt P c x h) : ∃ P', HasBoundedDuplicationModel τ P P' ∧ FieldInequalityAt P' c (τ'.comp x) (h.map τ) := by
  obtain ⟨y, a, E, t, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', j, r⟩ := G.ex (mem_domain_of_inChart (inChart_of_onChart o))
  obtain ⟨E', o'⟩ := G.on u.1 o r
  obtain ⟨z, i, r'⟩ := G.ex (mem_domain_of_inChart u.2.1.1)
  obtain ⟨F, s⟩ := exists_eq_of_related_left (P := ⟨y', j * a, h.map τ * E'⟩) (related_of_transport h3 fn (related_of_eq t) r' r)
  obtain ⟨-, w, m, l⟩ := r'
  have v := heightBound_of_chart (h := h.map τ) u.1 eq_refl2 (levelSet_mul_mem r.1 k) o'
  exact ⟨_, ⟨c, x, _, h, u, v, fun f => G.co _, z, w, i, F, m, l, s⟩, v⟩
theorem eq_of_eq_source (s : HasBoundedDuplicationModel τ P P') (s' : HasBoundedDuplicationModel τ Q Q') (t : Eq P Q) : Eq P' Q' := eq_of_transport_consistent h3 fn G (consistent_of_transport h3 fn G s) (consistent_of_transport h3 fn G s') t
theorem chartPoint_of_transport {x} (s : HasBoundedDuplicationModel τ P P') (u : FieldInequalityAt P c x h) : FieldInequalityAt P' c (τ'.comp x) (h.map τ) :=
  let ⟨_, r, v⟩ := exists_transport_of_chartPoint h3 fn G u; eq_of_heightBound v (eq_of_eq_source h3 fn G r s eq_refl2)
theorem transport_mul_right (n : HeightElimination D p) (s : HasBoundedDuplicationModel τ P P') (g : η ∈ LinearGroup D p) : HasBoundedDuplicationModel τ (P.rightMulA η) (P'.rightMulA η) := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, k, o, r, o', v⟩ := consistent_of_transport h3 fn G s
  obtain ⟨_, _, _, t⟩ := exists_chartPoint_of_lift h3 n m (eq_mul_right w η) (gen_mul_mem k g) o
  obtain ⟨_, s', -⟩ := exists_transport_of_chartPoint h3 fn G t
  exact trans_eq2 s' (eq_of_transport_consistent h3 fn G (consistent_of_transport h3 fn G s') ⟨c, m, x, y, a * η, E, y', u, E', h, eq_mul_right w η, gen_mul_mem k g, o, r, o',
    by rw [← mul_assoc]; exact eq_mul_right v η⟩ eq_refl2)
theorem rel_of_transport (s : HasBoundedDuplicationModel τ P P') (s' : HasBoundedDuplicationModel τ Q Q') (t : IntegralChangeOfBasis P Q) : IntegralChangeOfBasis P' Q' := by
  obtain ⟨P₁, Q₁, w, w', k, t⟩ := t
  obtain ⟨_, _, _, _, u, -⟩ := id s
  obtain ⟨_, _, _, _, u', -⟩ := id s'
  obtain ⟨y', i, r⟩ := G.ex (mem_domain_of_inChart (withinBounds_of_eq2 w u.2.1).1)
  obtain ⟨z', j, r'⟩ := G.ex (mem_domain_of_inChart (withinBounds_of_eq2 w' u'.2.1).1)
  refine cartan_embedding (related_of_transport_pair h3 fn G s (related_of_eq w) r) (related_of_transport_pair h3 fn G s' (related_of_eq w') r') (levelSet_mul_mem r.1 k) fun M m c => ?_
  obtain ⟨γ, g, sp, cg⟩ := t M m c
  obtain ⟨z, v, r₁, q⟩ := G.ratio_scalar_descends h3 m c r' (mem_domain_of_inChart (inChart_of_chartClose sp))
  have hFix := levelSet_mul_mem (levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g)) k
  obtain ⟨γ', g', rfl, f⟩ := (related_of_transport h3 fn ⟨1, _, Nat.coprime_one_left p, height_of_mem_congruence g, (mulVec_castInt_eq _ _).symm, rfl⟩ r r₁).level2 h3 (levelSet_mul_mem r.1 k)
    (levelSet_mul_mem r₁.1 hFix)
  exact ⟨γ', g', G.sp M m c _ _ _ _ v j r₁ r' q sp, f ▸ sameValueAt_trans (congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet hFix) q) (congruentMod_mul_left (fun _ => entry_bound_one_of_mem_levelSet r'.1) cg)⟩
theorem formAlgebra_of_transport (s : HasBoundedDuplicationModel τ P P') (s' : HasBoundedDuplicationModel τ Q Q') (t : FormAlgebra P Q) : FormAlgebra P' Q' := by
  obtain ⟨r, c, x, x', h, φ, π, Y, u, v, w, t⟩ := t
  refine ⟨rel_of_transport h3 fn G s s' r, c, _, _, _, φ, τ' π, Y.map τ', ?_, chartPoint_of_transport h3 fn G s' v, by rwa [G.co, G.nu], primrecBoundedIndex_map τ' t⟩
  rw [show (Y.map τ').map e.w.V.subtype = (Y.map e.w.V.subtype).map τ from Matrix.ext fun i j => G.co _, ← Matrix.map_mul]
  exact chartPoint_of_transport h3 fn G s u
theorem transport_comp2 (G' : TaggedIndex e τ₂ τ₂') (s : HasBoundedDuplicationModel τ P P') (s' : HasBoundedDuplicationModel τ₂ P' Q') : HasBoundedDuplicationModel (τ.trans τ₂) P Q' := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  have t := G.relation_of_limit h3 m l
  obtain ⟨z, j, t'⟩ := G'.ex t.X.2
  obtain ⟨F, f⟩ := exists_eq_of_related_left (related_of_transport_pair h3 fn G' s' (related_of_eq r).symm t').symm
  obtain ⟨-, k₂, m₂, l₂⟩ := t.mul t'
  exact ⟨c, x, _, h, u, chartPoint_of_transport h3 fn G' s' v, fun f => (G'.co _).trans (congrArg τ₂ (w f)), z, k₂, _, F, m₂, l₂, by
    rw [mul_assoc]; exact f⟩
theorem maskIndex_of_transport (s : HasBoundedDuplicationModel τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (cm : ∀ a, ψ (e.σ a) = e.σ (ψ a)) {h b} (t : CombinedMaskIndex P h b) :
    CombinedMaskIndex P' (h.map ψ) (b.map ψ) := by
  obtain ⟨g, c, x, u, φ, _, l, ⟨Y, t, rfl⟩, f⟩ := t
  let χ : e.W →+* e.W := (ψ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
    (e.hMemIff14 _).2 (((congrArg e.v.ν (co a)).trans (G.nu _)).trans_le ((e.hMemIff14 _).1 a.2))
  have t' := primrecBoundedIndex_map χ t
  rw [map_natCast, show χ.comp (e.frobeniusOnValuationRing.comp x) = e.frobeniusOnValuationRing.comp (χ.comp x) from RingHom.ext fun r => Subtype.ext (cm _)] at t'
  refine ⟨map_mem_G3 two_ne_zero.isUnit ψ.toRingHom g, c, χ.comp x, ?_, φ, _, l, ⟨_, t', Matrix.map_mul (f := χ)⟩, ?_⟩
  · rw [show e.ι.comp (χ.comp x) = τ'.comp (e.ι.comp x) from RingHom.ext fun r => Subtype.ext ((co _).trans (G.co (e.ι (x r))).symm),
      show (h.map ψ).map e.K.subtype = (h.map e.K.subtype).map τ from Matrix.ext fun i j => co _]
    exact chartPoint_of_transport h3 fn G s u
  have := congrArg (Matrix.map · ψ) f
  simp only [Matrix.map_mul (f := ψ)] at this
  rw [show (h.map ψ).map e.σ = (h.map e.σ).map ψ from Matrix.ext fun i j => (cm _).symm]
  exact this.trans (Matrix.ext fun i j => (map_mul ψ _ _).trans (congrArg (· * _) (map_natCast ψ p)))
omit h3 fn G
theorem galoisConjugation_of_inputs (grp : compatibleLevelsExist) (fn : GaloisTransportOfHomomorphisms) : galoisConjugationProperties := fun D C g selectionMatrix => by
  obtain ⟨c1, -, grp⟩ := grp D C g selectionMatrix
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, hG2Mem, hG2Bound, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := exists_taggedIndex_pow h3 fn hG2Bound
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (exists_transport_of_chartPoint h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨eq_of_eq_source h3 fn G s s', rel_of_transport h3 fn G s s', formAlgebra_of_transport h3 fn G s s'⟩, fun η g => transport_mul_right h3 fn G (liftCondition_of_denominator_bounds hG2Mem) s (G2 g),
    transport_left_mul s _ (co f), fun P'' s' => by rw [pow_succ']; exact transport_comp2 h3 fn G G' s s', fun h b => maskIndex_of_transport h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
theorem exists_homogeneous_form2 (grp : compatibleLevelsExist) (fn : GaloisTransportOfHomomorphisms) : PrimeSubsetSelection := fun D C g selectionMatrix =>
  let ⟨c, _, grp⟩ := grp D C g selectionMatrix
  ⟨c + 3, by omega, fun p _ e he hc f => let ⟨_, G⟩ := (exists_taggedIndex_pow (by omega) fn (grp p e he (by omega)).2.2.2.1).2 f; G.haAux7⟩

end PureShimura2.LatticeModel.A
