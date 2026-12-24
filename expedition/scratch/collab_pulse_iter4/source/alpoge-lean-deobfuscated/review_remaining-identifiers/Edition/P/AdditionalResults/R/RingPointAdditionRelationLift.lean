/- Reading edition
Proves scheme evaluation pullbacks, polynomial section realization, and section vanishing
on reduced finite-type schemes over algebraic numbers to lift multihomogeneous polynomial
relations on addition triples from geometric points to arbitrary commutative ring points.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.M.MultihomogeneousLawGaloisDescent
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties
import P.AdditionalResults.S.SchemeSectionEvalAndCoords
import P.AdditionalResults.G.GeometricBaseChangePointLifts

namespace Torsion5

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AbelianVarietyArithmetic Hypotheses
variable {K F : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {ι κ : Type} [Finite ι] [Finite κ]
namespace AdditionRelationLift

theorem scale_transfer_props {R S J σ : Type} [CommRing R] [CommRing S] (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def evalRingHom2 (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem ev_eq_eval_hom (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) : ev P V s = evalRingHom2 h s := dif_pos h

theorem ev_app_le (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  rw [ev, ev, dif_pos h, dif_pos (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx => k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem evTop {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (specMap2 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ specMap2 e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem preimage_basic_open_iff_ev_ne_zero2 {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T} (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ ev P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem exists_section_of_mv_polynomial {L : Type} [Field L] {X : Over (Spec (.of L))} (c : ProjectiveCoordCover X ι)
    (t : T ⟶ Spec (.of AlgNumbers)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) AlgNumbers) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : AlgNumbers →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = specMap2 e → ⊤ ≤ P ⁻¹ᵁ V → ev P V s =
        eval₂ e (fun s => ev (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : AlgNumbers →+* Γ(T, V) := ((Scheme.ΓSpecIso (.of AlgNumbers)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [ev_eq_eval_hom h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => (ev_eq_eval_hom h _).symm.trans ((ev_app_le h t le_top _).trans ?_)
    rw [hP]
    exact evTop e a
  · exact funext fun s => (ev_eq_eval_hom h _).symm.trans (ev_app_le h _ _ _)

theorem alg_sections_very_dense (t : T ⟶ Spec (.of AlgNumbers)) [LocallyOfFiniteType t] :
    HitsLocallyClosed {P : Spec (.of AlgNumbers) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ := alg_closed_points_very_dense (RingHom.id AlgNumbers) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (GeometricBaseChange.specMap_id2 AlgNumbers), k⟩

theorem section_eq_zero_of_ev_eq_zero (t : T ⟶ Spec (.of AlgNumbers)) [LocallyOfFiniteType t] [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of AlgNumbers) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → ev P V s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ := alg_sections_very_dense t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (preimage_basic_open_iff_ev_ne_zero2 k' s).1 k (h P h1 k')

end AdditionRelationLift

open AdditionRelationLift GeometricBaseChange

open scoped CategoryTheory.MonObj in
theorem AdditionRelationLift.eval2_add_triple_zero_finite {I : Type} [Finite I] (c : ProjectiveCoordCover A.X I) {x : GeometricPoint2 A → I → AlgNumbers} (hx : ∀ P, c.FieldInequalityAt P.schemeHom (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) AlgNumbers} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : AlgNumbers →+* R) (P Q : CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) {y : Fin 3 → I → R}
    (hy : ∀ j, c.FieldInequalityAt (![P, Q, P + Q] j).schemeHom (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : baseChangedScheme A ⟶ Spec (.of AlgNumbers) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of AlgNumbers) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (baseChangedScheme A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : AlgNumbers →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K AlgNumbers) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = specMap2 e) {P Q : CoordinateFamily A i}, overHomOfComp t ha s hs ≫ a = P.hom →
      overHomOfComp t ha s hs ≫ b = Q.hom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).schemeHom := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (overHomOfComp t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j hMem144 hSum8 hEq70 using hy
  obtain ⟨z, hz⟩ := exists_section_of_mv_polynomial (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := section_eq_zero_of_ev_eq_zero t fun s hs hV => by
    have hs' : s ≫ t = specMap2 (RingHom.id AlgNumbers) := hs.trans (specMap_id2 AlgNumbers).symm
    have k := hf (id_comp_algebra_map K) s hs' (P := pointOfHom _) (Q := pointOfHom _) rfl rfl
    generalize pointOfHom (overHomOfComp t (id_comp_algebra_map K) s hs' ≫ a) = P' at k
    generalize pointOfHom (overHomOfComp t (id_comp_algebra_map K) s hs' ≫ b) = Q' at k
    have m := fun i => ProjectiveCoordCover.FieldInequalityAt.chart2 c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := scale_transfer_props (RingHom.id AlgNumbers) hp (fun i => x (![P', Q', P' + Q'] i) (j i))
      fun s' => ev (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (pointToPullback e rfl P) (pointToPullback e rfl Q)
    ((point_lift_snd _ _ _).trans (point_lift_snd _ _ _).symm)
  have hs : s ≫ t = specMap2 e := (pullback.lift_fst_assoc _ _ _ _).trans (point_lift_snd _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (point_lift_fst _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (point_lift_fst _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ hMem144 i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, ev_eq_eval_hom hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => hEq70 s.1 s.2,
    scale_transfer_props e hp fun i => y i (j i), ← v, mul_zero]

theorem eval2_add_triple_zero (c : ProjectiveCoordCover A.X ι) {x : GeometricPoint2 A → ι → AlgNumbers} (hx : ∀ P, c.FieldInequalityAt P.schemeHom (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) AlgNumbers} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : AlgNumbers →+* R) (P Q : CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) {y : Fin 3 → ι → R}
    (hy : ∀ j, c.FieldInequalityAt (![P, Q, P + Q] j).schemeHom (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 :=
  eval2_add_triple_zero_finite c hx hp h R e P Q hy

end Torsion5
