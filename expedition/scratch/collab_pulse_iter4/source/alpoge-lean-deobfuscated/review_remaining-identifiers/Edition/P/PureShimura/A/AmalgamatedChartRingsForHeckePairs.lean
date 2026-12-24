/- Reading edition
Builds amalgamated rings that jointly project onto two chart rings under Hecke translates,
and shows these rings are generated, integral over constants, and realize compatible
period specializations.
-/

import P.PureShimura.L.LevelSubringsUnderCommensurators
import P.PureShimura.P.PushoutsWithDerivationsAndCompatibility
import P.PureShimura.A.AlgebraicPeriodicityAndDualNumberLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ExtendStep
open Matrix NumberField PureShimura2.normProduct CompatibleTransport pointAtSix
open Subring (inclusion closure)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y : Vec2 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N p : ℕ} {i : Fin (C.r 3)} {j j' : Fin W.n} {H : Transfer4.WeightedLieData s.N l} {ι B : Type} [CommRing B]

theorem eqv_trans3 {n : ℕ} {a b c : SquareMatrix n ℚ} : Eqv p M a b → Eqv p M b c → Eqv p M a c := fun ⟨k, X, e⟩ ⟨k', Y, e'⟩ =>
  ⟨k + k', (p : ℤ) ^ k' • X + (p : ℤ) ^ k • Y, Matrix.ext fun i j => by
    have u := congrFun₂ e i j
    have w := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at u w ⊢
    push_cast
    linear_combination (p : ℚ) ^ k' * u + (p : ℚ) ^ k * w⟩
theorem ratCast_mem_constantLift (r : ℚ) : (r : W.F) ∈ constantLift W.F ⊤ := ⟨r, trivial, map_ratCast _ r⟩
theorem constantLift_le_integralClosure_of_ratCast (h : ∀ r : ℚ, (r : W.F) ∈ T) : constantLift W.F ⊤ ≤ W.normalization4 T := lift_le2 fun c _ =>
  (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict T h) _ (Subsingleton.elim _ _)
theorem map_mem_subfield_of_generators_mem (o : W.PolynomialAction O L i T) (q : ∀ r : ℚ, (r : W.F) ∈ T) (f : ∀ l, W.f i l ∈ T) {F : Type} [Field F] [IsAlgClosed F] (ε : T →+* F)
    (k : Subfield F) (c : ∀ x, IsIntegral k x → x ∈ k) (m : ∀ l, ε ⟨_, f l⟩ ∈ k) (a : T) : ε a ∈ k := by
  obtain ⟨χ, e⟩ := FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts.ext (inclusion (le_intClosure (S := T))) (fun b => let ⟨P, u, z⟩ := b.2
    ⟨P, u, Subtype.ext ((Polynomial.hom_eval₂ P _ (W.normalization4 T).subtype b).trans z)⟩) ε fun b u => by
      rw [show b = 0 from Subtype.ext (congrArg Subtype.val u :), map_zero]
  obtain ⟨h, hm, -, h0, hi, ha⟩ := exists_nonzero_invertible_level_element o
  have z : W.Z ⊤ i ≤ W.normalization4 T := chartSubring_le (constantLift_le_integralClosure_of_ratCast q) fun l => le_intClosure (f l)
  have t : ∀ b : W.normalization4 T, b.1 ∈ W.normalization4 (W.Z ⊤ i) → χ b ∈ k := fun b u => c _ (isIntegral_map_of_le z χ k.toSubring (fun r => by
    obtain ⟨x, w, v⟩ := chartSubring_le (S := (k.toSubring.comap χ).map (W.normalization4 T).subtype) (fun x w => ⟨⟨x, constantLift_le_integralClosure_of_ratCast q w⟩, c _ (isIntegral_map_of_le
      (S := (Rat.castHom W.F).range) (fun _ ⟨r, v⟩ => v ▸ le_intClosure (q r)) χ k.toSubring (by
        rintro ⟨_, r, rfl⟩
        exact (eq_ratCast (χ.comp ((Rat.castHom W.F).codRestrict _ fun r => le_intClosure (q r))) r).symm ▸ SubfieldClass.ratCast_mem k r)
      (constantLift_le_integralClosure_of_ratCast (T := (Rat.castHom W.F).range) (fun r => ⟨r, rfl⟩) w)), rfl⟩) (fun l => ⟨inclusion le_intClosure ⟨_, f l⟩, Subring.mem_comap.2 (e _ ▸ m l), rfl⟩) r.2
    exact (Subtype.ext v : x = inclusion z r) ▸ Subring.mem_comap.1 w) u)
  obtain ⟨n, u⟩ := ha a.2
  have w := t (⟨h, intClosure_le_of_le_intClosure z hm⟩ ^ n * inclusion le_intClosure a) u
  have v : χ ⟨h, intClosure_le_of_le_intClosure z hm⟩ ≠ 0 := ((IsUnit.of_mul_eq_one ⟨_, intClosure_le_of_le_intClosure (sup_le le_intClosure (constantLift_le_integralClosure_of_ratCast q)) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map χ).ne_zero
  rw [map_mul, map_pow, e] at w
  exact inv_mul_cancel_left₀ (pow_ne_zero n v) (ε a) ▸ mul_mem (inv_mem (pow_mem (t _ hm) n)) w
def DerivationExpansion (r : W.S j ≤ S) (e : Fin s.m → right2 S) : Prop :=
  ∀ (R : Type) [CommRing R] (φ : S →+* R) (δ : right2 R) a, δ (φ a) = ∑ l, δ (φ (inclusion r ((W.P j).t l))) * φ (e l a)
theorem DerivationExpansion.eq {r : W.S j ≤ S} {e} (h : DerivationExpansion r e) {φ : S →+* B} {δ : right2 B} {l}
    (k : ∀ b, δ (φ (inclusion r ((W.P j).t b))) = if l = b then 1 else 0) (a) : δ (φ a) = φ (e l a) := by simp [h B φ δ a, k]

variable (j j') (α : ι → SquareMatrix D.n ℚ) (ω : AlgNumbers)
structure badTail (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : SquareMatrix s.N B) (c' w : B) (δ : Fin s.m → right2 B) : Prop where
  inj : ∀ b, (∀ i, pr i b = 0) → b = 0
  m : ∀ i, (pr i).comp μ = S.subtype
  m' : ∀ i, (pr i).comp μ' = (W.π (α i) : W.F →+* W.F).comp S'.subtype
  hMem8 : ∀ i, c.map (pr i) = W.c j j' (α i)
  hProj9 : ∀ i, pr i w = algebraMap _ _ ω
  hFinMod : ∀ i l b, pr i (δ l b) = W.d j l (pr i b)
  un : c' * c.det = 1
def BoundedRepresentation (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : SquareMatrix s.N B) (c' w : B) : Prop :=
  ∀ T : Subring B, (∀ a, μ a ∈ T) → (∀ a, μ' a ∈ T) → (∀ a, ρ a ∈ T) → (∀ a b, c a b ∈ T) → c' ∈ T → w ∈ T → ∀ b, b ∈ T
variable {j j' α ω} {pr : ι → B →+* W.F} {μ : S →+* B} {μ' : S' →+* B} {ρ : ℚ →+* B} {c : SquareMatrix s.N B} {c' w : B} {δ : Fin s.m → right2 B}
  (A : W.FieldOfDefinition H N)
section
variable (z : badTail j j' α ω pr μ μ' ρ c c' w δ) (i : ι)
include z
theorem badTail.sub2 : S ≤ (pr i).range ∧ W.pS (α i) S' ≤ (pr i).range ∧ ∀ r : ℚ, (r : W.F) ∈ (pr i).range :=
  ⟨fun a m => ⟨_, RingHom.congr_fun (z.m i) ⟨a, m⟩⟩, fun _ ⟨a, m, e⟩ => ⟨_, (RingHom.congr_fun (z.m' i) ⟨a, m⟩).trans e⟩,
    fun r => ⟨_, eq_ratCast ((pr i).comp ρ) r⟩⟩
theorem badTail.le (g : BoundedRepresentation μ μ' ρ c c' w) (h : S ≤ T) (h' : W.pS (α i) S' ≤ T) (k : constantLift W.F ⊤ ≤ T) (u : ∀ a b, W.c j j' (α i) a b ∈ T)
    (u' : (W.c j j' (α i)).det⁻¹ ∈ T) : (pr i).range ≤ T := by
  rintro _ ⟨b, rfl⟩
  have e : pr i c' = (W.c j j' (α i)).det⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← z.hMem8, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, z.un, map_one])
  refine g (T.comap (pr i)) (fun a => ?_) (fun a => ?_) (fun r => ?_) (fun a b => ?_) ?_ ?_ b <;> rw [Subring.mem_comap]
  exacts [(show pr i (μ a) = a from RingHom.congr_fun (z.m i) a) ▸ h a.2, h' ⟨a, a.2, (RingHom.congr_fun (z.m' i) a).symm⟩,
    k ⟨r, trivial, (map_ratCast _ r).trans (eq_ratCast ((pr i).comp ρ) r).symm⟩, (show pr i (c a b) = _ from congrFun₂ (z.hMem8 i) a b) ▸ u a b, e ▸ u',
    k ⟨ω, trivial, (z.hProj9 i).symm⟩]
include A
variable (r : W.S j ≤ S) (r' : W.S j' ≤ S')
omit i in
theorem badTail.homogeneousSelfMap (k : ∀ i, IsBoundedIsogeny D D d (α i)) : (W.P j).IsTransition (μ.comp (inclusion r)) (W.P j') (μ'.comp (inclusion r')) δ c :=
  compatible_of_projections z.inj z.hFinMod ((isUnit_iff_isUnit_det c).2 (.of_mul_eq_one_right _ z.un)) fun i => by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, z.m, z.m', z.hMem8]; exact (A.hk j j' d _ (k i)).1
include r r'
theorem badTail.range_le_and_admissible (reg : GramDeterminantAndGenerationBounds) (g : BoundedRepresentation μ μ' ρ c c' w) (k : IsBoundedIsogeny D D d (α i)) (o : W.PolynomialAction O L (W.i j) S) (o' : W.PolynomialAction O L (W.i j') S') :
    (pr i).range ≤ W.normalization4 (S ⊔ W.pS (α i) S' ⊔ constantLift W.F ⊤) ∧ W.PolynomialAction ⊤ (L * d ^ 2) (W.i j) (pr i).range := by
  obtain ⟨h, q⟩ := (reg D C s K W _ H N A j j').2.2 d _ k
  have e := inf_le_inf (invariantSubring_mono_of_dvd (W := W) (mul_dvd_mul_right o.1.2 (d ^ 2))) (intClosure_mono (sup_le_sup_right
    (sup_le_sup r (show W.pS (α i) _ ≤ W.pS (α i) _ from fun _ ⟨a, m, e⟩ => ⟨a, r' m, e⟩)) (constantLift W.F ⊤)))
  have t := le_inf_iff.1 (z.le i g (le_inf (o.2.1.trans (invariantSubring_mono_of_dvd (dvd_mul_right _ _))) ((le_sup_left.trans le_sup_left).trans le_intClosure))
    (le_inf (fun _ ⟨a, m, e⟩ => e ▸ A.action_mem_invariantSubring k (o'.2.1 m)) ((le_sup_right.trans le_sup_left).trans le_intClosure))
    (le_inf constantLift_le_invariantSubring (le_sup_right.trans le_intClosure)) (fun a b => e ((q ⊤ h).1 a b).2) (by
      rw [← Ring.inverse_eq_inv, ← det_nonsing_inv]; exact det_mem4 fun a b => e ((q ⊤ h).1 a b).1))
  exact ⟨t.2, polynomial_action_of_commensurator A k o o' (A.exists_ev_ne_zero j) (A.exists_ev_ne_zero j') (fun l => r' (A.ratio_mem_baseChart l)) ⟨mul_pos o.1.1 (pow_pos k.1 2), o.1.2.mul_right _⟩
    (dvd_mul_right _ _) dvd_rfl (z.sub2 i).1 (z.sub2 i).2.1 t.1 t.2⟩
theorem badTail.ev (g : BoundedRepresentation μ μ' ρ c c' w) (k : IsBoundedIsogeny D D d (α i)) {ε ε'} (h : W.CoordinateFamily y ε) (h' : W.CoordinateFamily (translateWitt (α i) y) ε') : ∃ x : B →+* ℂ,
    ε = x.comp μ ∧ ε' = x.comp μ' ∧ x w = ω ∧ W.E j' (translateWitt (α i) y) * ratMatrixToComplex (α i) = c.map x * W.E j y := by
  have m := h.mem_hom_iff_intertwines
  obtain ⟨c₀, e, q⟩ := (A.hk j j' d _ k).2 y m (r.trans h.le) (r'.trans h'.le)
  obtain ⟨⟨G, u⟩, t, -⟩ := A.fr j' _ _ (h'.upper_companion r')
  obtain ⟨X, t⟩ := exists_right_inverse_of_rank (t G u).1.1
  have n : c₀.det ≠ 0 := fun n => by
    have : G * c₀ * (W.E j y * ratMatrixToComplex (α i)⁻¹ * X) = 1 := by
      rw [← t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, ← q, Matrix.mul_assoc G, Matrix.mul_assoc _ (ratMatrixToComplex _), ← complexCast_mul,
        rationalAut_mul_inv k, complexCast_one, Matrix.mul_one]
    simpa [n] using congrArg det this
  let entryMatrix : SquareMatrix s.N (W.L y) := of fun a b => ⟨_, (e a b).mem_hom_iff_intertwines⟩
  have v := (A.loc y m).2 entryMatrix.det (by rw [RingHom.map_det, show (W.ev y).mapMatrix entryMatrix = c₀ from Matrix.ext fun a b => (e a b).2.2]; exact n)
  rw [show entryMatrix.det.1 = (W.c j j' (α i)).det from (W.L y).subtype.map_det entryMatrix] at v
  obtain ⟨x, P⟩ : ∃ x : (pr i).range →+* ℂ, W.CoordinateFamily y x := Exists.intro _ <| exists_point4 m (z.le i g h.le (fun _ ⟨a, b, e⟩ => e ▸ ((A.pull d _ k y m _ _).2 (h' ⟨a, b⟩)).mem_hom_iff_intertwines) (lift_le2 fun c _ => (A.eval_apply2 m c).mem_hom_iff_intertwines)
    (fun a b => (e a b).mem_hom_iff_intertwines) v)
  have P : ∀ b a, pr i b = a → W.consistentBlockSum y a _ := fun b a e => (congrArg (W.consistentBlockSum y · _) e).mp (P ((pr i).rangeRestrict b))
  exact ⟨x.comp (pr i).rangeRestrict, RingHom.ext fun a => (h a).model_hom_ext_of_projection (P _ _ (RingHom.congr_fun (z.m i) a)),
    RingHom.ext fun a => (h' a).model_hom_ext_of_projection ((A.pull d _ k y m _ _).1 (P _ _ (RingHom.congr_fun (z.m' i) a))), (P _ _ (z.hProj9 i)).model_hom_ext_of_projection (A.eval_apply2 m ω),
    q.trans (congrArg (· * _) (Matrix.ext fun a b => (e a b).model_hom_ext_of_projection (P _ _ (congrFun₂ (z.hMem8 i) a b))))⟩
end
include A
theorem coordWeight (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) {r : W.S j ≤ S} (e : (inclusion r).Etale) : ∃ e, DerivationExpansion r e ∧ ∀ l (a : S), W.d j l a = e l a := by
  obtain ⟨⟨e, h⟩, k⟩ := shiftDerivation _ _ _ ((((etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 j).1).2.2.2.1 S (inclusion r)).1).2 e)
  have t : DerivationExpansion r e := fun R _ φ δ => (k e h).2 R φ _ (twisted_of_derivation_comp φ δ)
  exact ⟨e, t, fun l => t.eq (φ := S.subtype) fun b => ((A.intervalProjection2 j).2.2.2.1 l _).symm.trans (by
    rw [((A.intervalProjection2 j).2.1.dt l b).1]; split_ifs <;> rfl)⟩
theorem exists_bad_tail (k : ∀ i, IsBoundedIsogeny D D d (α i)) (r : W.S j ≤ S) (r' : W.S j' ≤ S') (h : ∀ l, ∀ a : S, W.d j l a ∈ S) {e} (h' : DerivationExpansion r' e) {n : ℕ}
    (n0 : n ≠ 0) (o : ω ^ n = 1) : ∃ (B : Type) (_ : CommRing B) (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B), ∃ ρ c c' w δ,
      badTail j j' α ω pr μ μ' ρ c c' w δ ∧ BoundedRepresentation μ μ' ρ c c' w := by
  choose δ hδ using fun l => exists_pi_derivation (W.d j l) ι
  let μ : S →+* ι → W.F := RingHom.pi fun _ => S.subtype
  let μ' : S' →+* ι → W.F := RingHom.pi fun i => (W.π (α i) : W.F →+* W.F).comp S'.subtype
  let ρ : ℚ →+* ι → W.F := RingHom.pi fun _ => Rat.castHom _
  let c : SquareMatrix s.N (ι → W.F) := of fun a b i => W.c j j' (α i) a b
  let c' : ι → W.F := fun i => (W.c j j' (α i)).det⁻¹
  let w : ι → W.F := fun _ => algebraMap _ _ ω
  have z : badTail j j' α ω (Pi.evalRingHom _) μ μ' ρ c c' w δ := ⟨fun _ => funext, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i l b => hδ l b i, funext fun i => (congrArg (c' i * ·) ((Pi.evalRingHom (fun _ => W.F) i).map_det c)).trans
      (inv_mul_cancel₀ ((isUnit_iff_isUnit_det _).1 (A.hk j j' d _ (k i)).1.lie.1).ne_zero)⟩
  let 𝒯 : Set (Subring (ι → W.F)) := {T | (∀ a, μ a ∈ T) ∧ (∀ a, μ' a ∈ T) ∧ (∀ a, ρ a ∈ T) ∧ (∀ a b, c a b ∈ T) ∧ c' ∈ T ∧ w ∈ T}
  have t : sInf 𝒯 ∈ 𝒯 := ⟨fun a => Subring.mem_sInf.2 fun _ u => u.1 a, fun a => Subring.mem_sInf.2 fun _ u => u.2.1 a,
    fun a => Subring.mem_sInf.2 fun _ u => u.2.2.1 a, fun a b => Subring.mem_sInf.2 fun _ u => u.2.2.2.1 a b,
    Subring.mem_sInf.2 fun _ u => u.2.2.2.2.1, Subring.mem_sInf.2 fun _ u => u.2.2.2.2.2⟩
  obtain ⟨t1, t2, hAdSumZero, hZilberPink, hAllStatements, hBothFinite⟩ := t
  have st : ∀ l, targetNode (δ l) (sInf 𝒯) ∈ 𝒯 := fun l => by
    obtain ⟨u, v⟩ := derivations_preserve_subring (A.intervalProjection2 j).2.1 (A.intervalProjection2 j).2.2.1.1 (z.homogeneousSelfMap A r r' k) (fun _ => t1 _) (fun _ => t2 _) hZilberPink l
    have x : ∀ a, (∀ i, W.d j l (a i) = 0) → δ l a ∈ sInf 𝒯 := fun a q => (funext fun i => (hδ l a i).trans (q i) : δ l a = 0) ▸ zero_mem _
    refine ⟨fun a => ⟨t1 a, (funext (hδ l _) : δ l (μ a) = μ ⟨_, h l a⟩) ▸ t1 _⟩, fun a => ⟨t2 a, ?_⟩, fun a => ⟨hAdSumZero a, x _ fun i => ?_⟩,
      fun a b => ⟨hZilberPink a b, v a b⟩, inv_mem_derivationStable (det_mem4 fun a b => ⟨hZilberPink a b, v a b⟩) hAllStatements z.un, hBothFinite, x _ fun _ => derivation_rootOfUnity_eq_zero _ n0 ?_⟩
    · rw [h' _ μ']; exact sum_mem fun b _ => mul_mem (u b) (t2 _)
    · exact (congrArg _ (Rat.cast_def a)).trans (by simp [Derivation.leibniz_div])
    · exact (map_pow _ ω n).symm.trans (o ▸ map_one _)
  choose δ' q using fun l => exists_restrict_derivation2 (δ l) _ fun a m => (sInf_le (st l) m).2
  refine ⟨(sInf 𝒯 :), _, fun i => (Pi.evalRingHom _ i).comp (sInf 𝒯).subtype, μ.codRestrict _ t1, μ'.codRestrict _ t2, ρ.codRestrict _ hAdSumZero,
    of fun a b => ⟨_, hZilberPink a b⟩, ⟨_, hAllStatements⟩, ⟨_, hBothFinite⟩, δ', ⟨fun _ u => Subtype.ext (funext u), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i l b => (congrFun (q l b) i).trans (hδ l b i), Subtype.ext ((congrArg (c' * ·) ((sInf 𝒯).subtype.map_det _)).trans z.un)⟩,
    fun T a1 a2 a3 hTCond hTRel hTClosed b => ?_⟩
  obtain ⟨b', u, v⟩ := sInf_le (show T.map (sInf 𝒯).subtype ∈ 𝒯 from ⟨fun a => ⟨_, a1 a, rfl⟩, fun a => ⟨_, a2 a, rfl⟩, fun a => ⟨_, a3 a, rfl⟩,
    fun a b => ⟨_, hTCond a b, rfl⟩, ⟨_, hTRel, rfl⟩, _, hTClosed, rfl⟩) b.2
  exact (Subtype.ext v : b' = b) ▸ u
variable [Fact p.Prime] {v : Place2 p} (P : W.GoodPrimeData N v)
include P
theorem badTail.exists_translate_pair (z : badTail j j' α ω pr μ μ' ρ c c' w δ) (pt : MixedArithmeticStatement) (sigma_equivariant : transferAcrossDomain) (commute_conj_iff : galoisConjugationCompatibility) (r : W.AdmissibleSubring v.V L j S) (r' : W.AdmissibleSubring v.V L j' S')
    (cp : L.Coprime p) {e o α₀} {i : ι} (k : α i ∈ SchemeClass v D L e o α₀) (op : W.PolynomialAction ⊤ M (W.i j) (pr i).range) (ε : (pr i).range →+* ℂ) {x}
    (hx : ε.comp (pr i).rangeRestrict = x) (h : ∀ (a : S) (b : AlgNumbers), a.1 = algebraMap _ _ b → x (μ a) = b)
    (h' : ∀ (a : S') (b : AlgNumbers), a.1 = algebraMap _ _ b → x (μ' a) = b) : ∃ β ∈ SchemeClass v D L e o α₀, ∃ y, W.CoordinateFamily y (x.comp μ) ∧
      W.CoordinateFamily (translateWitt β y) (x.comp μ') ∧ W.E j' (translateWitt β y) * ratMatrixToComplex β = c.map x * W.E j y := by
  obtain ⟨σ, y, t⟩ := (pt D C s K W _ H N A j).1 ⊤ M _ ε (r.le.trans (z.sub2 i).1) op
  have m := t.mem_hom_iff_intertwines
  have m' := translate_mem_domain k.1 m
  have t : ∀ b a, pr i b = a → W.consistentBlockSum y a (σ.symm (x b)) := fun b a e => e ▸ hx ▸ t ((pr i).rangeRestrict b)
  have u : ∀ a : S, W.consistentBlockSum y a (σ.symm (x (μ a))) := fun a => t _ _ (RingHom.congr_fun (z.m i) a)
  have u' : ∀ a : S', W.consistentBlockSum (translateWitt (α i) y) a (σ.symm (x (μ' a))) := fun a => (A.pull _ _ k.1 y m _ _).1 (t _ _ (RingHom.congr_fun (z.m' i) a))
  have f : W.subringFilter S σ := fun b q => (σ.symm_apply_eq.1 ((u ⟨_, q⟩).model_hom_ext_of_projection (A.eval_apply2 m b))).symm.trans (h _ b rfl)
  have f' : W.subringFilter S' σ := fun b q => (σ.symm_apply_eq.1 ((u' ⟨_, q⟩).model_hom_ext_of_projection (A.eval_apply2 m' b))).symm.trans (h' _ b rfl)
  obtain ⟨_, _, _, k₀, c₀⟩ := (r.preserves_pairing_of_additivity σ).1 f
  obtain ⟨y', a, k₁, c₁⟩ := exists_galoisLink_congruent k₀ r.exists_finite_valuation_conditions.1.1 r.exists_finite_valuation_conditions.1.2 m
  obtain ⟨_, a', k₂, c₂⟩ := exists_galoisLink_congruent k₀ r.exists_finite_valuation_conditions.1.1 r.exists_finite_valuation_conditions.1.2 m'
  replace c₁ := sameValueAt_trans c₁ c₀
  replace c₂ := sameValueAt_trans c₂ c₀
  obtain ⟨v1, v2, -⟩ := sigma_equivariant D C σ _ _ y y' a k.1 k₁
  obtain ⟨β, hBeta, hBetaEq, rfl⟩ := v1 _ a' k₂
  have g : W.CoordinateFamily y' (x.comp μ) := fun b => (congrArg _ (σ.apply_symm_apply _)).mp ((r.preserves_pairing_of_additivity σ).2 (.inl f) b b.2 y y' a _ k₁ c₁ (u b))
  have g' : W.CoordinateFamily (translateWitt β y') (x.comp μ') := fun b =>
    (congrArg _ (σ.apply_symm_apply _)).mp ((r'.preserves_pairing_of_additivity σ).2 (.inl f') b b.2 _ _ a' _ k₂ c₂ (u' b))
  have fx := fixes_field_of_frame_domain A r.le f
  obtain ⟨c₀, e, q⟩ := (A.hk j j' _ _ hBeta).2 y' g.mem_hom_iff_intertwines (r.le.trans g.le) (r'.le.trans g'.le)
  exact ⟨β, ⟨hBeta, eqv_trans3 ((v2 _ _ a' β k₂ hBetaEq).2.2.1 p _ L rfl cp r.exists_finite_valuation_conditions.1.1 c₁ c₂) k.2.1,
    fun b => P.off σ _ _ β y y' a a' fx k.1 k₁ k₂ hBetaEq (k.2.2 b)⟩, y', g, g', q.trans (congrArg (· * _) (Matrix.ext fun b b' =>
      ((e b b').model_hom_ext_of_projection ((commute_conj_iff D C s K W _ H N A j j' σ _ _ β y y' a a' fx k.1 k₁ k₂ hBetaEq).2.1 b b' _ (t _ _ (congrFun₂ (z.hMem8 i) b b')))).trans
        (σ.apply_symm_apply _)))⟩
omit A P
theorem isUnit_of_congr_int_not_dvd (c : fiberTranslationCentralizer p B) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) {b : B} (e : (p : B) ∣ b - n) : IsUnit b := by
  obtain ⟨u, w, t⟩ := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 h).map (Int.castRingHom B)
  obtain ⟨r, e⟩ := e
  simp only [eq_intCast, Int.cast_natCast] at t
  refine isUnit_of_mul_isUnit_right (x := w) ?_
  convert Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : B))) (w * r - u) using 1
  linear_combination t + w * e
theorem valuation_lt_one_of_div_p_mem {x : ℂ} (h : x / p ∈ v.V) : v.V.valuation x < 1 := by
  rw [← mul_div_cancel₀ x (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0), map_mul]
  exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 h)).trans_lt v.lt
def SampleDomain (a : GaussianRayAgreement v C s L) (n : ℕ) (ζ : v.V) := {o : a.R × ℕ // o.1 ^ n = 1 ∧ ∀ x y E, a.On2 x y E → x o.1 = ζ ^ o.2}
include A P
theorem chart2 (torsion_bound_of_projection_inputs : UniversalLiftExists) (sat : ChartAdmissibilityStatement) {R : Type} [CommRing R] {δ : W.GaussianFiltrationData v L R} {a : GaussianRayAgreement v C s L} {ι : R →+* a.R} (h : Has2 a δ ι) :
    IsDomain a.R ∧ CharZero a.R ∧ (∀ (b : 𝓞 K) (u : W.S δ.j), u.1 = W.κ b → v.V.valuation (b : K) = 1 → IsUnit (ι (δ.φ u))) ∧
    ∃ q : ℕ, q.Coprime p ∧ ∀ n (ζ : v.V), n ≠ 0 → q ∣ n → IsPrimitiveRoot ζ n → ∀ x : a.R →+* v.V, (∀ o : SampleDomain a n ζ, x o.1.1 = ζ ^ o.1.2) →
      ∀ (b : δ.S) (c : AlgNumbers), b.1 = algebraMap _ _ c → (x (ι (δ.lam b)) : ℂ) = c := by
  obtain ⟨-, hCpProp, hCpAux, ⟨f, intervalProjection2, -⟩, -⟩ := (torsion_bound_of_projection_inputs p _ R _ P.pr.1 δ.inducedMap).2 a.R ι h.cp
  have := δ.inducedMap.2.2
  have := (RingEquiv.ofBijective _ hCpAux).symm.toMulEquiv.isDomain _
  have hSat := (sat D C s K W _ H N A p v P L R δ a ι h).1
  obtain ⟨x₀, y₀, E₀, hBase, -⟩ := hSat 1 fun u => one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 u))
  have hCharZero := (flattenMatrix v x₀).charZero
  have ev : ∀ {x y E}, a.On2 x y E → ∀ b : δ.S, W.consistentBlockSum y b (x (ι (δ.lam b))) := fun o => ((h.on _ _ _).1 o).1
  obtain ⟨q, hQ, t⟩ := fix_advice (A := v.V) h.cp.2.1 (.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 intervalProjection2).2.2)
  refine ⟨hCpProp, hCharZero, fun b u e w => ?_, q, hQ, fun n ζ n0 ⟨m, e⟩ pr x k b c u => ?_⟩
  · obtain ⟨n, g⟩ := P.pr.2.2.2 _ (b : K).2 ((v.V.valuation_le_one_iff _).1 w.le)
    refine isUnit_of_congr_int_not_dvd (n := n) h.cp.2.1 (fun ⟨m, e⟩ => (valuation_lt_one_of_div_p_mem ?_).ne w) (by_contra fun c => ?_)
    · convert add_mem g (intCast_mem _ m) using 1
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      rw [e]; push_cast; field_simp; ring
    obtain ⟨x, y, E, o, c⟩ := hSat _ c
    have r := ev o (inclusion δ.hModLoc.le u)
    refine (valuation_lt_one_of_div_p_mem g).ne (Eq.trans (congrArg _ ?_) ((v.V.valuation_eq_one_iff _).1 c))
    rw [map_sub, map_intCast, (A.consistentBlockSum_kappa r.1 b).model_hom_ext_of_projection (e ▸ r :)]
    rfl
  have : NeZero n := ⟨n0⟩
  have w : ∀ {x y E}, a.On2 x y E → (x (ι (δ.lam b)) : ℂ) = c := fun o => (ev o b).model_hom_ext_of_projection (u ▸ A.eval_apply2 (ev o b).1 c)
  refine (congrArg _ (t {x | ∃ y E, a.On2 x y E} x₀ x (fun _ => eq_zero_of_dvd_all_pow P.pr.2.2.1.toIsHausdorff)
    (.of_ne_zero fun z => Nat.cast_ne_zero.2 P.pr.1.ne_zero (congrArg Subtype.val z : (p : ℂ) = 0)) (fun τ g r => ?_) _ ?_
    fun _ ⟨_, _, o⟩ => Subtype.ext ((w o).trans (w hBase).symm))).trans (w hBase)
  · have g : τ ^ n = 1 := by rw [e, pow_mul, g, one_pow]
    obtain ⟨i, -, z⟩ := pr.eq_pow_of_pow_eq_one (ξ := x₀ τ) (by rw [← map_pow, g, map_one])
    exact (k ⟨(τ, i), g, fun x y E o => (r x ⟨y, E, o⟩).trans z.symm⟩).trans z
  exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom Subtype.val_injective).1 (u ▸ ((IsFractionRing.isAlgebraic_iff ℤ ℚ AlgNumbers).2
    (Algebra.IsAlgebraic.isAlgebraic c)).algHom (algebraMap AlgNumbers W.F).toIntAlgHom :)).algHom (ι.comp δ.lam).toIntAlgHom

end PureShimura2.extendLie.ExtendStep
