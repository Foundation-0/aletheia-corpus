/- Reading edition
Studies ring maps that are étale modulo p, proving uniqueness of extensions agreeing mod
p, automatic Frobenius compatibility, existence of compatible Frobenius lifts, and
congruence behavior of scaled perturbations c·1 + pᵏv.
-/

import P.PureShimura.M.MatrixCongruenceModPrimePower
import P.PureShimura.P.PadicFrobeniusAuxiliaryAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : SquareMatrix n A}
variable {T : Type} [CommRing T] {i : A →+* B} {φ : A →+* A} {ψ : B →+* B} {χ : T →+* T}

theorem pm (f : A →+* B) : pIdeal p A ≤ (pIdeal p B).comap f := (Ideal.span_singleton_le_iff_mem _).2 (by
  rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem map_eq_zero_of_mem (z : (p : B) = 0) (f : A →+* B) : ∀ a ∈ pIdeal p A, f a = 0 := fun a g => by simpa [pIdeal, z] using pm f g
theorem id3 : isEtaleModP p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem comp9 {i' : B →+* T} (h : isEtaleModP p i) (h' : isEtaleModP p i') : isEtaleModP p (i'.comp i) :=
  let ⟨f, a, b⟩ := h; let ⟨f', a', b'⟩ := h'
  ⟨f'.comp f, RingHom.Etale.stableUnderComposition f f' a a', by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, b', RingHom.comp_assoc]⟩
theorem mk_map_frobenius_eq_pow (l : Lift p φ) (i : A →+* B) (x) : mk (pIdeal p B) (i (φ x)) = mk _ (i x) ^ p := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]; exact pm i (l x)
theorem etaleModP_hom_ext (el : liftingProperty) (hp : p.Prime) (P : TorsionApproximation p B) (e : isEtaleModP p i) (Q : TorsionApproximation p T) {z z' : B →+* T} (h : z.comp i = z'.comp i)
    (h' : (mk (pIdeal p T)).comp z = (mk _).comp z') : z = z' :=
  (el p _ _ T i hp P e _ Q.2 (Ideal.mem_span_singleton_self _) (z'.comp i) ((mk _).comp z') rfl).unique ⟨h', h⟩ ⟨rfl, rfl⟩
theorem frobenius_commutes_of_etaleModP (el : liftingProperty) (hp : p.Prime) (P : TorsionApproximation p B) (e : isEtaleModP p i) (Q : TorsionApproximation p T) (l : Lift p ψ) (l' : Lift p χ)
    (c : ψ.comp i = i.comp φ) {z : B →+* T} (c' : χ.comp (z.comp i) = (z.comp i).comp φ) : χ.comp z = z.comp ψ :=
  etaleModP_hom_ext el hp P e Q (c'.trans (congrArg z.comp c).symm)
    (RingHom.ext fun x => (mk_map_frobenius_eq_pow l' (RingHom.id T) (z x)).trans (mk_map_frobenius_eq_pow l z x).symm)
theorem exists_compatible_frobenius_lift (el : liftingProperty) (hp : p.Prime) (P : TorsionApproximation p B) (e : isEtaleModP p i) (l : Lift p φ) : ∃ ψ, Lift p ψ ∧ ψ.comp i = i.comp φ :=
  let ⟨ψ, ⟨a, b⟩, _⟩ := el p _ _ B i hp P e _ P.2 (Ideal.mem_span_singleton_self _) (i.comp φ) ((frobeniusHom hp natCast_eq_zero_quotient).comp (mk _))
    (RingHom.ext fun x => (mk_map_frobenius_eq_pow l i x).symm)
  ⟨ψ, fun x => Ideal.Quotient.eq.1 ((DFunLike.congr_fun a x).trans (map_pow (mk _) x p).symm), b⟩
theorem up (ex : liftExists4) (P : TorsionApproximation p A) {f : A ⧸ pIdeal p A →+* T} (e : f.Etale) (bounds_pull : f.Finite) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (q : B →+* T) (r : T →+* B ⧸ pIdeal p B), TorsionApproximation p B ∧ isEtaleModP p i ∧ i.Finite ∧ Function.Surjective q ∧ q.comp i = f.comp (mk _) ∧
      r.comp q = mk _ := by
  obtain ⟨B, _, i, q, Q, s, k, c⟩ := ex p A T f P.1 e
  let E : (B ⧸ pIdeal p B) ≃+* T := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  have reindexRat : E.symm.toRingHom.comp q = mk _ := RingHom.ext fun x => E.symm_apply_apply (mk _ x)
  have t : (E.symm.toRingHom.comp f).comp (mk _) = (mk _).comp i := by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, reindexRat]
  exact ⟨B, _, i, q, _, Q, ⟨_, RingHom.Etale.stableUnderComposition _ _ e (.of_bijective E.symm.bijective), t⟩, finite_of_finite_mod_p i P.2 Q.2
    (t ▸ ((RingHom.Finite.of_surjective _ E.symm.surjective).comp bounds_pull).comp (.of_surjective _ Ideal.Quotient.mk_surjective)), s, c, reindexRat⟩

structure ArtinSchreierExtension (p : ℕ) (H : WeightedLieData n l) (Λ : FiniteGrowthAlgebra.AuxVar2 l) (φ : A →+* A) (u : SquareMatrix n A) (j k : ℕ) (i : A →+* B) (ψ : B →+* B) (h : SquareMatrix n B) :
    Prop where
  pad : TorsionApproximation p B
  intervalProjection2 : isEtaleModP p i
  fin : i.Finite
  ignoreExtra : Lift p ψ
  stabilizer_proj_eq_of_cond_indep : ψ.comp i = i.comp φ
  aut : isLatticeAutomorphism H Λ h
  one : tailComplementSum p j h 1
  eq : tailComplementSum p k (h.map ψ * u.map i) h
  mulVec_surjective : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 →
    ∃ f' : B →+* F, f'.comp i = f ∧ h.map f' ∈ G H ⊤ (⊤ : Subring F)
  un : ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε, TorsionApproximation p T → Lift p χ → χ.comp y = y.comp φ → isLatticeAutomorphism H Λ ε → tailComplementSum p j ε 1 →
    tailComplementSum p k (ε.map χ * u.map y) ε → ∃! z : B →+* T, z.comp i = y ∧ tailComplementSum p k (h.map z) ε
theorem map_one9 (f : A →+* B) : (1 : SquareMatrix n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem ArtinSchreierExtension.comp (el : liftingProperty) (hp : p.Prime) {u h u' h'} {i' : B →+* T} (a : ArtinSchreierExtension p H Λ φ u 0 k i ψ h) (b : ArtinSchreierExtension p H Λ ψ u' k (k + 1) i' χ h')
    (e : u' * h = h.map ψ * u.map i) : ArtinSchreierExtension p H Λ φ u 0 (k + 1) (i'.comp i) χ (h' * h.map i') := by
  have t : ∀ {S : Type} [CommRing S] {χ : S →+* S} {z : B →+* S} (ε : SquareMatrix n S), χ.comp z = z.comp ψ →
      (ε * h.map z).map χ * u.map (z.comp i) = ε.map χ * u'.map z * h.map z := fun {S} _ χ z ε c => by
    have : (h.map z).map χ = (h.map ψ).map z := Matrix.ext fun _ _ => DFunLike.congr_fun c _
    rw [Matrix.map_mul, mul_assoc, mul_assoc, ← Matrix.map_mul (f := z), e, Matrix.map_mul, this]; rfl
  refine ⟨b.pad, comp9 a.intervalProjection2 b.intervalProjection2, b.fin.comp a.fin, b.ignoreExtra, (congrArg (·.comp i) b.stabilizer_proj_eq_of_cond_indep).trans (congrArg i'.comp a.stabilizer_proj_eq_of_cond_indep),
    bounded_mul4 b.aut (map_ringHom2 a.aut _), padic_congr_zero, t h' b.stabilizer_proj_eq_of_cond_indep ▸ mul22 b.eq padic_congr_refl, fun F _ _ f z => ?_, fun S _ χ y ε P l c v _ w => ?_⟩
  · obtain ⟨f, rfl, x⟩ := a.mulVec_surjective F f z
    obtain ⟨f, rfl, x'⟩ := b.mulVec_surjective F f z
    exact ⟨f, rfl, by rw [Matrix.map_mul]; exact mul_mem x' x⟩
  obtain ⟨z, ⟨rfl, dvd_of_hat_eq_zero⟩, hRest14⟩ := a.un S χ y ε P l c v padic_congr_zero (mono24 k.le_succ w)
  have c' := frobenius_commutes_of_etaleModP el hp a.pad a.intervalProjection2 P a.ignoreExtra l a.stabilizer_proj_eq_of_cond_indep c
  have az := map_ringHom2 a.aut z
  obtain ⟨ε, v', rfl⟩ : ∃ ε', isLatticeAutomorphism H Λ ε' ∧ ε' * h.map z = ε := ⟨_, bounded_mul4 v (nonsing_inv az), nonsing_inv_mul_cancel_right _ _ (bounded_det2 az)⟩
  rw [t ε c'] at w
  obtain ⟨z', ⟨theta_mem_projective_cone, y2⟩, hZPrimeUnique⟩ := b.un S χ z ε P l c' v' (padic_congr_cancel_unit_right (bounded_det2 az) (by rw [one_mul]; exact symm14 dvd_of_hat_eq_zero)) (padic_congr_cancel_unit_right (bounded_det2 az) w)
  refine ⟨z', ⟨congrArg (·.comp i) theta_mem_projective_cone, by rw [Matrix.map_mul]; exact mul22 y2 (theta_mem_projective_cone ▸ padic_congr_refl)⟩, fun candidate ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ => ?_⟩
  rw [Matrix.map_mul] at scaled_C_zero_add_beta_le_C_zero_aux
  have o := mul22 (map23 b.one candidate) (padic_congr_refl (g := (h.map i').map candidate))
  rw [map_one9, one_mul] at o
  obtain rfl : candidate.comp i' = z := hRest14 _ ⟨x1, trans10 (symm14 o) (mono24 k.le_succ scaled_C_zero_add_beta_le_C_zero_aux)⟩
  exact hZPrimeUnique _ ⟨rfl, padic_congr_cancel_unit_right (bounded_det2 az) scaled_C_zero_add_beta_le_C_zero_aux⟩

def hyPolar (p k c : ℕ) (v : SquareMatrix n A) : SquareMatrix n A := (c : A) • 1 + (p : A) ^ k • v
theorem scaled_perturbation_map (v : SquareMatrix n A) (f : A →+* B) : (hyPolar p k c v).map f = hyPolar p k c (v.map f) := Matrix.ext fun a b => by
  simp [hyPolar, one_apply, apply_ite f]
theorem perturbation_congr_iff_mod_p (r : IsRegular (p : A)) : tailComplementSum p (k + 1) (hyPolar p k c g) (hyPolar p k c g') ↔ g.map (mk (pIdeal p A)) = g'.map (mk _) := by
  refine (forall₂_congr fun a b => ?_).trans Matrix.ext_iff
  rw [hyPolar, hyPolar, add_sub_add_left_eq_sub, ← smul_sub]
  exact (pow_mul_mem_span_succ_iff r).trans Ideal.Quotient.eq.symm
theorem rel (ex : liftExists4) (el : liftingProperty) (hp : p.Prime) (γ : IsGoodRing H A) (P : TorsionApproximation p A) (l : Lift p φ) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], SquareMatrix n T → ι → SquareMatrix n T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u₀ u₁ w : SquareMatrix n A} (hMulInv11 : u₀ * u₁ = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (p : T) = 0 → (∀ s, e T v s = 0) → ∀ s, e T (v * u₀.map y + w.map y) s = 0)
    (ms : ∀ (T : Type) [CommRing T] (y : A →+* T) v, tailComplementSum p (k + 1) (hyPolar p k c v * u.map y) (hyPolar p k c (v * u₀.map y + w.map y)))
    (xa : ∀ (T : Type) [CommRing T] (v : SquareMatrix n T), IsGoodRing H T → TorsionApproximation p T →
      (isLatticeAutomorphism H Λ ((hyPolar p k c v).map (mk (span {(p : T) ^ (k + 1)}))) ↔ ∀ s, e _ (v.map (mk (pIdeal p T))) s = 0))
    (one : ∀ (T : Type) [CommRing T], tailComplementSum p k 1 ((c : T) • (1 : SquareMatrix n T)))
    (mulVec_surjective : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 → ∃ v, (∀ s, e F v s = 0) ∧
      v.map (· ^ p) * u₀.map f + w.map f = v ∧ hyPolar p k c v ∈ G H ⊤ (⊤ : Subring F)) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : SquareMatrix n B), ArtinSchreierExtension p H Λ φ u k (k + 1) i ψ h := by
  obtain ⟨B₀, _, f, h₀, intervalProjection2, bounds_pull, x0, e0, un⟩ := exists_artinSchreier_cover hp natCast_eq_zero_quotient e nat (u := u₀.map (mk _)) (u' := u₁.map (mk _)) (w := w.map (mk _))
    (by rw [← Matrix.map_mul, hMulInv11, map_one9]) fun T _ y v => st T (y.comp (mk _)) v (natCast_eq_zero_map natCast_eq_zero_quotient y)
  obtain ⟨B, _, i, q, r, Q, et', hLiftCondition, sq, hQuotientCondition, reindexRat⟩ := up ex P intervalProjection2 bounds_pull
  obtain ⟨ψ, hPsiLift, hPsiCompat⟩ := exists_compatible_frobenius_lift el hp Q et' l
  obtain ⟨v, rfl⟩ : ∃ v : SquareMatrix n B, v.map q = h₀ := by
    choose t ht using fun a b => sq (h₀ a b)
    exact ⟨of t, Matrix.ext ht⟩
  have hMapQuotientEq : v.map (mk (pIdeal p B)) = (v.map q).map r := by rw [← reindexRat]; rfl
  obtain ⟨h, hLiftSpec, hh⟩ := exists_automorphism_lift_of_mod (γ.map i) Q ((xa B v (γ.map i) Q).2 fun s => by rw [hMapQuotientEq, nat, x0, Matrix.map_zero _ (map_zero _)])
  have hLiftStep : ∀ {T : Type} [CommRing T] {χ : T →+* T} (y : A →+* T) {ε x : SquareMatrix n T}, TorsionApproximation p T → Lift p χ → tailComplementSum p (k + 1) ε (hyPolar p k c x) →
      (tailComplementSum p (k + 1) (ε.map χ * u.map y) ε ↔ (x.map (mk (pIdeal p T))).map (· ^ p) * u₀.map ((mk _).comp y) + w.map ((mk _).comp y) =
        x.map (mk _)) := fun {T} _ χ y ε x P l a => by
    have b := trans10 (mul22 (scaled_perturbation_map x χ ▸ map23 a χ) padic_congr_refl) (ms T y _)
    have : (x.map χ).map (mk (pIdeal p T)) = (x.map (mk (pIdeal p T))).map (· ^ p) := Matrix.ext fun _ _ => mk_map_frobenius_eq_pow l (RingHom.id T) _
    rw [iff_map_mk_eq, iff_map_mk_eq.1 b, iff_map_mk_eq.1 a, ← iff_map_mk_eq, perturbation_congr_iff_mod_p P.1, Matrix.map_add _ (map_add _), Matrix.map_mul, this]; rfl
  refine ⟨B, _, i, ψ, h, Q, et', hLiftCondition, hPsiLift, hPsiCompat, hLiftSpec, trans10 (mono24 k.le_succ hh) (trans10 (iff_exists_smul.2 ⟨v, rfl⟩) (symm14 (one B))),
    (hLiftStep i Q hPsiLift hh).2 ?_, fun F _ _ y z => ?_, fun T _ χ y ε Q' l' _ a o b => ?_⟩
  · have := map_artinSchreier_comp (u := u₀) (w := w) (y := f.comp (mk _)) e0 r
    rwa [← hQuotientCondition, ← RingHom.comp_assoc, reindexRat, ← hMapQuotientEq] at this
  · obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, hXCompat⟩ := mulVec_surjective F y z
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := un F (Ideal.Quotient.lift _ y (map_eq_zero_of_mem z y)) x x1 scaled_C_zero_add_beta_le_C_zero_aux
    exact ⟨s.comp q, by rw [RingHom.comp_assoc, hQuotientCondition, ← RingHom.comp_assoc, s1]; rfl,
      by rw [map_eq_of_congr_succ_char_p hh z, scaled_perturbation_map]; exact (congrArg (hyPolar p k c) s2).symm ▸ hXCompat⟩
  obtain ⟨x, rfl⟩ : ∃ x, ε = hyPolar p k c x := iff_exists_smul.1 (trans10 o (one T))
  obtain ⟨s, ⟨s1, s2⟩, hUnique⟩ := un _ (Ideal.quotientMap _ y (pm y)) _ ((xa T x (γ.map y) Q').1 (map_ringHom2 a _)) ((hLiftStep y Q' l' padic_congr_refl).1 b)
  obtain ⟨z, ⟨hZLift, dvd_of_hat_eq_zero⟩, hRest14⟩ := el p _ _ T i hp Q et' _ Q'.2 (Ideal.mem_span_singleton_self _) y (s.comp q)
    (by rw [RingHom.comp_assoc, hQuotientCondition, ← RingHom.comp_assoc, s1]; rfl)
  have t : ∀ z : B →+* T, tailComplementSum p (k + 1) (h.map z) (hyPolar p k c x) ↔ v.map ((mk (pIdeal p T)).comp z) = x.map (mk _) := fun z => by
    rw [iff_map_mk_eq, iff_map_mk_eq.1 (map23 hh z), ← iff_map_mk_eq, scaled_perturbation_map, perturbation_congr_iff_mod_p Q'.1]; rfl
  refine ⟨z, ⟨dvd_of_hat_eq_zero, (t z).2 (by rw [hZLift]; exact s2)⟩, fun z' ⟨theta_mem_projective_cone, y2⟩ => hRest14 _ ⟨?_, theta_mem_projective_cone⟩⟩
  have m : ((Ideal.quotientMap _ z' (pm z')).comp r).comp q = (mk (pIdeal p T)).comp z' := by rw [RingHom.comp_assoc, reindexRat]; rfl
  rw [← m, hUnique ((Ideal.quotientMap _ z' (pm z')).comp r) ⟨Ideal.Quotient.ringHom_ext ?_, (congrArg (fun f : B →+* _ => v.map f) m).trans ((t z').1 y2)⟩]
  rw [RingHom.comp_assoc, ← hQuotientCondition, ← RingHom.comp_assoc, m, RingHom.comp_assoc, theta_mem_projective_cone]; rfl

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
