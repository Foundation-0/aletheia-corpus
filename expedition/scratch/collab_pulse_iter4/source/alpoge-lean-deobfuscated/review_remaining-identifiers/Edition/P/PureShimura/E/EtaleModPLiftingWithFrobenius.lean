/- Reading edition
Proves lifting properties for ring maps that are étale modulo p over p-adically complete
rings, producing extensions carrying a Frobenius lift compatible with a given étale map on
residue rings.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.P.PadicFormalLiftsAndEtaleResidueFields
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ramanujanIdentities
open LatticeModel
open Ideal.Quotient (mk mk_surjective)

variable {p : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
theorem ignoreExtra (el : liftingProperty) (hp : p.Prime) (h : TorsionApproximation p S) {η : R →+* S} (e : isEtaleModP p η) : HasCompatibleGaloisLift p η :=
  padicLift_of_quotient_lifts fun B _ c => el p R S B η hp h e _ c (Ideal.mem_span_singleton_self _)

theorem etaleModP_of_surjective_quotient {η : R →+* S} {q : S →+* K} (s : Function.Surjective q) (k : RingHom.ker q = pIdeal p S) {f : R ⧸ pIdeal p R →+* K} (e : f.Etale)
    (c : q.comp η = f.comp (mk _)) : isEtaleModP p η :=
  etale_quotient_transfer_of_ker_eq mk_surjective mk_surjective rfl s mk_surjective (k.trans Ideal.mk_ker.symm) ⟨f, e, c.symm⟩

theorem up (el : liftingProperty) (ex : liftExists4) (hp : p.Prime) (h : TorsionApproximation p R) {φ : R →+* R} (l : Lift p φ) {f : R ⧸ pIdeal p R →+* K} (e : f.Etale) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : R →+* T) (q : T →+* K), IsFrobeniusLiftExtension p φ ψ i ∧ Function.Surjective q ∧
      RingHom.ker q = pIdeal p T ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨T, _, i, q, pa, s, k, c⟩ := ex p R K f h.1 e
  obtain ⟨ψ, a, b⟩ := energy hp (ignoreExtra el hp pa (etaleModP_of_surjective_quotient s k e c)) s k pa.2 l
  exact ⟨T, _, ψ, i, q, ⟨pa, k ▸ RingHom.ker_isMaximal_of_surjective q s, a, b, etaleModP_of_surjective_quotient s k e c⟩, s, k, c⟩

theorem exists_poly_derivation_extends (el : liftingProperty) (ex : liftExists4) : FrobeniusLiftStatement2 := by
  refine ⟨fun p R S O _ _ _ η hp pa hLocalCase φ x Q o hq h => ?_, fun p O S _ _ φ ψ i u hp o a h => ?_⟩
  · have := o.2.1
    let := Ideal.Quotient.field (pIdeal p O)
    obtain ⟨f, e, c⟩ := id hLocalCase
    have hKerCompEq : RingHom.ker ((mk (pIdeal p O)).comp x) = (pIdeal p O).comap x := by rw [← RingHom.comap_ker, Ideal.mk_ker]
    obtain ⟨K, _, i₀, y₀, e₀, c₀, rfl⟩ := exists_etale_field_point_of_mod_etale e c ((mk (pIdeal p O)).comp x) Q (h.trans hKerCompEq.symm) (fun _ u => hKerCompEq.ge (map_mem_span_natCast x u))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [← map_natCast η]; exact h.ge (map_mem_span_natCast x (Ideal.mem_span_singleton_self _))))
    obtain ⟨T, _, ψ, i, q, u, s, k, d⟩ := up el ex hp o.1 o.2.2.1 e₀
    obtain ⟨y, ⟨rfl, y2⟩, -⟩ := ignoreExtra el hp pa hLocalCase q s k u.1.2 (i.comp x) y₀ (by rw [c₀, ← RingHom.comp_assoc, ← d]; rfl)
    exact ⟨T, _, ψ, i, y, u, y2, by rw [← k, RingHom.comap_ker]⟩
  have := o.2.1
  have := a.2.1
  let := Ideal.Quotient.field (pIdeal p O)
  let := Ideal.Quotient.field (pIdeal p S)
  refine dual_apply_sum_mul_eval i o.1.2.toIsPrecomplete (by rw [map_natCast]; exact a.1.2.toIsHausdorff) {u | ∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T),
    IsFrobeniusLiftExtension p ψ χ γ → IsFrobeniusLiftExtension p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u} (fun ⟨u, h⟩ => ?_) ⟨u, h⟩
  obtain ⟨f, e, c⟩ := a.2.2.2.2
  have l := ignoreExtra el hp a.1 a.2.2.2.2
  obtain ⟨b, hb⟩ : mk _ u ∈ f.range := by
    by_contra n
    obtain ⟨K, _, i₀, y₀, e₁, e₂, c₀, ne⟩ := eq_zero_of_zsmul_eq_zero e n
    obtain ⟨T, _, χ, γ, q, v, s, k, d⟩ := up el ex hp a.1 a.2.2.1 e₁
    obtain ⟨γ', ⟨g1, g2⟩, -⟩ := l q s k v.1.2 (γ.comp i) (y₀.comp (mk _)) (by
      rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, c₀, RingHom.comp_assoc, c, ← RingHom.comp_assoc, ← d]; rfl)
    have w : (χ.comp γ').comp i = (γ'.comp ψ).comp i := by
      rw [RingHom.comp_assoc, g2, ← RingHom.comp_assoc, v.2.2.2.1, RingHom.comp_assoc, RingHom.comp_assoc, a.2.2.2.1,
        ← RingHom.comp_assoc, ← RingHom.comp_assoc, g2]
    exact ne ((RingHom.congr_fun d u).symm.trans ((congrArg q (h T χ γ γ' v
      ⟨v.1, v.2.1, v.2.2.1, stabilizer_proj_eq_of_cond_indep l v.1.2 a.2.2.1 v.2.2.1 w, etaleModP_of_surjective_quotient s k e₂ g1⟩ g2.symm)).trans (RingHom.congr_fun g1 u)))
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨v, hSpanWitness⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hb.symm.trans (RingHom.congr_fun c b)))
  refine ⟨b, ⟨v, fun T _ χ γ γ' g g' t => g.1.1.left ?_⟩, by rw [map_natCast]; exact eq_add_of_sub_eq' hSpanWitness⟩
  have t1 := congrArg γ hSpanWitness
  have t2 := congrArg γ' hSpanWitness
  have hGammaAgree : γ (i b) = γ' (i b) := RingHom.congr_fun t b
  simp only [map_sub, map_mul, map_natCast] at t1 t2
  change (p : T) * _ = p * _
  rw [← t1, ← t2, hGammaAgree, h T χ γ γ' g g' t]

end PureShimura2.FrobeniusChartsAndTransfer.ramanujanIdentities
