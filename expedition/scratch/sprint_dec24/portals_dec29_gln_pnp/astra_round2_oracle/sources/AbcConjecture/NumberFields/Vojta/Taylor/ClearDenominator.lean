module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.SharpDiscriminant.Rat (Jet RationalSystemLocalFacts Clear)

theorem clearRingOf : ClearRingOf := by
  intro tools p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hdeg, -, hev⟩ := (tools p K n).2.2.2.2 k R hn hR
  refine ⟨R', hdeg, ?_⟩
  let u : Pt p (Option ζ) (Jet K n (Option ζ)) := uni p (fun _ : Option ζ => n) K
  let Y : Pt p ζ (Jet K n (Option ζ)) := fun w => u (some w)
  let x' : Pt p (Option ζ) (Jet K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : Var fun _ : Option ζ => n) := by
    simp [u, uni, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (Jet K n (Option ζ))) :=
      ((algebraMap (Jet K n (Option ζ)) (FractionRing (Jet K n (Option ζ)))).comp
        (algebraMap K (Jet K n (Option ζ)))).toAlgebra
    let φ : Jet K n (Option ζ) →ₐ[K] FractionRing (Jet K n (Option ζ)) :=
      { algebraMap (Jet K n (Option ζ)) (FractionRing (Jet K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (Jet K n (Option ζ)) (FractionRing (Jet K n (Option ζ))) h
    have e0 :
        (Pt.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (Pt.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, Pt.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) x' (some w) =
        Pt.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) x' none *
          Pt.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) (x' none) *
          WittVector.map (φ : Jet K n (Option ζ) →+* FractionRing (Jet K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [map_ev, hev _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, map_ev]
  intro S _ _ x y
  let z : Pt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : Jet K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_map_uni (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [map_ev, map_mul, map_pow, map_pow, map_ev] at h1
  have e1 : ev K _ (Pt.map (ψ : Jet K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : Jet K n (Option ζ) →ₐ[K] S => f R') (ev_congr fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : Jet K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : Jet K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (Pt.map (ψ : Jet K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : Jet K n ζ →ₐ[K] S => f R) (ev_congr fun w => hu (some w))
  have e3 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_X z _
  rw [e1, e2, e3] at h1
  exact h1

end AbcNumberFields.V.Taylor
