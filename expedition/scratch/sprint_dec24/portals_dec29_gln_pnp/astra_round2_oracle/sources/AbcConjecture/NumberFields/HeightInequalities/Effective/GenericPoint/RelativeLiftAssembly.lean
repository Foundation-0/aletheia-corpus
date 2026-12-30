module
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Effective.SharpAdjoin
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffSharp

namespace RelativeLiftOfParts

theorem eval₂_aeval_elim {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem map_aeval_elim {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem offJac_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    offJac T (fun i => map ψ (ρ i)) = map ψ (offJac T ρ) := by
  unfold offJac
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end RelativeLiftOfParts

open RelativeLiftOfParts in
theorem relativeLiftOfParts : RelativeLiftOfParts := by
  intro hdet hdown hlift K F π ι _ _ _ _ _ z p T ρ x hp hclos het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let ρA : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hval : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, Point.val, hp k]
  have hmap : (fun i => map z.φ (ρA i)) = fun i => Adjunction.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [ρA, map_aeval_elim, hval, Adjunction.subst]
  have haeval : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (ρA i) = aeval x (Adjunction.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hmap i, haeval]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, ρA i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hjac : offJac T ρA ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← haeval, ← offJac_map, hmap] at h
    exact hdet ι F F T _ x het h
  obtain ⟨q, hq, hqP, hqρ, hqT⟩ := hdown ι z.A T ρA P hPprime hmem hjac
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzero, hind, hadj⟩ := hlift K F ι z T x q hq hclos hqP hqT
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzero (ρA i) (hqρ i hi)
  rwa [eval₂_aeval_elim] at h

end AbcNumberFields.Extra.Effective.SharpAdjoin
