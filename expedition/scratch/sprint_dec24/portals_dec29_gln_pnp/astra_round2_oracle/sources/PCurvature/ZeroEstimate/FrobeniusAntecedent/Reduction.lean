import PCurvature.ZeroEstimate.Order.Main
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Over

noncomputable section
namespace PCurvatureTheory.Zero.Antecedent
open MvPolynomial IsLocalRing Module Function
variable {F τ : Type} [Field F] {O : ValuationSubring F} {Λ : Subalgebra O (MvPolynomial τ F)} {I : Ideal (MvPolynomial τ F)} {k : ℕ}

theorem mem_vars {x : MvPolynomial τ F} : x ∈ idealOfVars τ F ↔ x.constantCoeff = 0 := by
  simpa [constantCoeff_eq, Finsupp.degree_eq_zero_iff] using mem_pow_idealOfVars_iff' 1 x

structure Model (Λ : Subalgebra O (MvPolynomial τ F)) : Prop where
  fg : Λ.FG
  var (t) : X t ∈ Λ
  point (x : Λ) : x.1.constantCoeff ∈ O

variable (Λ I) in
def image : Λ →ₐ[O] MvPolynomial τ F ⧸ I := (Ideal.Quotient.mkₐ O I).comp Λ.val

theorem image_eq_zero {x : Λ} : image Λ I x = 0 ↔ x.1 ∈ I := Ideal.Quotient.eq_zero_iff_mem

namespace Model
variable (h : Model Λ)

def value : Λ →ₐ[O] O :=
  { (constantCoeff.comp Λ.val.toRingHom).codRestrict O h.point with commutes' := fun c => Subtype.ext (constantCoeff_C τ c.1) }

theorem sub_value (x : Λ) : (x - algebraMap O Λ (h.value x)).1 ∈ idealOfVars τ F :=
  mem_vars.2 (show constantCoeff (x.1 - C x.1.constantCoeff) = 0 by simp)

include h in
theorem finite (hk : idealOfVars τ F ^ k ≤ I) : (image Λ I).range.toSubmodule.FG := by
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top Λ).2 h.fg
  rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin]
  refine fg_adjoin_of_finite (s.finite_toSet.image _) ?_
  rintro _ ⟨x, -, rfl⟩
  have : IsIntegral O (image Λ I (x - algebraMap O Λ (h.value x))) := .of_pow k.succ_pos <| by
    rw [pow_succ, ← map_pow, image_eq_zero.2 (hk (Ideal.pow_mem_pow (h.sub_value x) k)), zero_mul]
    exact isIntegral_zero
  simpa only [map_sub, AlgHom.commutes, sub_add_cancel] using this.add (isIntegral_algebraMap (x := h.value x))

end Model

structure Reduction (h : Model Λ) (I : Ideal (MvPolynomial τ F)) (R : Type) [CommRing R] [Algebra O R] [Algebra (ResidueField O) R] where
  point : R →ₐ[ResidueField O] ResidueField O
  π : Λ →ₐ[O] R
  onto : Surjective π
  point_eq (x) : point (π x) = residue O (h.value x)
  ker : RingHom.ker π = I.comap Λ.val ⊔ (maximalIdeal O).map (algebraMap O Λ)

theorem exists_reduction (h : Model Λ) (hI : I ≤ idealOfVars τ F) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (_ : Algebra (ResidueField O) R) (_ : IsScalarTower O (ResidueField O) R), Nonempty (Reduction h I R) := by
  let J := I.comap Λ.val ⊔ (maximalIdeal O).map (algebraMap O Λ)
  let a : Algebra (ResidueField O) (Λ ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap (p := maximalIdeal O) (P := J) (Ideal.map_le_iff_le_comap.1 le_sup_right)
  have le : J ≤ RingHom.ker ((residue O).comp h.value.toRingHom) := by
    refine sup_le (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => by simpa using hc)
    simp [show h.value x = 0 from Subtype.ext (mem_vars.1 (hI hx))]
  refine ⟨Λ ⧸ J, inferInstance, inferInstance, a, .of_algebraMap_eq fun _ => rfl, ⟨⟨Ideal.Quotient.lift J _ le, fun c => ?_⟩, Ideal.Quotient.mkₐ O J,
    Ideal.Quotient.mk_surjective, fun _ => rfl, Ideal.mk_ker⟩⟩
  obtain ⟨c, rfl⟩ := residue_surjective c
  exact congrArg (residue O) (h.value.commutes c)

namespace Reduction
variable {R : Type} [CommRing R] [Algebra O R] [Algebra (ResidueField O) R] [IsScalarTower O (ResidueField O) R] {h : Model Λ} (ρ : Reduction h I R)
set_option linter.unusedSectionVars false

theorem eq_zero {x : Λ} (hx : x.1 ∈ I) : ρ.π x = 0 := ρ.ker.ge (Ideal.mem_sup_left hx)

theorem const (c : O) : ρ.π (algebraMap O Λ c) = algebraMap _ R (residue O c) := (ρ.π.commutes c).trans (IsScalarTower.algebraMap_apply _ _ _ c)

theorem exists_lift {i : ℕ} {y : R} (hy : y ∈ RingHom.ker ρ.point ^ i) : ∃ x : Λ, x.1 ∈ idealOfVars τ F ^ i ∧ ρ.π x = y := by
  have : RingHom.ker ρ.point ≤ ((idealOfVars τ F).comap Λ.val).map ρ.π := fun y hy => by
    obtain ⟨x, rfl⟩ := ρ.onto y
    convert Ideal.mem_map_of_mem (I := (idealOfVars τ F).comap Λ.val) ρ.π (x := x - algebraMap O Λ (h.value x)) (h.sub_value x) using 1
    rw [map_sub, const, ← ρ.point_eq, RingHom.mem_ker.1 hy, map_zero, sub_zero]
  replace hy := Ideal.pow_right_mono this i hy
  rw [← Ideal.map_pow] at hy
  obtain ⟨x, hx, e⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.onto).1 hy
  exact ⟨x, Ideal.le_comap_pow Λ.val i hx, e⟩

theorem nilpotent (hk : idealOfVars τ F ^ k ≤ I) : IsNilpotent (RingHom.ker ρ.point) :=
  ⟨k, eq_bot_iff.2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := ρ.exists_lift hy
    exact ρ.eq_zero (hk hx)⟩

include ρ in
theorem finite (hk : idealOfVars τ F ^ k ≤ I) : Module.Finite (ResidueField O) R := by
  have : Module.Finite O (image Λ I).range := Module.Finite.iff_fg.2 (h.finite hk)
  have le : RingHom.ker (image Λ I).rangeRestrict.toRingHom ≤ RingHom.ker ρ.π.toRingHom := fun x hx => ρ.eq_zero (image_eq_zero.1 (congrArg Subtype.val hx))
  have onto := (image Λ I).rangeRestrict_surjective
  have : Module.Finite O R := .of_surjective (AlgHom.liftOfSurjective _ onto ρ.π le).toLinearMap (AlgHom.liftOfSurjective_surjective _ onto _ le ρ.onto)
  exact .of_restrictScalars_finite O _ _

theorem finrank_le (hk : idealOfVars τ F ^ k ≤ I) {i : ℕ} {J : Ideal (MvPolynomial τ F)} (le : I ≤ J) (hi : idealOfVars τ F ^ i ≤ J) :
    finrank F (MvPolynomial τ F ⧸ J) ≤ finrank (ResidueField O) (R ⧸ RingHom.ker ρ.point ^ i) := by
  have := ρ.finite hk
  let θ := (Ideal.Quotient.mkₐ O (RingHom.ker ρ.point ^ i)).comp ρ.π
  have b := finBasis (ResidueField O) (R ⧸ RingHom.ker ρ.point ^ i)
  choose x hx using fun j => (show Surjective θ from Ideal.Quotient.mk_surjective.comp ρ.onto) (b j)
  have span : (image Λ J).range.toSubmodule ≤ .span O (Set.range fun j => image Λ J (x j)) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (h.finite hi) (maximalIdeal_le_jacobson _) ?_
    rintro _ ⟨y, rfl⟩
    choose c hc using fun j => residue_surjective (b.repr (θ y) j)
    have : θ (y - ∑ j, c j • x j) = 0 := by
      rw [map_sub, sub_eq_zero, map_sum, ← b.sum_repr (θ y)]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hx, ← hc]; exact algebraMap_smul _ _ _
    obtain ⟨z, hz, e⟩ := ρ.exists_lift (Ideal.Quotient.eq_zero_iff_mem.1 this)
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.1 (ρ.ker.le ((RingHom.sub_mem_ker_iff ρ.π).2 e.symm))
    replace e := congrArg (image Λ J) e
    rw [map_add, map_sub, map_sub, image_eq_zero.2 (le hv), image_eq_zero.2 (hi hz), zero_add, sub_zero, map_sum] at e
    refine Submodule.mem_sup.2 ⟨_, sum_mem fun j _ => ?_, _, ?_, add_eq_of_eq_sub' e⟩
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · have := Submodule.mem_map_of_mem (f := (image Λ J).toLinearMap) ((Ideal.smul_top_eq_map (S := Λ) (maximalIdeal O)).ge hw)
      rwa [Submodule.map_smul'', Submodule.map_top] at this
  refine (finrank_le_of_span_eq_top (v := fun j => image Λ J (x j)) (eq_top_iff.2 ?_)).trans (Fintype.card_fin _).le
  rintro y -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective F J y
  induction y using MvPolynomial.induction_on' with
  | add y z hy hz => exact map_add (Ideal.Quotient.mkₐ F J) y z ▸ add_mem hy hz
  | monomial α c =>
    rw [monomial_eq, ← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.span_subset_span O F _ (span ⟨⟨_, prod_mem fun t _ => pow_mem (h.var t) _⟩, rfl⟩))

theorem independent {σ α : Type} [Fintype σ] {v : σ → α → Λ} (ind : LinearIndependent (ResidueField O) fun s a => ρ.π (v s a))
    (ℓ : σ → F) (e : ∀ a, ∑ s, ℓ s • (v s a).1 ∈ I) (s : σ) : ℓ s = 0 := by
  have : Nonempty σ := ⟨s⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun s => O.valuation (ℓ s)
  choose c hc using fun s => (O.valuation_le_iff _ _).1 (hm s)
  by_contra ne
  have m0 : ℓ m ≠ 0 := fun h => ne (by rw [← hc, h, mul_zero])
  have := Fintype.linearIndependent_iff.1 ind (fun s => residue O (c s)) (funext fun a => ?_) m
  · simp [show c m = 1 from Subtype.ext (by simpa [m0] using hc m)] at this
  refine Eq.trans ?_ (ρ.eq_zero (x := ∑ s, c s • v s a) ?_)
  · rw [Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul]; exact algebraMap_smul (ResidueField O) (c s) (ρ.π (v s a))
  · convert I.smul_of_tower_mem (ℓ m)⁻¹ (e a) using 1
    rw [Finset.smul_sum, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_smul, ← hc s, mul_comm, mul_inv_cancel_right₀ m0]; rfl

end Reduction
end PCurvatureTheory.Zero.Antecedent
