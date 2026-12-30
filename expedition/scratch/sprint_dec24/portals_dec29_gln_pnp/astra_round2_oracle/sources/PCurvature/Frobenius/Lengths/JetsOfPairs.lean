import PCurvature.Frobenius.Lengths.VanishingOrder

noncomputable section
namespace PCurvatureTheory.Frob.Lengths
open Polynomial Matrix Conjugate
open scoped PowerSeries
variable {R R' ι κ : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] {N W : ℕ}

def tay (α : R) : R[X] →+* R⟦X⟧ := ser.comp (taylorAlgHom α)

theorem coeff_tay (α : R) (a : R[X]) (k : ℕ) : (tay α a).coeff k = (taylor α a).coeff k := coeff_coe _ _

@[simp] theorem tay_C (α c : R) : tay α (C c) = .C c := by simp [tay, ser_apply]

@[simp] theorem map_tay (f : R →+* R') (α : R) (a : R[X]) : (tay α a).map f = tay (f α) (a.map f) := by simp [tay]

def jet (N : ℕ) : Matrix ι ι R⟦X⟧ →+* Matrix ι ι (R⟦X⟧ ⧸ Ideal.span {(.X : R⟦X⟧) ^ N}) := (Ideal.Quotient.mk _).mapMatrix

theorem jet_eq {J J' : Matrix ι ι R⟦X⟧} : jet N J = jet N J' ↔ ∀ i j, .X ^ N ∣ J i j - J' i j := by
  simp [jet, ← Matrix.ext_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem jet_eq_coeff {J J' : Matrix ι ι R⟦X⟧} : jet N J = jet N J' ↔ ∀ i j, ∀ k < N, (J i j).coeff k = (J' i j).coeff k := by
  simp [jet_eq, PowerSeries.X_pow_dvd_iff, sub_eq_zero]

variable (R ι) in
@[ext] structure Data where
  α : R
  (Y Z : Bool → Matrix ι ι R⟦X⟧)
  unit (b) : IsUnit (Z b)

namespace Data
variable (D : Data R ι) (f : R →+* R') {b : Bool}

@[simps] def map : Data R' ι :=
  ⟨f D.α, fun b => (D.Y b).map (PowerSeries.map f), fun b => (D.Z b).map (PowerSeries.map f), fun b => (D.unit b).map (PowerSeries.map f).mapMatrix⟩

theorem map_flat (h : Matrix ι ι R[X]) :
    (h.map (tay D.α) * D.Z b).map (PowerSeries.map f) = (h.map (Polynomial.map f)).map (tay (D.map f).α) * (D.map f).Z b := by
  rw [Matrix.map_mul]; simp [Function.comp_def]

def sect (b : Bool) (N : ℕ) : Matrix ι ι R⟦X⟧ →ₗ[R] Matrix ι ι R[X] := (taylor (-D.α) ∘ₗ PowerSeries.trunc N).mapMatrix ∘ₗ .mulRight R (D.Z b)⁻¹

theorem sect_eq {J h} : D.sect b N J = h ↔ (∀ i j, (h i j).degree < N) ∧ jet N (h.map (tay D.α) * D.Z b) = jet N J := by
  have (y : R⟦X⟧) (a : R[X]) : taylor (-D.α) (y.trunc N) = a ↔ a.degree < N ∧ ∀ k < N, (tay D.α a).coeff k = y.coeff k := by
    rw [← (taylor_injective D.α).eq_iff, taylor_taylor, add_neg_cancel, taylor_zero, ← degree_taylor a D.α, degree_lt_iff_coeff_zero, Polynomial.ext_iff]
    simp only [PowerSeries.coeff_trunc, coeff_tay]
    grind
  conv_rhs => rw [← nonsing_inv_mul_cancel_right (D.Z b) J ((isUnit_iff_isUnit_det _).1 (D.unit b)), map_mul, map_mul, ((D.unit b).map _).mul_left_inj]
  simp only [jet_eq_coeff, ← forall_and]
  exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => this _ _)

theorem degree_sect (J i j) : (D.sect b N J i j).degree < N := (D.sect_eq.1 rfl).1 i j

theorem jet_sect (J) : jet N ((D.sect b N J).map (tay D.α) * D.Z b) = jet N J := (D.sect_eq.1 rfl).2

theorem sect_map (J : Matrix ι ι R⟦X⟧) : (D.map f).sect b N (J.map (PowerSeries.map f)) = (D.sect b N J).map (Polynomial.map f) := by
  rw [sect_eq, ← map_flat, jet_eq_coeff]
  exact ⟨fun i j => degree_map_le.trans_lt (D.degree_sect J i j), fun i j k l => congr(f $(jet_eq_coeff.1 (D.jet_sect J) i j k l))⟩

def vec (N W : ℕ) : (κ → Matrix ι ι R⟦X⟧) →ₗ[R] (κ ⊕ κ) × Fin W → R where
  toFun J x := (pair (D.sect x.1.isRight N (J (x.1.elim id id))) (D.Y x.1.isRight)).coeff x.2
  map_add' _ _ := by ext; simp [pair_eq, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [pair_eq, ser_apply, Finset.mul_sum]

theorem vec_apply (J : κ → Matrix ι ι R⟦X⟧) (x) :
    D.vec N W J x = (pair (D.sect x.1.isRight N (J (x.1.elim id id))) (D.Y x.1.isRight)).coeff x.2 := rfl

theorem vec_map (J : κ → Matrix ι ι R⟦X⟧) (x) : (D.map f).vec N W (fun l => (J l).map (PowerSeries.map f)) x = f (D.vec N W J x) := by
  rw [vec_apply, vec_apply, sect_map, ← PowerSeries.coeff_map]
  congr 1
  simp [pair_eq]

theorem vec_congr {J J' : κ → Matrix ι ι R⟦X⟧} (h : ∀ l, jet N (J l) = jet N (J' l)) : D.vec N W J = D.vec N W J' := by
  ext x
  rw [vec_apply, vec_apply, D.sect_eq.2 ⟨D.degree_sect _, (D.jet_sect _).trans (h _)⟩]

variable [Algebra ℚ R] [Algebra ℚ R']

def ofSys (S T : Sys R ι) (α : R) (hS : IsUnit (S.q.eval α)) (hT : IsUnit (T.q.eval α)) : Data R ι :=
  ⟨α, fun b => (cond b T S).fund, fun b => (cond b (T.shift α hT) (S.shift α hS)).fund, fun _ => Sys.isUnit_fund _⟩

theorem pairs_eq {K : Type} [Field K] [NumberField K] {S T : Sys K ι} {α : K} (hS hT) : pairs κ S T α N W = ((ofSys S T α hS hT).vec N W).range := by
  set D := ofSys S T α hS hT
  refine le_antisymm (Submodule.span_le.2 fun v ⟨_, _, H⟩ => ?_) ?_
  · choose h h' a e using H
    refine ⟨fun l => flatAt T α hT (h' l), funext ?_⟩
    rintro ⟨l | l, k⟩
    · exact congr((pair $((D.sect_eq (b := false)).2 ⟨fun i j => (a l i j).1, jet_eq.2 fun i j => (a l i j).2.2⟩) _).coeff k).trans (e l k).1.symm
    · exact congr((pair $((D.sect_eq (b := true)).2 ⟨fun i j => (a l i j).2.1, rfl⟩) _).coeff k).trans (e l k).2.symm
  · rintro _ ⟨J, rfl⟩
    exact Submodule.subset_span ⟨hS, hT, fun l => ⟨D.sect false N (J l), D.sect true N (J l), fun i j => ⟨D.degree_sect _ i j, D.degree_sect _ i j,
      jet_eq.1 ((D.jet_sect (b := false) _).trans (D.jet_sect (b := true) _).symm) i j⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

end Data
end PCurvatureTheory.Frob.Lengths
