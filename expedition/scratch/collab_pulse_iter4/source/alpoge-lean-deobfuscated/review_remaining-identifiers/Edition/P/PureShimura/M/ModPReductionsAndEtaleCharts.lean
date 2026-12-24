/- Reading edition
Develops mod-p reduction maps, étaleness modulo p and its composition, adic completeness
from nilpotent p, divisibility by prime p, and transitivity of chart morphisms.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.F.FrobeniusLiftsOnPowerSeries
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.AuxiliaryHypothesis
open MvPowerSeries LatticeModel LatticeModel.AuxiliaryHypothesis
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {R S T R' S' W : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S'] [CommRing W]

variable (p) in
def IsReductionModP (q : R →+* R') : Prop := Function.Surjective q ∧ ∀ x, q x = 0 ↔ (p : R) ∣ x
variable (p R) in
abbrev reductionModP : R →+* R ⧸ pIdeal p R := Ideal.Quotient.mk _
theorem isModPReduction_mk : IsReductionModP p (reductionModP p R) := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton⟩
theorem IsReductionModP.exists_quotient_equiv {q : R →+* R'} (h : IsReductionModP p q) : ∃ e : (R ⧸ pIdeal p R) ≃+* R', ∀ x, e (reductionModP p R x) = q x :=
  ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => mem_span_singleton.trans (h.2 x).symm)).trans
    (RingHom.quotientKerEquivOfSurjective h.1), fun _ => rfl⟩
theorem IsReductionModP.eq {q : R →+* R'} (h : IsReductionModP p q) {a b : R} : q a = q b ↔ (p : R) ∣ a - b := by rw [← h.2, map_sub, sub_eq_zero]
theorem IsReductionModP.natCast_eq_zero2 {q : R →+* R'} (h : IsReductionModP p q) : (p : R') = 0 := by rw [← map_natCast q, h.2]
theorem IsReductionModP.branchSelector {q : R →+* R'} (h : IsReductionModP p q) (g : R →+* T) (h0 : (p : T) = 0) : ∃ g' : R' →+* T, g'.comp q = g :=
  ⟨_, q.liftOfSurjective_comp h.1 ⟨g, fun x hx => by
    obtain ⟨y, rfl⟩ := (h.2 x).1 hx
    rw [RingHom.mem_ker, map_mul, map_natCast, h0, zero_mul]⟩⟩
theorem IsReductionModP.tensorEval {q : R →+* R'} (h : IsReductionModP p q) : IsReductionModP p (MvPowerSeries.map (σ := Fin m) q) := by
  refine ⟨fun f => ?_, fun f => by simp only [natCast_dvd_iff_coeff, MvPowerSeries.ext_iff, coeff_map, map_zero, h.2]⟩
  choose u hu using fun d => h.1 (coeff d f)
  obtain ⟨g, hg⟩ := exists_of_coeff u
  exact ⟨g, MvPowerSeries.ext fun d => by rw [coeff_map, hg, hu]⟩
theorem IsReductionModP.right_base_of_compatible_forms {σ : Type} {q : R →+* R'} (h : IsReductionModP p q) : IsReductionModP p (MvPolynomial.map (σ := σ) q) :=
  ⟨MvPolynomial.map_surjective q h.1, fun f => by
    simp only [← map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.C_dvd_iff_dvd_coeff, MvPolynomial.ext_iff,
      MvPolynomial.coeff_map, ← h.2]
    rfl⟩
theorem modEtale_iff_exists_etale {q : R →+* R'} {q' : S →+* S'} (h : IsReductionModP p q) (h' : IsReductionModP p q') {η : R →+* S} :
    isEtaleModP p η ↔ ∃ f : R' →+* S', f.Etale ∧ f.comp q = q'.comp η := by
  obtain ⟨e, he⟩ := h.exists_quotient_equiv
  obtain ⟨e', hERight⟩ := h'.exists_quotient_equiv
  have c := @RingHom.Etale.stableUnderComposition
  constructor <;> rintro ⟨f, a, b⟩
  · refine ⟨_, c _ e'.toRingHom (c e.symm.toRingHom f (.of_bijective e.symm.bijective) a) (.of_bijective e'.bijective),
      RingHom.ext fun x => ?_⟩
    show e' (f (e.symm (q x))) = q' (η x)
    rw [← he, e.symm_apply_apply, ← hERight]; exact congrArg e' (RingHom.congr_fun b x)
  · refine ⟨_, c _ e'.symm.toRingHom (c e.toRingHom f (.of_bijective e.bijective) a) (.of_bijective e'.symm.bijective),
      RingHom.ext fun x => ?_⟩
    show e'.symm (f (e (reductionModP p R x))) = reductionModP p S (η x)
    rw [he, RingEquiv.symm_apply_eq, hERight]; exact RingHom.congr_fun b x
theorem modEtale_comp {η : R →+* S} {ζ : S →+* T} (a : isEtaleModP p η) (b : isEtaleModP p ζ) : isEtaleModP p (ζ.comp η) :=
  let ⟨f, a, a'⟩ := a
  let ⟨g, b, b'⟩ := b
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a b, by rw [RingHom.comp_assoc, a', ← RingHom.comp_assoc, b']; rfl⟩
theorem exists_lift7 (el : liftingProperty) (hp : p.Prime) {η : R →+* S} (a : TorsionApproximation p S) (b : isEtaleModP p η) (c : IsAdicComplete (pIdeal p T) T) {ρ : T →+* R'}
    (h : IsReductionModP p ρ) (x : R →+* T) (y : S →+* R') (e : y.comp η = ρ.comp x) : ∃ y' : S →+* T, ρ.comp y' = y ∧ y'.comp η = x := by
  obtain ⟨u, hu⟩ := h.exists_quotient_equiv
  obtain ⟨y', ⟨h1, h2⟩, -⟩ := el p R S T η hp a b _ c (Ideal.mem_span_singleton_self _) x (u.symm.toRingHom.comp y)
    (RingHom.ext fun r => u.symm_apply_eq.2 ((RingHom.congr_fun e r).trans (hu _).symm))
  exact ⟨y', RingHom.ext fun s => (hu _).symm.trans (u.eq_symm_apply.1 (RingHom.congr_fun h1 s)), h2⟩

theorem mem_span_pow_iff_dvd {k : ℕ} {x : R} : x ∈ pIdeal p R ^ k ↔ (p : R) ^ k ∣ x := by rw [Ideal.span_singleton_pow, mem_span_singleton]
theorem residue_agreement_statement_of_inputs {I : Ideal R} (h1 : ∀ x, (∀ k, x ∈ I ^ k) → x = 0)
    (h2 : ∀ f : ℕ → R, (∀ {m n}, m ≤ n → f m - f n ∈ I ^ m) → ∃ L, ∀ n, f n - L ∈ I ^ n) : IsAdicComplete I R where
  haus' x hx := h1 x (by simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx)
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
    exact h2 f hf
theorem isAdicComplete_of_pow_eq_zero {i : ℕ} (h : (p : R) ^ i = 0) : IsAdicComplete (pIdeal p R) R :=
  residue_agreement_statement_of_inputs (fun x hx => by simpa [mem_span_pow_iff_dvd, h] using hx i) fun f hf => ⟨f i, fun n => by
    rcases le_total n i with e | e
    · exact hf e
    · have := hf e
      rw [mem_span_pow_iff_dvd, h, zero_dvd_iff, sub_eq_zero] at this
      simp [this]⟩
theorem isUnit_of_dvd_sub2 (h : IsAdicComplete (pIdeal p R) R) {x y : R} (u : IsUnit x) (d : (p : R) ∣ x - y) : IsUnit y := by
  obtain ⟨v, hInv⟩ := u.exists_right_inv
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (pIdeal p R) (mem_span_singleton.2 d)) (-v)
  exact isUnit_of_mul_isUnit_left (y := v) (by convert this using 1; linear_combination hInv)
theorem exists_pow_mul_not_dvd {π : R} {x : R} (h : ∃ n, ¬ π ^ n ∣ x) : ∃ a y, x = π ^ a * y ∧ ¬ π ∣ y := by
  obtain ⟨a, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => ¬ π ^ n ∣ x) (by simp) h
  obtain ⟨y, rfl⟩ := not_not.1 h1
  exact ⟨a, y, rfl, fun e => h2 (by rw [pow_succ]; exact mul_dvd_mul_left _ e)⟩
theorem exists_not_pow_dvd (h : TorsionApproximation p R) {x : R} (x0 : x ≠ 0) : ∃ n, ¬ (p : R) ^ n ∣ x :=
  not_forall.1 fun e => x0 (eq_zero_of_dvd_all_pow h.2 fun k => mem_span_pow_iff_dvd.2 (e k))
theorem not_dvd_mul_of_prime (d : (pIdeal p R).IsPrime) {a b : R} (ha : ¬ (p : R) ∣ a) (hb : ¬ (p : R) ∣ b) : ¬ (p : R) ∣ a * b := fun e =>
  (d.mem_or_mem (mem_span_singleton.2 e)).elim (fun h => ha (mem_span_singleton.1 h)) fun h => hb (mem_span_singleton.1 h)
theorem not_dvd_one_of_prime (d : (pIdeal p R).IsPrime) : ¬ (p : R) ∣ 1 := fun e => d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 e))
theorem hermitianDomain2 (h : TorsionApproximation p R) (d : (pIdeal p R).IsPrime) : IsDomain R := by
  haveI : Nontrivial R := nontrivial_of_ne 1 0 fun e => not_dvd_one_of_prime d (e ▸ dvd_zero _)
  haveI : NoZeroDivisors R := ⟨fun {a b} e => by
    by_contra! z
    obtain ⟨i, a, rfl, ha⟩ := exists_pow_mul_not_dvd (exists_not_pow_dvd h z.1)
    obtain ⟨j, b, rfl, hb⟩ := exists_pow_mul_not_dvd (exists_not_pow_dvd h z.2)
    rw [mul_mul_mul_comm, ← pow_add, (h.1.pow _).left.mul_left_eq_zero_iff] at e
    exact not_dvd_mul_of_prime d ha hb (e ▸ dvd_zero _)⟩
  exact NoZeroDivisors.to_isDomain R
theorem pow_dvd_of_pow_dvd_map {β : R →+* S} (s : IsSaturated2 p β) (r : IsRegular (p : S)) (k : ℕ) {a : R} (h : (p : S) ^ k ∣ β a) : (p : R) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, rfl⟩ := s a ((dvd_pow_self _ k.succ_ne_zero).trans h)
    rw [map_mul, map_natCast, pow_succ', r.left.dvd_cancel_left] at h
    rw [pow_succ']; exact mul_dvd_mul_left _ (ih h)
theorem upper_companion (w : IsPadicHenselRing p W) : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (q : W →+* k), IsReductionModP p q := by
  haveI := w.2.2.1
  letI := Ideal.Quotient.field (pIdeal p W)
  refine ⟨W ⧸ pIdeal p W, inferInstance, .of_exists_root _ fun f hf i => ?_, (CharP.charP_iff_prime_eq_zero w.1).2 isModPReduction_mk.natCast_eq_zero2, _, isModPReduction_mk⟩
  obtain ⟨g, rfl, e, hg⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (reductionModP p W) Ideal.Quotient.mk_surjective f) hf
  obtain ⟨a, ha⟩ := w.2.2.2 g hg (e ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨reductionModP p W a, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, isModPReduction_mk.2]; exact ha⟩
theorem isUnit_of_not_dvd (w : IsPadicHenselRing p W) {a : W} (h : ¬ (p : W) ∣ a) : IsUnit a := by
  obtain ⟨b, c, hc, e⟩ := w.2.2.1.exists_inv (mt mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (isUnit_of_dvd_sub2 w.2.1.2 isUnit_one (by rw [← e, add_sub_cancel_left]; exact mem_span_singleton.1 hc))

def ext (U : degreeFactor2 p W m) (i : U.S →+* T) (a : TorsionApproximation p T) (b : isEtaleModP p i) : degreeFactor2 p W m :=
  ⟨T, i.comp U.j, fun l => i (U.t l), a, by rw [← MvPolynomial.comp_eval₂Hom]; exact modEtale_comp U.intervalProjection2 b⟩
def piChart {ι : Type} [Finite ι] (V : ι → degreeFactor2 p W m) : degreeFactor2 p W m := ⟨∀ i, (V i).S, RingHom.pi fun i => (V i).j, fun l i => (V i).t l,
  ⟨(Commute.isRegular_iff (Commute.all _)).2 fun _ _ e => funext fun i => (V i).pad.1.left (congrFun e i),
    residue_agreement_statement_of_inputs (fun x hx => funext fun i => eq_zero_of_dvd_all_pow (V i).pad.2 fun k => mem_span_pow_iff_dvd.2 (pi_dvd_iff.1 (mem_span_pow_iff_dvd.1 (hx k)) i)) fun f hf => by
      choose L hL using fun i => prec' (V i).pad.2 (fun n => f n i) fun e => mem_span_pow_iff_dvd.2 (pi_dvd_iff.1 (mem_span_pow_iff_dvd.1 (hf e)) i)
      exact ⟨L, fun n => mem_span_pow_iff_dvd.2 (pi_dvd_iff.2 fun i => mem_span_pow_iff_dvd.1 (hL i n))⟩⟩, by
  choose f a b using fun i => (V i).intervalProjection2
  refine (modEtale_iff_exists_etale isModPReduction_mk (q' := RingHom.pi fun i => (reductionModP p (V i).S).comp (Pi.evalRingHom _ i)) ⟨fun x => ?_, fun x => ?_⟩).2
    ⟨RingHom.pi f, ?_, RingHom.ext fun x => funext fun i => (RingHom.congr_fun (b i) x).trans (congrArg (reductionModP p _) ?_)⟩
  · choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  · exact funext_iff.trans ((forall_congr' fun i => isModPReduction_mk.2 (x i)).trans pi_dvd_iff.symm)
  · letI := fun i => (f i).toAlgebra
    haveI := fun i => (a i).toAlgebra
    exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale (MvPolynomial (Fin m) W ⧸ pIdeal p _) (∀ i, (V i).S ⧸ pIdeal p _))
  · exact (MvPolynomial.map_eval₂Hom (RingHom.pi fun i => (V i).j) (fun l i => (V i).t l) (Pi.evalRingHom (fun i => (V i).S) i) x).symm⟩
theorem chartMorphism_trans {U V V' : degreeFactor2 p W m} {π π'} (a : harm U V π) (b : harm V V' π') : harm U V' (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => by rw [RingHom.comp_apply, a.2, b.2]⟩

end PureShimura2.FrobeniusChartsAndTransfer.AuxiliaryHypothesis
