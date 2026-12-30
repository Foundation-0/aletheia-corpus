import PCurvature.Frobenius.Lengths.JetCoefficients
import PCurvature.Frobenius.Lengths.IntegersAtPlace
import PCurvature.Frobenius.Lengths.IteratedFrobenius
import PCurvature.Frobenius.RelativeFrobenius

noncomputable section
namespace PCurvatureTheory.Frob.Lengths
open Polynomial Matrix Data
open scoped PowerSeries Kronecker
variable {p : ℕ} [Fact p.Prime] {R R' K ι : Type} [CommRing R] [CommRing R'] [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

theorem ofSys_map [Algebra ℚ R] [Algebra ℚ R'] (S : Sys R ι) (f : R →+* R') {n hn α} (h h') :
    ∃ k k', (ofSys S (S.expand n hn) α h h').map f = ofSys (S.map f) ((S.map f).expand n hn) (f α) k k' := by
  have : (S.map f).expand n hn = (S.expand n hn).map f := by simp [Sys.map, Sys.expand, ← Matrix.ext_iff, map_expand]
  rw [this]
  generalize S.expand n hn = T at h' ⊢
  refine ⟨by simpa [Sys.map] using h.map f, by simpa [Sys.map] using h'.map f, Data.ext rfl ?_ ?_⟩ <;> ext1 (_ | _) <;>
    simp only [ofSys, Data.map, cond, ← Sys.fund_map] <;> simp [Sys.map, Sys.shift, Function.comp_def]

theorem constantCoeff_tay (α : R) (a : R[X]) : (tay α a).constantCoeff = a.eval α := by simpa using coeff_tay α a 0

theorem exists_data (i : K →+* ℂ_[p]) {T : Sys ℤ_[p] ι} (Φ : Crystal T) {S : Sys K ι} (hS : T.map (algebraMap ℤ_[p] ℂ_[p]) = S.map i)
    {n : ℕ} (hn : 0 < n) {α : K} (hα : i α ∈ T.points n) (h h') : ∃ (E : Data (ints i) ι) (P Q : Matrix ι ι (ints i)) (C : ℕ),
    E.map (ints i).subtype = (ofSys S (S.expand (p ^ n) (NeZero.ne _)) α h h').map i ∧ E.Y false = Φ.Y.map (PowerSeries.map (ofPadic i)) ∧
    (Qᵀ ⊗ₖ P).map (ints i).subtype * Φ.rel n (i α) = 1 ∧ ∀ m, ∃ u G, (E.map (red i m)).Rel true (C * m) u G (P.map (red i m)) (Q.map (red i m)) ∧
      u.natDegree ≤ C * m ∧ IsUnit (ser u) ∧ IsUnit (tay (red i m E.α) u) := by
  obtain ⟨k, k', e⟩ := ofSys_map S i h h'
  generalize ofSys S _ α h h' = D at e ⊢
  obtain ⟨z, z', u0, u1, P, C, hP, H⟩ := Φ.exists_approx hn hα hS k k'
  set D' := ofSys _ _ _ k k'
  have comp : (ints i).subtype.comp (ofPadic i) = algebraMap _ _ := rfl
  obtain ⟨E, hE, hY⟩ : ∃ E : Data (ints i) ι, E.map (ints i).subtype = D' ∧
      ∀ b, E.Y b = (cond b (Φ.Y.map (PowerSeries.expand (p ^ n) (NeZero.ne _))) Φ.Y).map (PowerSeries.map (ofPadic i)) := by
    have mem (b a c l) : (D'.Z b a c).coeff l ∈ ints i := by
      have : ‖(D'.Z b a c).coeff l‖ ≤ 1 := by cases b; exacts [z a c l, z' a c l]
      rw [← e] at this ⊢
      exact mem_completedIntegers i this
    have l : ‖i α‖ ≤ 1 := not_lt.1 fun l => (lt_self_pow₀ l (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)).ne' (by rw [← norm_pow, hα.1])
    have Y : Φ.Y.map (PowerSeries.map (algebraMap _ _)) = (S.map i).fund := (hS ▸ Φ.solves.map _ : (S.map i).Solves _).eq_fund
      (congr(Matrix.map $Φ.initial (algebraMap ℤ_[p] ℂ_[p])).trans (by simp))
    refine ⟨⟨⟨_, mem_completedIntegers i l⟩, _, fun b => of fun a c => .mk fun l => ⟨_, mem b a c l⟩, fun b => isUnit_of_initial ?_⟩, Data.ext rfl ?_ ?_, fun _ => rfl⟩
    · ext; simp [D', ofSys, Sys.constantCoeff_fund_apply, one_apply, apply_ite Subtype.val]
    · ext (_ | _) : 2 <;> simp [D', ofSys, Sys.fund_expand, ← Y, ← comp, PowerSeries.map_expand, PowerSeries.map_comp]
    · ext; simp
  have hα' : E.α = i α := congr(($hE).α)
  let t (a : ℤ_[p][X]) := tay E.α (a.map (ofPadic i))
  have ht (a : ℤ_[p][X]) : ((taylor (i α) (a.map (algebraMap _ _)) : ℂ_[p][X]) : ℂ_[p]⟦X⟧) = (t a).map (ints i).subtype := by
    rw [map_tay, Polynomial.map_map, comp, ← hα']; rfl
  have const (y : (ints i)⟦X⟧) : (y.map (ints i).subtype).constantCoeff = y.constantCoeff.1 := rfl
  have unit : IsUnit (t T.q).constantCoeff := by
    have a : (t T.q).constantCoeff.1 = aeval (i α) T.q := by rw [← const, ← ht]; simp
    have b : aeval (i α) T.q = i (S.q.eval α) := by simpa [Sys.map] using congr(($hS).q.eval (i α))
    exact .of_mul_eq_one ⟨_, mem_completedIntegers i (x := (S.q.eval α)⁻¹) (by simp [← b, hα.2])⟩ (Subtype.ext (by simp [a, b, h.ne_zero]))
  simp only [ht] at H
  have mem (a c) : (Φ.frob n (i α))⁻¹ a c ∈ ints i := by
    refine (Metric.mem_of_closed' (s := (ints i : Set ℂ_[p])) isClosed_closure).2 fun ε pos => ?_
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos (norm_prime (p := p)).2
    obtain ⟨k, -, G, H⟩ := H m
    obtain ⟨v, hv⟩ := (unit.pow k).exists_left_inv
    refine ⟨_, (v * (t (G a c)).constantCoeff).2, lt_of_le_of_lt ?_ (((H a c).2.2 0).trans_lt hm)⟩
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (norm_nonneg _) (norm_integers_le_one₃ i v))
    rw [dist_eq_norm, ← norm_mul]
    congr 1
    simp [mul_apply, Sys.constantCoeff_fund_apply, one_apply, const, mul_sub, ← mul_assoc, show v.1 * (t T.q).constantCoeff.1 ^ k = 1 from congr(($hv).1)]
  let Q : Matrix ι ι (ints i) := of fun a c => ⟨_, mem a c⟩
  refine ⟨E, P.map (ofPadic i), Q, C * (T.q.natDegree + 1), hE.trans e.symm, hY _, ?_, fun m => ?_⟩
  · change (Φ.frob n (i α))⁻¹ᵀ ⊗ₖ P.map (algebraMap ℤ_[p] ℂ_[p]) * _ = 1
    rw [hP, Crystal.rel, ← mul_kronecker_mul, ← transpose_mul]
    simp [(isUnit_iff_isUnit_det _).1 u0, (isUnit_iff_isUnit_det _).1 u1, -isUnit_iff_ne_zero]
  obtain ⟨k, l, G, H⟩ := H m
  let ρ := (red i m).comp (ofPadic i)
  refine ⟨T.q.map ρ ^ k, G.map (Polynomial.map ρ), ⟨fun a c => natDegree_map_le.trans ((H a c).1.trans (by gcongr; nlinarith)), ?_, ?_⟩,
    (natDegree_pow_le_of_le _ natDegree_map_le).trans (by nlinarith), ?_, ?_⟩
  · ext1 a c
    have p0 : (p : (_ ⧸ prime i ^ m)⟦X⟧) ^ m = 0 := by simpa using congr(PowerSeries.C $(mem_pow i (m := m) (a := p ^ m) (by simp)))
    simpa [p0, sub_eq_zero, hY, mul_apply, ← ser_apply, ρ, PowerSeries.map_comp, Polynomial.map_map] using map_dvd (PowerSeries.map ρ) (H a c).2.1
  · ext1 a c
    have : (t T.q ^ k * (E.Z true * Q.map (PowerSeries.C (R := ints i))) a c).map (red i m) = ((G.map t * E.Z false) a c).map (red i m) := by
      refine PowerSeries.ext fun l => red_congr i (le_of_eq_of_le (congrArg _ ?_) ((H a c).2.2 l))
      have (y z : (ints i)⟦X⟧) : (y.coeff l).1 - (z.coeff l).1 = (y.map (ints i).subtype - z.map (ints i).subtype).coeff l := rfl
      refine (this _ _).trans (congrArg _ ?_)
      have z (b a c) : (E.Z b a c).map (ints i).subtype = D'.Z b a c := congr(($hE).Z b a c)
      simp [mul_apply, z, D', ofSys, Q]
    simpa [mul_apply, t, Polynomial.map_map] using this
  · rw [map_pow]; exact (isUnit_ser (T.map ρ).unit).pow k
  · simpa only [map_pow, t, map_tay, Polynomial.map_map] using ((PowerSeries.isUnit_iff_constantCoeff.2 unit).map (PowerSeries.map (red i m))).pow k

end PCurvatureTheory.Frob.Lengths
