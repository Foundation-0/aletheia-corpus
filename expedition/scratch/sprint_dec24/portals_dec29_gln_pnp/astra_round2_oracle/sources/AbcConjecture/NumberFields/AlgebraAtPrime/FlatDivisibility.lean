import AbcConjecture.NumberFields.AlgebraAtPrime.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.Points

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality
open AbcFoundations.WittJets (sig)

namespace FlatDivision

theorem hom_aeval {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_ev {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : O K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (uni p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [map_ev]
  refine DFunLike.congr_fun (ev_congr fun k => ?_) Q
  rw [Pt.map, hom_aeval, hom_aeval, hom_aeval]
  congr 2
  funext i
  exact truncate_map_uni (K := K) (dep := fun _ : ι => n) z i

theorem le_of_dvd {ι : Type} {dep : ι → ℕ} {A : O K dep} {v : Var dep} {M : ℕ} (h : X v ^ M ∣ A) {a : Mon dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := support_mul_add ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

theorem mem_support_X_pow_mul {ι : Type} {dep : ι → ℕ} {Q : O K dep} (v : Var dep) (k : ℕ) {a : Mon dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

theorem dvd_ev {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : Pt p (Fin 3) S)
    {Q : O K (constDepth 2 (m + 1))} (hQ : ev K _ (xo p K m v e) Q ∈ ordGe p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (constDepth 2 (m + 1)) (fun k => sig v e z (PowerLocus.ab k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (u0 m) ^ M ∣ ev K _ (xo p K m v e) Q := PowerLocus.X_pow_dvd fun a ha => by
    have h2 : g ≤ (a (u0 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (constDepth 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (PowerLocus.ab k)) = sig v e y (PowerLocus.ab k) := by
    intro A _ y k
    have := PowerLocus.map_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : xo p K m v e = fun k => aeval (uni p (constDepth 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (PowerLocus.ab k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, ev_X, h3, ev_ev] at h2
  simp only [key] at h2
  exact h2

theorem sig_ab {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (PowerLocus.ab k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (PowerLocus.ab k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

variable {r m : ℕ}

def vz (y : FieldLetter r) : Var (depOne r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem uni_zero (y : FieldLetter r) : (uni p (depOne r m) K y).coeff 0 = X (vz y) := by
  simp [uni, WittVector.coeff_mk, vz]

theorem barVar_eq₂ (y : FieldLetter r) : barVar p K r m y = X (vz y) ^ p ^ m := by
  rw [barVar, bar, aeval_X, uni_zero]
  rfl

theorem vz_ne_of_flatDivisibility : (vz (r := r) (m := m) FieldLetter.al) ≠ vz FieldLetter.be := by
  intro h
  have := congrArg (fun v : Var (depOne r m) => v.1.1) h
  simp [vz] at this

theorem X_alpha_pow_dvd_ev_powPoint {M : ℕ} {g : ℝ} {P : O K (constDepth 2 (m + 1))} (hv : P ∈ valGe p K m 0 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (vz FieldLetter.al) ^ M ∣ ev K (constDepth 2 (m + 1)) (powPoint p K r m) P := by
  have h0 := mem_valGe.1 hv 0
  have hd : deg p (1 : Fin 2 → ℝ) (0 : Mon (constDepth 2 (m + 1))) = 0 := map_zero _
  rw [D_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := dvd_ev (![powPoint p K r m 1, uni p (depOne r m) K FieldLetter.al, uni p (depOne r m) K FieldLetter.a0] :
    Pt p (Fin 3) (O K (depOne r m))) h0 hM
  rw [(sig_ab r _ _ _).1] at h
  rw [← uni_zero (p := p) (K := K)]
  exact h

theorem X_beta_pow_dvd_ev_powPoint {M : ℕ} {g : ℝ} {P : O K (constDepth 2 (m + 1))} (hv : P ∈ valGe p K m 1 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (vz FieldLetter.be) ^ M ∣ ev K (constDepth 2 (m + 1)) (powPoint p K r m) P := by
  have h0 := mem_valGe.1 hv 0
  have hd : deg p (1 : Fin 2 → ℝ) (0 : Mon (constDepth 2 (m + 1))) = 0 := map_zero _
  rw [D_zero, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := dvd_ev (![powPoint p K r m 0, uni p (depOne r m) K FieldLetter.be, uni p (depOne r m) K FieldLetter.b0] :
    Pt p (Fin 3) (O K (depOne r m))) h0 hM
  rw [(sig_ab r _ _ _).2] at h
  rw [← uni_zero (p := p) (K := K)]
  exact h

theorem isobaric_uni_depOne (U : Finset (FieldLetter r)) (y : FieldLetter r) :
    WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) U) (if y ∈ U then 1 else 0) m (uni p (depOne r m) K y) := by
  have h := uni_isobaric_degFil (p := p) (dep := depOne r m) (K := K) (n := m + 1) U y m
  simpa [depOne] using h

theorem isobaric_uni_pow_mul_uni (U : Finset (FieldLetter r)) (y y' : FieldLetter r) :
    WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) U) ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (uni p (depOne r m) K y ^ r * uni p (depOne r m) K y') :=
  ((isobaric_uni_depOne U y).pow r).mul (isobaric_uni_depOne U y')

theorem ev_star_dLe (U : Finset (FieldLetter r)) (c0 c1 : ℕ)
    (h0 : WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) U) (c0 : ℤ) m (powPoint p K r m 0))
    (h1 : WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) U) (c1 : ℤ) m (powPoint p K r m 1))
    {B : ℝ} {P : O K (constDepth 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ weightedDegreeLE p _ K (towerIndicator {i}) B) :
    ev K (constDepth 2 (m + 1)) (powPoint p K r m) P ∈ weightedDegreeLE p (depOne r m) K (towerIndicator U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hc : ∀ i : Fin 2, WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) K (m + 1) U) ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m
      (powPoint p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have htw : ∀ a ∈ P.support, ∀ i : Fin 2, (tw p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := mem_dLe.1 (hP i) a ha
    rw [deg_eq_tw, Finset.sum_eq_single i (fun b _ hb => by simp [towerIndicator, hb]) (by simp)] at h
    simp only [towerIndicator, Finset.mem_singleton_self, ↓reduceIte, one_mul, constDepth] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have hfil := ev_mem_fil (Q := P) (degFil p (depOne r m) K (m + 1) U) PowerLocus.degFil_mono PowerLocus.degFil_C
    (z := powPoint p K r m) (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have f0 := mul_le_mul_of_nonneg_left (htw a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (htw a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      push_cast
      nlinarith
  have h3 := PowerLocus.dLe_of_degFil (fun _ => le_refl _) hfil
  refine mem_dLe.2 fun a ha => (mem_dLe.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m)) hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

theorem deg_single_levelZeroVar (ω : FieldLetter r → ℝ) (y : FieldLetter r) (g : ℕ) :
    deg p ω (Finsupp.single (vz (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [PowerLocus.deg_single, dv]
  simp only [vz, depOne, zero_add, pow_one]
  push_cast
  field_simp
  ring

end FlatDivision
open FlatDivision

theorem flatDiv : FlatDiv := by
  classical
  intro p _ r s l m P hr hl _ hP
  obtain ⟨hPi, hv⟩ := mem_polynomialClass.1 hP
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = (flatExp r s l m : ℝ) := by
    simp only [flatExp, TT]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have hv0 := hv 0 r hr1 (by nlinarith)
  have hv1 := hv 1 r hr1 (by nlinarith)
  rw [hg] at hv0 hv1
  have hM : ((p ^ m * flatExp r s l m : ℕ) : ℝ) ≤ (flatExp r s l m : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := X_alpha_pow_dvd_ev_powPoint hv0 hM
  have hFB : ∀ b ∈ F.support, p ^ m * flatExp r s l m ≤ b (vz FieldLetter.be) := by
    intro b hb
    have h := le_of_dvd (X_beta_pow_dvd_ev_powPoint hv1 hM) (by rw [hF]; exact mem_support_X_pow_mul (vz FieldLetter.al) _ hb)
    rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg vz_ne_of_flatDivisibility, zero_add] at h
  obtain ⟨Pt, hPt⟩ := PowerLocus.X_pow_dvd hFB
  rw [hPt] at hF
  have hsupp : ∀ b ∈ Pt.support, Finsupp.single (vz FieldLetter.al) (p ^ m * flatExp r s l m) +
      (Finsupp.single (vz FieldLetter.be) (p ^ m * flatExp r s l m) + b) ∈
        (ev (p := p) (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p (AbcFoundations.JetTheory.Kb p) r m) P).support := by
    intro b hb
    rw [hF]
    exact mem_support_X_pow_mul _ _ (mem_support_X_pow_mul _ _ hb)
  have hB : ∀ (U : Finset (FieldLetter r)) (c0 c1 : ℕ),
      WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) (AbcFoundations.JetTheory.Kb p) (m + 1) U) (c0 : ℤ) m (powPoint p (AbcFoundations.JetTheory.Kb p) r m 0) →
      WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) (AbcFoundations.JetTheory.Kb p) (m + 1) U) (c1 : ℤ) m (powPoint p (AbcFoundations.JetTheory.Kb p) r m 1) →
      ∀ b ∈ Pt.support, towerIndicator U FieldLetter.al * (flatExp r s l m : ℝ) + (towerIndicator U FieldLetter.be * (flatExp r s l m : ℝ) + deg p (towerIndicator U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := mem_dLe.1 (ev_star_dLe U c0 c1 h0 h1 hPi) _ (hsupp b hb)
    rwa [deg_add, deg_add, deg_single_levelZeroVar, deg_single_levelZeroVar] at h
  have eT : ∀ x : ℕ, ((TT m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) := by
    intro x; rw [TT, Nat.cast_mul]
  refine ⟨Pt, by rw [hF, barVar_eq₂, barVar_eq₂, mul_pow, ← pow_mul, ← pow_mul, mul_assoc], ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_dLe.2 fun b hb => ?_
    have h := hB {FieldLetter.a0} 1 0 ((isobaric_uni_pow_mul_uni _ FieldLetter.al FieldLetter.a0).of_eq (by simp)) ((isobaric_uni_pow_mul_uni _ FieldLetter.be FieldLetter.b0).of_eq (by simp)) b hb
    have i1 : towerIndicator ({FieldLetter.a0} : Finset (FieldLetter r)) FieldLetter.al = 0 := by simp [towerIndicator]
    have i2 : towerIndicator ({FieldLetter.a0} : Finset (FieldLetter r)) FieldLetter.be = 0 := by simp [towerIndicator]
    rw [i1, i2] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_dLe.2 fun b hb => ?_
    have h := hB {FieldLetter.b0} 0 1 ((isobaric_uni_pow_mul_uni _ FieldLetter.al FieldLetter.a0).of_eq (by simp)) ((isobaric_uni_pow_mul_uni _ FieldLetter.be FieldLetter.b0).of_eq (by simp)) b hb
    have i1 : towerIndicator ({FieldLetter.b0} : Finset (FieldLetter r)) FieldLetter.al = 0 := by simp [towerIndicator]
    have i2 : towerIndicator ({FieldLetter.b0} : Finset (FieldLetter r)) FieldLetter.be = 0 := by simp [towerIndicator]
    rw [i1, i2] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine mem_dLe.2 fun b hb => ?_
    have h := hB {FieldLetter.al} r 0 ((isobaric_uni_pow_mul_uni _ FieldLetter.al FieldLetter.a0).of_eq (by simp)) ((isobaric_uni_pow_mul_uni _ FieldLetter.be FieldLetter.b0).of_eq (by simp)) b hb
    have i1 : towerIndicator ({FieldLetter.al} : Finset (FieldLetter r)) FieldLetter.al = 1 := by simp [towerIndicator]
    have i2 : towerIndicator ({FieldLetter.al} : Finset (FieldLetter r)) FieldLetter.be = 0 := by simp [towerIndicator]
    rw [i1, i2, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_dLe.2 fun b hb => ?_
    have h := hB {FieldLetter.be} 0 r ((isobaric_uni_pow_mul_uni _ FieldLetter.al FieldLetter.a0).of_eq (by simp)) ((isobaric_uni_pow_mul_uni _ FieldLetter.be FieldLetter.b0).of_eq (by simp)) b hb
    have i1 : towerIndicator ({FieldLetter.be} : Finset (FieldLetter r)) FieldLetter.al = 0 := by simp [towerIndicator]
    have i2 : towerIndicator ({FieldLetter.be} : Finset (FieldLetter r)) FieldLetter.be = 1 := by simp [towerIndicator]
    rw [i1, i2, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine mem_dLe.2 fun b hb => ?_
    have h := hB {FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ 0 0 ((isobaric_uni_pow_mul_uni _ FieldLetter.al FieldLetter.a0).of_eq (by simp))
      ((isobaric_uni_pow_mul_uni _ FieldLetter.be FieldLetter.b0).of_eq (by simp)) b hb
    have i1 : towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ : Finset (FieldLetter r)) FieldLetter.al = 0 := by simp [towerIndicator]
    have i2 : towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ : Finset (FieldLetter r)) FieldLetter.be = 0 := by simp [towerIndicator]
    rw [i1, i2] at h
    push_cast at h
    linarith

end AbcNumberFields.A
