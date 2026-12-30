import AbcConjecture.NumberFields.AlgebraAtPrime.KoszulMembership
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.Points

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality
open AbcFoundations.WittJets (sig)
open AbcFoundations.WittJets.PrimeClasses (ex ex_mem)

namespace ShearSupports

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

variable {r m : ℕ}

theorem uni_zero (y : FieldLetter r) : (uni p (depOne r m) K y).coeff 0 = X (coordZero y) := by
  simp [uni, WittVector.coeff_mk, coordZero]

theorem barVar_eq₂ (y : FieldLetter r) : barVar p K r m y = X (coordZero y) ^ p ^ m := by
  rw [barVar, bar, aeval_X, uni_zero]
  rfl

theorem sh_X {y : FieldLetter r} (h0 : y ≠ FieldLetter.a0) (h1 : y ≠ FieldLetter.b0) : shearMap p K r m (X (coordZero y)) = X (coordZero y) := by
  rw [shearMap, ev_X]
  show (if y = FieldLetter.a0 then _ else if y = FieldLetter.b0 then _ else uni p (depOne r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, uni_zero]

variable (p K r m) in
def base : Pt p (Fin 2) (O K (depOne r m)) :=
  ![uni p (depOne r m) K FieldLetter.al ^ r * aeval (uni p (depOne r m) K) (firstRelationRhs r),
    uni p (depOne r m) K FieldLetter.be ^ r * aeval (uni p (depOne r m) K) (secondRelationRhs r)]

theorem sh_star (P : O K (constDepth 2 (m + 1))) :
    shearMap p K r m (ev K (constDepth 2 (m + 1)) (powPoint p K r m) P) = ev K (constDepth 2 (m + 1)) (base p K r m + powPoint p K r m) P := by
  have h1 : powPoint p K r m = fun k => aeval (uni p (depOne r m) K)
      ((![X FieldLetter.al ^ r * X FieldLetter.a0, X FieldLetter.be ^ r * X FieldLetter.b0] : Fin 2 → MvPolynomial (FieldLetter r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [powPoint]
  conv_lhs => rw [h1, shearMap, ev_ev]
  congr 2
  funext k
  fin_cases k
  · simp [base, powPoint]
    ring
  · simp [base, powPoint]
    ring

theorem powPoint_isobaric_indFil (k : Fin 2) :
    WittJetsTheory.ComponentsInFiltration (indFil (depOne r m) K (m + 1) {FieldLetter.a0, FieldLetter.b0} (0 : Pt p (FieldLetter r) K)) (-1) m (powPoint p K r m k) := by
  have h : ∀ y : FieldLetter r, WittJetsTheory.ComponentsInFiltration (indFil (depOne r m) K (m + 1) {FieldLetter.a0, FieldLetter.b0} (0 : Pt p (FieldLetter r) K))
      (if y ∈ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) then -1 else 0) m (uni p (depOne r m) K y) := fun y => by
    have := uni_sub_isobaric_indFil (dep := depOne r m) (K := K) (n := m + 1) {FieldLetter.a0, FieldLetter.b0} (0 : Pt p (FieldLetter r) K) y
      (Nat.lt_succ_self m)
    simpa [Pt.map] using this
  fin_cases k
  · exact (((h FieldLetter.al).pow r).mul (h FieldLetter.a0)).of_eq (by simp)
  · exact (((h FieldLetter.be).pow r).mul (h FieldLetter.b0)).of_eq (by simp)

theorem sig_ab {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (PowerLocus.ab k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (PowerLocus.ab k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (PowerLocus.ab k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

theorem exists_par' {A : Type} [CommRing A] (w : FieldLetter r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (FieldLetter.u v j) ∧ ![w FieldLetter.al ^ r * aeval w (firstRelationRhs r), w FieldLetter.be ^ r * aeval w (secondRelationRhs r)] =
      fun k => sig v (ex r j) z (PowerLocus.ab k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (pw r v) = w (FieldLetter.u v j) ^ ex r j * c := by
    rw [pw, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have ea : aeval w (firstRelationRhs r) = aeval w (pw r 0) *
      (aeval w (pw r 2) * w (FieldLetter.q 1) + w FieldLetter.be ^ r * aeval w (pw r 1) * w (FieldLetter.q 2)) := by
    simp only [firstRelationRhs, map_mul, map_add, map_pow, aeval_X]
  have eb : aeval w (secondRelationRhs r) = aeval w (pw r 1) *
      (aeval w (pw r 2) * w (FieldLetter.q 0) - w FieldLetter.al ^ r * aeval w (pw r 0) * w (FieldLetter.q 2)) := by
    simp only [secondRelationRhs, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w FieldLetter.be ^ r * aeval w (secondRelationRhs r), w (FieldLetter.u 0 j), c * w FieldLetter.al ^ r *
      (aeval w (pw r 2) * w (FieldLetter.q 1) + w FieldLetter.be ^ r * aeval w (pw r 1) * w (FieldLetter.q 2))], rfl, ?_⟩
    rw [(sig_ab _ _ _ _).1]
    congr 1
    rw [ea, hc]
    ring
  · refine ⟨![w FieldLetter.al ^ r * aeval w (firstRelationRhs r), w (FieldLetter.u 1 j), c * w FieldLetter.be ^ r *
      (aeval w (pw r 2) * w (FieldLetter.q 0) - w FieldLetter.al ^ r * aeval w (pw r 0) * w (FieldLetter.q 2))], rfl, ?_⟩
    rw [(sig_ab _ _ _ _).2.1]
    congr 2
    rw [eb, hc]
    ring
  · refine ⟨![w FieldLetter.be ^ r * aeval w (secondRelationRhs r), w (FieldLetter.u 2 j), c *
      (w FieldLetter.al ^ r * aeval w (pw r 0) * w (FieldLetter.q 1) + w FieldLetter.be ^ r * aeval w (pw r 1) * w (FieldLetter.q 0))], rfl, ?_⟩
    rw [(sig_ab _ _ _ _).2.2]
    congr 1
    rw [ea, eb, hc]
    ring

theorem exists_par (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Pt p (Fin 3) (O K (depOne r m)),
    z 1 = uni p (depOne r m) K (FieldLetter.u v j) ∧ base p K r m = fun k => sig v (ex r j) z (PowerLocus.ab k) :=
  exists_par' (uni p (depOne r m) K) v j

theorem numeric {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

theorem InDivSet.cancel {s l : ℕ} {y : FieldLetter r} (h0 : y ∉ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r))) (h1 : ∀ v j, y ≠ FieldLetter.u v j)
    {N : ℕ} {a : Mon (depOne r m)} (h : InDivSet p r s l m (Finsupp.single (coordZero y) N + a)) : InDivSet p r s l m a := by
  rcases h with h | h
  · left
    have e : deg p (towerIndicator ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r))) (Finsupp.single (coordZero (m := m) y) N) = 0 := by
      rw [deg, Finsupp.weight_single]
      show N • (towerIndicator _ y * _) = 0
      rw [towerIndicator, if_neg h0, zero_mul, smul_zero]
    rwa [deg_add, e, zero_add] at h
  · right
    intro v j hj
    have ne : coordZero (m := m) (FieldLetter.u v j) ≠ coordZero y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this

end ShearSupports
open ShearSupports

theorem shearSupport : ShearSupport := by
  classical
  intro p _ r s l m P Pt hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (shearMap p (AbcFoundations.JetTheory.Kb p) r m) hE
  rw [sh_star, taylor _ _ P subset_rfl, barVar_eq₂, barVar_eq₂, map_mul, map_pow, map_mul, map_pow, map_pow,
    sh_X (by simp) (by simp), sh_X (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := mem_support_X_pow_mul (coordZero FieldLetter.al) (p ^ m * flatExp r s l m)
    (mem_support_X_pow_mul (coordZero FieldLetter.be) (p ^ m * flatExp r s l m) ha)
  rw [← h1] at h2
  refine InDivSet.cancel (y := FieldLetter.be) (N := p ^ m * flatExp r s l m) (by simp) (by simp)
    (InDivSet.cancel (y := FieldLetter.al) (N := p ^ m * flatExp r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (coordZero FieldLetter.al) (p ^ m * flatExp r s l m) + (Finsupp.single (coordZero FieldLetter.be) (p ^ m * flatExp r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ deg p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := support_mul_add hI
    have h3 := PowerLocus.ev_monomial_dGe (dep := depOne r m) (fun _ => le_rfl) (powPoint_isobaric_indFil (p := p)
      (K := AbcFoundations.JetTheory.Kb p) (r := r) (m := m)) I
    rw [tr_zero, AlgHom.id_apply] at h3
    have h4 := mem_dGe.1 h3 c hc
    have h5 := deg_nonneg (p := p) (PowerLocus.zero_le_towerIndicator ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r))) b
    rw [deg_add]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := exists_par (p := p) (K := AbcFoundations.JetTheory.Kb p) (m := m) v j
    have h3 := mem_valGe.1 ((mem_polynomialClass.1 hP).2 v (ex r j) (by omega) (ex_mem (by omega) j).2) I
    have h4 := dvd_ev (M := (ex r j - 1) * (TT m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := numeric (T := TT m) (e := ex r j) (l := l) (s := s) (m := m) (x := deg p 1 I)
        (by rw [TT]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [TT] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, uni_zero, ← hb] at h4
    exact le_of_dvd (h4.mul_right _) hI

end AbcNumberFields.A
