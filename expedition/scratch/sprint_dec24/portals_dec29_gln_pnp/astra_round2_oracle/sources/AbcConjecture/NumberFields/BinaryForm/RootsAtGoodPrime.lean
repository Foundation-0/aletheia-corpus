module
public import AbcConjecture.NumberFields.BinaryForm.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm

open AbcFoundations Polynomial

namespace RootsAt

section Forms

variable {R : Type} [CommRing R] {q : ℕ}

theorem add_eq_of_coeff_ne_zero {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem finsupp_eq_of_add_eq {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) : d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem affinePart_eq_sum (G : MvPolynomial (Fin 2) R) :
    affinePart G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [affinePart, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem coeff_affinePart_of_add_eq {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (affinePart G).coeff (d 1) = G.coeff d := by
  rw [affinePart_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb hbd
    by_cases h1 : d 1 = b 1
    · exact absurd (finsupp_eq_of_add_eq (by rw [add_eq_of_coeff_ne_zero hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) hbd
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem coeff_affinePart_eq_zero {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (affinePart G).coeff j = 0 := by
  rw [affinePart_eq_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := add_eq_of_coeff_ne_zero hG (MvPolynomial.mem_support_iff.1 hb)
  have hne : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, hne]

theorem coeff_affinePart_self {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (affinePart G).coeff q = formEval G 0 1 := by
  have h := coeff_affinePart_of_add_eq hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, formEval, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb hbd
    have hsum := add_eq_of_coeff_ne_zero hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => hbd (finsupp_eq_of_add_eq (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem eq_of_affinePart_eq {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : affinePart G = affinePart H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeff_affinePart_of_add_eq hG d hd, ← coeff_affinePart_of_add_eq hH d hd, h]
  · have hG0 : G.coeff d = 0 := by
      by_contra h'; exact hd (add_eq_of_coeff_ne_zero hG h')
    have hH0 : H.coeff d = 0 := by
      by_contra h'; exact hd (add_eq_of_coeff_ne_zero hH h')
    rw [hG0, hH0]

theorem natDegree_affinePart {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : formEval G 0 1 ≠ 0) : (affinePart G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeff_affinePart_self hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => coeff_affinePart_eq_zero hG hN

theorem isHomogeneous_C_mul_prod (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem affinePart_C_mul_prod (c : R) (θ : Fin q → R) :
    affinePart (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [affinePart, map_prod, Polynomial.algebraMap_eq]

end Forms

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem mem_span_p_iff (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem exists_root_coeff_zero_eq (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have hmon : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hρa⟩ := HenselianRing.is_henselian _ hmon (WittVector.teichmuller p a) (by
      rw [mem_span_p_iff, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha, mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (mem_span_p_iff p _).1 hρa
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end RootsAt

open RootsAt

theorem rootsAt : RootsAt := by
  intro p _ q G _ hG hg Δ₀ u w hΔ hrel
  classical
  set f := affinePart G with hfdef
  set φ : WittVector p (JetTheory.Kb p) →+* JetTheory.Kb p := WittVector.constantCoeff
  have hg0 : formEval G 0 1 ≠ 0 := hg.ne_zero
  have hdeg : f.natDegree = q := natDegree_affinePart hG hg0
  have hlead : f.leadingCoeff = formEval G 0 1 := by
    rw [leadingCoeff, hdeg, hfdef, coeff_affinePart_self hG]
  have hf0 : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (formEval G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have hdegb : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), hdeg]
  have hc : φ Δ₀ ≠ 0 := (hΔ.map φ).ne_zero
  have hbar : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ Δ₀) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ Δ₀)⁻¹ * u.map φ, Polynomial.C (φ Δ₀)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ Δ₀)⁻¹ * u.map φ * fb + Polynomial.C (φ Δ₀)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ Δ₀)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [hbar, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := JetTheory.Kb p) (B := JetTheory.Kb p) (p := fb)
    simpa [aroots, hdegb] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → JetTheory.Kb p := fun v => (e.symm v : JetTheory.Kb p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have hfb0 : fb ≠ 0 := fun h => by simp [h] at hdegb; omega
  have hroot : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots hfb0).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have hder : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) hbar
    simp only [eval_add, eval_mul, hroot v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (JetTheory.Kb p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    exists_root_coeff_zero_eq p f (by rw [hlead]; exact hg) (a v) (hroot v) (hder v)
  choose θ hθr hθa using hL
  have hθ0 : (fun v => (θ v).coeff 0) = a := funext hθa
  have hθinj : Function.Injective θ := fun v v' h => ha (by rw [← hθa, ← hθa, h])
  refine ⟨θ, by rw [hθ0]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map hθinj Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots hf0).2 (hθr v)
  have hcardθ : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcardθ, ← hdeg]; exact card_roots' f)
  have hfac : f = Polynomial.C (formEval G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, hcardθ, hdeg])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine eq_of_affinePart_eq hG (isHomogeneous_C_mul_prod _ θ) ?_
  rw [affinePart_C_mul_prod, ← hfdef]
  exact hfac

end AbcNumberFields.BinaryForm
