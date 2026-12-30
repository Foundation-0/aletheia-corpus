import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

private theorem coeff_killCompl {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hne : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hne]
  | add G H hG hH => simp [hG, hH]

private theorem weight_mapDomain {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem weight_eq_sum_tw (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : Mon dep) :
    weight (fun v : Var dep => p ^ v.1.2) a = ∑ l, tw p a l := by
  simp only [tw, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_add_of_tw (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : Mon dep}
    (h : tw p b = tw p a + tw p c) :
    weight (fun v : Var dep => p ^ v.1.2) b =
      weight (fun v : Var dep => p ^ v.1.2) a + weight (fun v : Var dep => p ^ v.1.2) c := by
  rw [weight_eq_sum_tw, weight_eq_sum_tw, weight_eq_sum_tw, h, ← Finset.sum_add_distrib]
  rfl

private theorem pow_le_tw (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : Mon dep} {u : Var dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ tw p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : Var dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [tw] using h

private theorem tw_single (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : Var dep) (l : ι) :
    tw p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [tw, weight_single]

private theorem tw_D_X {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : Mon dep} {v : Var dep} (ha : a ∈ (D p K I (X v)).support) :
    tw p (Finsupp.single v 1) = tw p a + tw p I := by
  obtain ⟨b, hb, e⟩ := tw_D ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def shiftMap (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (Var dep)) :
    O K dep →ₐ[K] MvPolynomial {v // v ∉ S} (O K dep) :=
  ((killCompl (R := O K dep) Subtype.val_injective).restrictScalars K).comp (cop p dep K)

private theorem coeff_shiftMap {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (Var dep)) (Q : O K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (shiftMap p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_killCompl _ _ _

theorem wittShift : WittShift := by
  intro p _ K _ r n S hS
  classical
  refine ⟨shiftMap p K S, ⟨fun v hv => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_shiftMap S⟩
  · have hvS : v ∈ S := by
      by_contra h
      exact hv ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_shiftMap, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, D_zero]
      rfl
    · by_contra hne
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hne
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (tw_D_X (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := pow_le_tw p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [tw_single, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hvS u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_shiftMap] at hβ
    rw [← weight_mapDomain]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (D_single_X (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (O K (constDepth r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_add_of_tw p (tw_D_X (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeff_D, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : Var (constDepth r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_shiftMap] at ha
    obtain ⟨b, hb, e⟩ := tw_D ha
    rw [← weight_mapDomain, ← weight_add_of_tw p e]
    exact hQ b hb

end AbcNumberFields.Elimination
