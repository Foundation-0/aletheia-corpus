import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

open MvPolynomial

namespace SiegelZilberPink.F

private lemma coeff_mul_mem_subfield {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

private lemma coeff_prod_mem_subfield {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => coeff_mul_mem_subfield ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

private lemma coeff_X_mem_subfield {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

private lemma eval_mul_of_isHomogeneous {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

private lemma eval_rat_eq_zero_iff {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (rat θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : rat θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [rat, div_eq_inv_mul]
  rw [h, eval_mul_of_isHomogeneous hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

private lemma rat_div_rat {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : rat θ c₀ τ b / rat θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

private lemma degLe_of_div_eq {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : DegLe E d x) : DegLe E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

private lemma exists_form_of_not_mem {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : Closed X (formsOver θ Qb) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ Qb) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, hfT, hfp⟩ := hf
  obtain ⟨m, F, hFh, hFc, rfl⟩ := hT hfT
  exact ⟨F, ⟨m, hFh⟩, hFc, fun τ hτ => hτ.2 _ hfT, hfp⟩

private lemma isAlgClosed_algebraicNumbers : IsAlgClosed Qb :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

end SiegelZilberPink.F

theorem SiegelZilberPink.F.P4_of : SiegelZilberPink.F.RationalSpecialisation → SiegelZilberPink.F.K2 → SiegelZilberPink.F.K3 → SiegelZilberPink.F.P1 → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P4 := by
  intro hS2 hK2 hK3 _ hP2 _ A κ _ X θ 𝒯 Spc sp Cx ζ hM hSp hCx s
  obtain ⟨c, k, hck⟩ := hCx
  obtain ⟨e, he⟩ := hS2 s
  refine ⟨c * e ^ k, k, fun d p hp hdeg => ?_⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | Spc S ∧ (∃ N ≤ c * (e * d) ^ k, Cx S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (c * (e * d) ^ k)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, hSN⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, hSN⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ SiegelZilberPink.F.Qb) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, hdef⟩ := hSp.sub S hS
    exact SiegelZilberPink.F.exists_form_of_not_mem (((hK3 A κ X θ).1 S hsub.1).2.1 _ hdef) hp hpS
  choose! F hFh hFc hFz hFp using hF
  obtain ⟨T, hT𝒯, hTp⟩ := hM.chi p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have hGc : ∀ n, G.coeff n ∈ SiegelZilberPink.F.Qb :=
    SiegelZilberPink.F.coeff_mul_mem_subfield
      (SiegelZilberPink.F.coeff_prod_mem_subfield _ _ fun i _ => SiegelZilberPink.F.coeff_X_mem_subfield _ i)
      (SiegelZilberPink.F.coeff_prod_mem_subfield _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have hevalG : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := SiegelZilberPink.F.rat θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have hdegx : SiegelZilberPink.F.DegLe (Subfield.closure (s : Set ℂ)) d x :=
    SiegelZilberPink.F.degLe_of_div_eq (fun a b => SiegelZilberPink.F.rat_div_rat hc₀ a b) hdeg
  have hGx : eval x G ≠ 0 := by
    rw [hevalG]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp hTp i hi
    · obtain ⟨m, hm⟩ := hFh S (hfin.mem_toFinset.mp hS)
      exact fun h => hFp S (hfin.mem_toFinset.mp hS) ((SiegelZilberPink.F.eval_rat_eq_zero_iff hm hc₀).1 h)
  obtain ⟨x', hx'Z, hGx', hdeg'⟩ := he κ x c₀ d G hx₀ hdegx hGc hGx
  rw [hevalG] at hGx'
  have := SiegelZilberPink.F.isAlgClosed_algebraicNumbers
  have hdefX : SiegelZilberPink.F.DefOver θ SiegelZilberPink.F.Qb X := (hSp.sub X hSp.top).2
  have hle : SiegelZilberPink.F.aff θ c₀ X ≤ SiegelZilberPink.F.relOver SiegelZilberPink.F.Qb x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 hdefX SiegelZilberPink.F.Qb inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', hp'hz, hp'c₀, hp'rat⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' hx'Z ⟨T, hT𝒯, left_ne_zero_of_mul hGx'⟩
  have hp'X : p' ∈ X := hp'hz.1
  have hp'sp : p' ∈ sp p := by
    obtain ⟨⟨hspS, hpsp⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, hdef⟩ := hSp.sub _ hspS
    obtain ⟨T', hT', hspeq⟩ := ((hK3 A κ X θ).1 _ hsub.1).2.1 _ hdef
    rw [hspeq] at hpsp ⊢
    refine ⟨hp'X, fun f hf => ?_⟩
    obtain ⟨m, P, hPh, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (SiegelZilberPink.F.eval_rat_eq_zero_iff hPh hc₀).2 (hpsp.2 _ hf)
    exact hp'hz.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m hPh
  have hdegp' : SiegelZilberPink.F.DegLe ⊥ (e * d) (θ p') :=
    SiegelZilberPink.F.degLe_of_div_eq (fun a b => by rw [← hp'rat, SiegelZilberPink.F.rat_div_rat hp'c₀]) hdeg'
  obtain ⟨N, hN, hCxN⟩ := hck (e * d) p' hp'X hdegp'
  have hpsp' : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' hp'X).1.1, ⟨N, hN, hCxN⟩, hpn⟩
    obtain ⟨m, hm⟩ := hFh _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← hp'rat]
      exact (SiegelZilberPink.F.eval_rat_eq_zero_iff hm hp'c₀).2 (hFz _ hmem p' (hSp.least p' hp'X).1.2)
    exact right_ne_zero_of_mul hGx' (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have hsp : sp p' = sp p :=
    le_antisymm ((hSp.least p' hp'X).2 ⟨(hSp.least p hp).1.1, hp'sp⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' hp'X).1.1, hpsp'⟩)
  exact ⟨N, hN.trans_eq (by ring), hsp ▸ hCxN⟩
