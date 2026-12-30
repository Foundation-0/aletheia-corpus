module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements
public import AbcConjecture.Preliminaries.WittJets.Truncation

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem lowZero_mono {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WittJetsTheory.RFil.Z m w) :
    WittJetsTheory.RFil.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def lowZeroSubgroup (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | WittJetsTheory.RFil.Z n w}
  add_mem' hx hy := (WittJetsTheory.Iso.high_add hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def lowZeroFil [CharP S p] : WittJetsTheory.Fil (WittVector p S) where
  F x := lowZeroSubgroup (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := lowZero_mono (by omega) (WittJetsTheory.RFil.Z.mul ha hb)

theorem lowZeroFil_mono [CharP S p] : Monotone (lowZeroFil p S).F :=
  fun _ _ hxy _ hw => lowZero_mono (by omega) hw

theorem coeff_add_of_lowZero {n : ℕ} (x y : WittVector p S) (hy : WittJetsTheory.RFil.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have sel : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WittJetsTheory.RFil.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [sel, if_neg (not_not.2 hl)]
  have hs := WittJetsTheory.Iso.high_add h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [sel, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, sel, sel, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem lowZero_sum {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WittJetsTheory.RFil.Z n (f i)) :
    WittJetsTheory.RFil.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WittJetsTheory.Iso.high_add (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeff_mul_of_lowZero [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WittJetsTheory.RFil.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem coeff_zero_eval₂_tr {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WittJetsTheory.Iso.tr j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WittJetsTheory.Iso.tr j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WittJetsTheory.Iso.tr_trunc j (a i)
  exact WittJetsTheory.truncate_eq_iff.1 h 0 (Nat.zero_le j)

theorem sub_tr_lowZero (a : WittVector p S) (j : ℕ) :
    WittJetsTheory.RFil.Z (j + 1) (a - WittJetsTheory.Iso.tr j a) ∧ (a - WittJetsTheory.Iso.tr j a).coeff (j + 1) = a.coeff (j + 1) := by
  have sel : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have htr : WittJetsTheory.Iso.tr j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [sel]
    simp [WittJetsTheory.Iso.tr]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WittJetsTheory.Iso.tr j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [htr]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [sel, if_neg (by omega)]
  · rw [sel, if_pos (by omega)]

end AbcNumberFields.SharpDiscriminant.Aux

open MvPolynomial AbcNumberFields.SharpDiscriminant.Aux in
theorem AbcNumberFields.SharpDiscriminant.Aux.topCoeffLinearOf : ∀ (p : ℕ) [Fact p.Prime], AbcNumberFields.SharpDiscriminant.Aux.TopCoeffLinearOf p := by
  intro p _
  unfold AbcNumberFields.SharpDiscriminant.Aux.TopCoeffLinearOf AbcNumberFields.SharpDiscriminant.Aux.TopCoeffLinear
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WittJetsTheory.Iso.tr j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZ : ∀ i, WittJetsTheory.RFil.Z (j + 1) (h i) := fun i => (sub_tr_lowZero (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (lowZeroFil p S) 0 (j + 1) P.totalDegree t h P lowZeroFil_mono
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      lowZero_mono (by simp) (hZ i)⟩) le_rfl).2
  have eth : t + h = a := by funext i; simp [hh]
  rw [eth] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hRZ : WittJetsTheory.RFil.Z (j + 2) R := lowZero_mono (by simp; omega) hT'
  have hterm : ∀ i ∈ (Finset.univ : Finset σ), WittJetsTheory.RFil.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => lowZero_mono (by simp) (WittJetsTheory.RFil.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZ i))
  have hsum := lowZero_sum Finset.univ _ (j + 1) hterm
  have hY := WittJetsTheory.Iso.high_add hsum.1 (lowZero_mono (by omega) hRZ)
  have eP : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [eP, coeff_add_of_lowZero _ _ hY.1, hY.2, hsum.2, hRZ (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_of_lowZero _ _ (hZ i), ht, coeff_zero_eval₂_tr, (sub_tr_lowZero (a i) j).2]
