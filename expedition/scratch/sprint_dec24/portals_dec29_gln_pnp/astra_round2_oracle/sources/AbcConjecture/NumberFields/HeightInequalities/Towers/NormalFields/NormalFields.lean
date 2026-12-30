module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.NormalFields.Quotients
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.NormalFields.Directions

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.NormalFields
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)
open AbcNumberFields.Extra.Towers.Normal.NormalFields.Quotients AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem pow_hundred_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem add_two_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := pow_hundred_le_of_fair hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem thousand_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := pow_hundred_le_of_fair hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := add_two_le hG b; omega).trans (le_iterate hG k (G b))

theorem iterate_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (le_iterate h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (b : ℕ) : G b ≤ G' b :=
  iterate_le_of_step h (i := 1) (by norm_num) b

theorem pow_le_two_pow (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem add_four_le_sq (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem add_le_mul_of_two_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem pow_eight_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := add_four_le_sq _
  have h1 := pow_hundred_le_of_fair h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := iterate_le_of_step h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem eliminantSize_le (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    Chevalley.eliminantSize M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold Chevalley.eliminantSize
  refine (pow_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem transferSize_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) :
    Chevalley.transferSize (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with hMdef
  set Q := a + M + 4 with hQdef
  have hM : 1000 ≤ M := thousand_le h.1 _
  have hQ8 : Q ^ 8 ≤ G' g := pow_eight_le h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hQ8)
  have heS := eliminantSize_le M Q (by omega)
  have heS2 : 2 ≤ Chevalley.eliminantSize M M := by
    unfold Chevalley.eliminantSize
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have hq8 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have e3 : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := hq8
  have hbase : Chevalley.eliminantSize M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc Chevalley.eliminantSize M M + (M + 1) + 3 ≤ Chevalley.eliminantSize M M * (M + 4) := by
          have := add_le_mul_of_two_le heS2 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul heS Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold Chevalley.transferSize
  conv_lhs => unfold Chevalley.eliminantSize
  calc (Chevalley.eliminantSize M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) e3

theorem trace_bound_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((Chevalley.eliminantSize (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have hGg : G g ≤ G (G (G g)) := le_iterate h.1 2 (G g)
  have hGGg : G (G g) ≤ G (G (G g)) := le_iterate h.1 1 (G (G g))
  have hQ8 := pow_eight_le h g
  set M := G (G (G g)) with hMdef
  set Q := a + M + 4 with hQdef
  have hM : 1000 ≤ M := thousand_le h.1 _
  set eS := Chevalley.eliminantSize M M with heSdef
  have heS : eS ≤ 2 ^ (8 * Q ^ 4) := eliminantSize_le M Q (by omega)
  have hexp : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq1 : 1 ≤ Q := by omega
  have hq2 : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1 (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1 (by norm_num)
  have hq5 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have hq13 : 13 ≤ Q ^ 5 := by omega
  have hq8 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : eS ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc eS ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left heS M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right hq1 hexp
      _ ≤ 2 ^ (Q * Q) := pow_le_two_pow Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have e4 : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h6 : (eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : eS ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left heS 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with hEdef
  have hP : (eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eS ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h6 h3) hsq
      _ = 2 ^ E := by rw [hEdef, pow_add, pow_add]
  have h1P : 1 + (eS ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eS ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have hGQ : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have hexpo : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [hEdef]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul hGQ h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) hexpo

theorem size_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := pow_hundred_le_of_fair h.1 (G g)
  have h2 : G (G g) ≤ G' g := iterate_le_of_step h (i := 2) (by norm_num) g
  have hG := thousand_le h.1 g
  have hma : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with hudef
  have huPowMono : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := huPowMono.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := huPowMono.trans (h1.trans h2)

theorem hasRelation_mono {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : HasRelation e R t) : HasRelation e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem exceptional_mono {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, BoundedLaws.bounded_mono he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem sheet_size_mono (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.Size ρ g) : 𝒮.Size ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), BoundedPoly g q → BoundedPoly g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => BoundedLaws.bounded_mono hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => BoundedLaws.bounded_mono hg (hρ i)⟩

theorem quotOfSize_comp {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : QuotOfSize g (w ∘ f) v) : QuotOfSize g w v := by
  obtain ⟨p, q, hp, hq, hne, heq⟩ := h
  refine ⟨rename f p, rename f q, BoundedLaws.bounded_rename hp f, BoundedLaws.bounded_rename hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem ht_nonneg (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end AbcNumberFields.Extra.Towers.Normal.NormalFields

namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)
open AbcNumberFields.Extra.Towers.Normal.NormalFields AbcNumberFields.Extra.Towers.Normal.NormalFields.Quotients
  AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions

theorem normalFieldsOf : NormalFieldsOf := by
  intro hT hS hRW a G G' hstep hSheet hGW hWS hVS σ _ _ r 𝓛 g x V A ha hρ hsize hAt
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := add_two_le hstep.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hheight : 1 ≤ 𝓛.height := by
    unfold Locus.height
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (𝓛.c k)]
  have hgg : G g ≤ G' g := le_of_step hstep g
  have hpow : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases hSheet σ r 𝓛 g x V A ρ ha' hρ hsize hAt with hrel | ⟨γ, _, 𝒮, c, ϑ, hSz, hc, hval, hreg, hcoord, hq,
    hAsl, hlast⟩
  · exact Or.inr (Or.inl (hasRelation_mono hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht_def
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have hGm : Monotone G := hstep.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have hSz' : 𝒮.Size ρ (G (G g)) := sheet_size_mono 𝒮 ρ h1 hSz
  obtain ⟨κ, _, V', hV'b, hV'⟩ := hVS γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' hSz
  obtain ⟨ι, κ₂, _, _, Y, hι, hYb, hY⟩ := hWS γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl hSz'
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have hγm : card (γ ⊕ Bool) ≤ m := by
    have := hSz.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' hγm hι (fun i => BoundedLaws.bounded_mono h2 (hV'b i))
    (fun i => BoundedLaws.bounded_rename (hYb i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hreg', hco⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, ϑ₀, hw⟩ := hGW γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' hSz hvalid hreg' (by rw [hco]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ ϑ₀ hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨hval, hreg, by
    show 𝒮.coord c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hcoord]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with hexc | ⟨yΩ, hyΩ⟩
  · left
    refine exceptional_mono (transferSize_le hstep g) ?_
    obtain ⟨H, hH, hb, hz⟩ := hexc
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have hsol : Chevalley.Soluble Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨yΩ, fun i => ?_⟩
    have := hyΩ i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, instE, yE, hdeg, hhtE, hyE⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => hYb i) hsol
  obtain rfl : instE = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, ϑ₀, hw, hzy, hqy⟩ := (hY E (algebraMap ℚ E ∘ c)).2 yE hyE
  classical
  set eS := Chevalley.eliminantSize m m
  set N := eS ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (eS : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.height) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.height) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.height) := by simp
      _ ≤ G g * (G g * 𝓛.height) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSz.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have heS : 1 ≤ eS := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (eS : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast heS)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => ht_nonneg (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, h1', hlog, hz'ht, hspan0, hdirs⟩ := hRW γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image yE) z q t₀ ϑ₀ hw (hdeg.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => hhtE l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using hqy b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * eS ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    trace_bound_le hstep g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * eS ^ 3 * (1 + G g ^ 2) with hK_def
  have hh_def : h = (eS : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N eS
  have hGg1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.height := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.height := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * eS ^ 3 * (1 + ∑ j, ht (c j)) := by rw [hh_def]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * eS ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.height) := by gcongr
      _ = K * 𝓛.height := by rw [hK_def]; push_cast; ring
  have hh0 : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.height ≤ G g * (1 + K) * 𝓛.height :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.height ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ ϑ₀ _ hz'ht hw.2.1 hspan0 with hrel | hspan
  · refine Or.inr (Or.inl (hasRelation_mono hgg ?_ hrel))
    rw [abs_of_nonneg hh0]
    calc (G g : ℝ) * (𝓛.height + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.height + K * 𝓛.height) := by gcongr
      _ = G g * (1 + K) * 𝓛.height := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.logSlope c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (size_le hstep g (card γ) (card σ) r 𝓛.s hSz.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans hpow
    · exact (hz'ht b k).trans hΛ
  · intro b l
    refine quotOfSize_mono (size_le hstep g (card γ) (card σ) r 𝓛.s hSz.1 hs ha).1 ?_
    refine quotOfSize_mul_logSlope 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) hSz.2.1 hSz.2.2.1 (hSz.2.2.2.1 l)
      (quotOfSize_comp (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact normal_of_directions 𝓛 x V A hAt ρ hρ 𝒮 c ϑ hcoord hAsl z' m₀ m₁ h0 h1' _ (hlog.trans hΛ) hspan
      (hdirs t ϑ hreg)

end AbcNumberFields.V.Four
