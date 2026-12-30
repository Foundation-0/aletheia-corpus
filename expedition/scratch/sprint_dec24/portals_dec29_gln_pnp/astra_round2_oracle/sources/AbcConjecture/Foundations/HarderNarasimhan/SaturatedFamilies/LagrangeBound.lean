module

public import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.Saturation

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace SaturatedFamilies
open PP.Sub FiniteLengthSystem BundleJets
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem evRow_mul_mulLin (p : K × K) (α β : K) (e : ℕ) :
    evRow p (e + 1) * mulLin α β e = (α * p.1 + β * p.2) • evRow p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [mul_mulLin_apply, evRow, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem evRow_smul (c : K) (p : K × K) (e : ℕ) : evRow (c • p) e = c ^ (e - 1) • evRow p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [evRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem ker_mulLin {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : comap (mulLin α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := exists_mul_mulLin_eq_one
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact ker_eq_bot hs

theorem lin_ne_zero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem length_eq_eval_add {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    lg A = lg (M := M) (A.map (evRow p (e + 1))) + lg (M := M) (A.comap (mulLin p.2 (-p.1) e)) :=
  length_eq_length_map_add_length_comap (ker_mulLin (lin_ne_zero hp) e) (comap_evRow_bot hp e) A

theorem ev_comap_mulLin_le {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.comap (mulLin α β e)).map (evRow p e) ≤ A.map (evRow p (e + 1)) := by
  rw [← map_smul_of_isUnit h.isUnit, ← evRow_mul_mulLin, ← PP.Sub.map_map]
  exact map_mono _ (map_comap_le _ A)

theorem ev_mono {a : Fam M} (h : a.Mul) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (evRow p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (map_mono _ (map_le_iff.1 (h α β e))).trans (ev_comap_mulLin_le hl _)

theorem lin_pt_ne_zero {s s' : OnePoint K} (h : s' ≠ s) : (pt s).2 * (pt s').1 + -(pt s).1 * (pt s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [pt]
  · simp [pt]
  · simpa [pt, add_neg_eq_zero] using h

theorem eventually_lin_ne_zero {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (pt s).1 + β * (pt s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := exists_pt (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (pt s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(pt s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (lin_pt_ne_zero hs)

theorem LinProd.eventually_ev_comap_le {q : K[X]} {m : ℕ} (h : LinProd q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.comap (mulBy q e (e + m))).map (evRow (pt s) e) ≤ A.map (evRow (pt s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show mulBy (1 : K[X]) e (e + 0) = 1 from mulBy_one e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, eventually_lin_ne_zero h₀] with s hs hl A
    rw [← mulBy_mul_mulBy _ (e' := e + m) (by have := hq.natDegree_le; omega), ← comap_comap]
    refine (hs _).trans ?_
    have := ev_comap_mulLin_le hl (e := e + m) A
    rwa [mulLin_eq] at this

theorem lagrange (T : Finset (OnePoint K)) : ∃ q, LinProd q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), lg A ≤ ∑ s ∈ T, lg (M := M) (A.map (evRow (pt s) e')) +
      lg (M := M) (A.comap (mulBy q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [mulBy_one]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (lin_ne_zero (pt_ne_zero s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := length_eq_eval_add (pt_ne_zero s) (e := e + T.card) A
    have h₂ := ih e _ rfl (comap (mulLin (pt s).2 (-(pt s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      length_mono₂ (ev_comap_mulLin_le (lin_pt_ne_zero (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [comap_comap, mulLin_eq, mulBy_mul_mulBy _ (by have := hq.natDegree_le; omega), ← mulLin_eq] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem length_fin_zero (A : M.Sub (Fin 0)) : lg A = 0 := by rw [eq_of_isEmpty A ⊥, length_bot₂]

theorem length_le_sum_length_eval (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    lg A ≤ ∑ s ∈ T, lg (M := M) (A.map (evRow (pt s) T.card)) := by
  obtain ⟨q, -, h⟩ := lagrange (M := M) T
  simpa only [length_fin_zero, add_zero] using h 0 _ (zero_add _).symm A

theorem length_le_of_eventually [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, lg (M := M) (A.map (evRow (pt s) e)) ≤ ρ) : lg A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (length_le_sum_length_eval T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem length_saturation_le [Infinite K] {a : Fam M} (h : a.Mul) {ρ : ℝ}
    (hev : ∀ s e, lg (M := M) ((a e).map (evRow (pt s) e)) ≤ ρ) (e : ℕ) : lg (a.satur e) ≤ e * ρ := by
  rw [satur_eq]
  refine length_iSup_le (directed_member h e) fun x => length_le_of_eventually ?_
  filter_upwards [x.2.eventually_ev_comap_le (M := M) e] with s hs
  exact (length_mono₂ (hs _)).trans (hev s _)

theorem tendsto_cofinite_zero {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_length_iSup_eval {a : Fam M} (h : a.Mul) {ρ C : ℝ}
    (hev : ∀ s e, lg (M := M) ((a e).map (evRow (pt s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ lg (a e)) :
    Tendsto (fun s => lg (M := M) (⨆ e, (a e).map (evRow (pt s) e))) cofinite (𝓝 ρ) := by
  have := tendsto_cofinite_zero (f := fun s => ρ - lg (M := M) (⨆ e, (a e).map (evRow (pt s) e))) (c := C)
    (fun s => sub_nonneg.2 (length_iSup_le (ev_mono h (pt_ne_zero s)).directed_le (hev s))) fun T => by
      have h₁ := (hlg _).trans (length_le_sum_length_eval T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        length_mono₂ (le_iSup (α := M.Sub Unit) (fun e => (a e).map (evRow (pt s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end SaturatedFamilies
end HarderNarasimhan
end AbcFoundations
