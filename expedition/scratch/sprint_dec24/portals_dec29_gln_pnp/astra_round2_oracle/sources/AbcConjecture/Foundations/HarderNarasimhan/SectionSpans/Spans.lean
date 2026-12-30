module

public import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.LagrangeBound
public import AbcConjecture.Foundations.HarderNarasimhan.HermiteInterpolation.KernelAndImage
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ExactSequences

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace SectionSpans
open PP.Sub FiniteLengthSystem BundleJets
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem mulBy_add (p q : K[X]) (e e' : ℕ) : mulBy (p + q) e e' = mulBy p e e' + mulBy q e e' := by
  ext i j
  simp [mulBy, add_mul]

theorem mulBy_C_mul (c : K) (p : K[X]) (e e' : ℕ) : mulBy (C c * p) e e' = c • mulBy p e e' := by
  ext i j
  simp [mulBy, mul_assoc]

theorem val_X_pow (p : K × K) {d j : ℕ} (h : j ≤ d) : HermiteInterpolation.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [HermiteInterpolation.val_eq_sum, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem evRow_mul_mulBy (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    evRow p e' * mulBy q e e' = HermiteInterpolation.val p m q • evRow p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := HermiteInterpolation.val_mul p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [HermiteInterpolation.val_eq_sum, val_X_pow p hj] at h
  exact h

theorem exists_val_ne_zero {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, HermiteInterpolation.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [val_X_pow p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [val_X_pow p le_rfl, h]⟩

theorem exists_eq_mul_add {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = rowLinearForm g 0 * u + C c * rowLinearForm g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := HermiteInterpolation.exists_formMat_mulVec hg (HermiteInterpolation.cf (n + 2) p)
  rw [HermiteInterpolation.formMat_mulVec] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (HermiteInterpolation.degree_comb_lt g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [HermiteInterpolation.eq_of_coeffColumn_eq deg (HermiteInterpolation.degree_comb_lt g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem ker_jetMat {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    comap (jetMat g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (mulBy (rowLinearForm g 0 ^ q) m (m + q)) := by
  refine comap_bot_eq_map_top ?_ fun x hx => ?_
  · ext i j
    exact congrFun (HermiteInterpolation.jetMat_pow_mul hg q (HermiteInterpolation.degree_X_pow_lt j)) i
  · obtain ⟨f, hf, rfl⟩ := HermiteInterpolation.exists_coeffColumn_eq x
    obtain ⟨u, hu, rfl⟩ := HermiteInterpolation.exists_eq_pow_mul hg hf hx
    exact ⟨_, HermiteInterpolation.mulBy_mulVec _ hu _⟩

section Words
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem word_iInf (h : ∀ j, PP.Word 𝒰 ι (A j)) : PP.Word 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ PP.Word.finsetInf _ fun j _ => h j

theorem word_iSup (h : ∀ j, PP.Word 𝒰 ι (A j)) : PP.Word 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ PP.Word.finsetSup _ fun j _ => h j
end Words

variable {e e' e'' : ℕ}

def span (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (mulBy (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem span_le (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (mulBy (X ^ i) e e') ≤ B) : span A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem le_span {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (mulBy p e e') ≤ span A e' := by
  have sum : mulBy p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • mulBy (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [mulBy, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, mulBy, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine map_sum_le _ _ fun i hi => (map_smul_le _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem span_self (A : M.Sub (Fin e)) : span A e = A := by
  refine le_antisymm (span_le le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, mulBy_one, PP.Sub.map_one]
  · simpa [mulBy_one] using le_span (A := A) (p := 1) (e' := e) (by simp)

theorem span_bot (e e' : ℕ) : span (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [span]

theorem span_mono {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : span A e' ≤ span B e' :=
  iSup_mono fun _ => map_mono _ h

theorem span_le_of_mul {a : Fam M} (ha : a.Mul) (he : e ≤ e') : span (a e) e' ≤ a e' :=
  span_le he fun i hi => map_mulBy_le ha fun j hj => by rw [natDegree_X_pow]; omega

theorem map_span_le (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (span A e').map (mulBy q e' e'') ≤ span A e'' := by
  refine map_le_iff.2 (span_le he fun i hi => map_le_iff.1 ?_)
  rw [map_map, mulBy_mul_mulBy q (by simpa using hi)]
  exact le_span (by have := natDegree_mul_X_pow_le q i; omega)

theorem span_le_span_span (he : e ≤ e') (he' : e' ≤ e'') : span A e'' ≤ span (span A e') e'' := by
  refine span_le (he.trans he') fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← mulBy_mul_mulBy _ (e' := e') (by simpa using ha), ← map_map]
  exact (map_mono _ (le_span (by simpa using ha))).trans (le_span (by simpa using hb))

theorem ev_span {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (span A e').map (evRow p e') = A.map (evRow p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine map_le_iff.2 (span_le he fun i hi => map_le_iff.1 ?_)
    rw [map_map, evRow_mul_mulBy p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact map_smul_le _ _ _
  · obtain ⟨j, hj, val⟩ := exists_val_ne_zero hp m
    rw [← map_smul_of_isUnit val.isUnit, ← evRow_mul_mulBy p (by simpa using hj) rfl, ← map_map]
    exact map_mono _ (le_span (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem span_succ_le (j : ℕ) : span A (e + j + 1) ≤
    (span A (e + j)).map (mulLin (g 0 0) (g 0 1) (e + j)) ⊔ A.map (mulBy (rowLinearForm g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine span_le (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := exists_eq_mul_add hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, mulBy_add, mulBy_C_mul]
  refine (map_add_le _ _ _).trans (sup_le_sup ?_ (map_smul_le _ _ _))
  rw [← mulBy_mul_mulBy _ (e' := e + j) (by omega), ← map_map, mulLin_eq]
  exact map_mono _ (le_span (by omega))

theorem comap_pow_range_le (n : ℕ) :
    comap (mulBy (rowLinearForm g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (mulLin (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (mulLin (g 0 0) (g 0 1) e) := by
  have hp : zeroPt g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (mulLin (g 0 0) (g 0 1) d) = comap (evRow (zeroPt g) (d + 1)) ⊥ := fun d => by
    rw [comap_evRow_bot hp, zeroPt, neg_neg]
  have val : HermiteInterpolation.val (zeroPt g) n (rowLinearForm g 1 ^ n) ≠ 0 := by
    rw [HermiteInterpolation.val_rowLinearForm_pow]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [zeroPt] at h
    linear_combination h
  rw [ker, ker, comap_comap, evRow_mul_mulBy _ (HermiteInterpolation.natDegree_rowLinearForm_pow_le g 1 n) (by omega),
    comap_smul_of_isUnit val.isUnit]

theorem span_inf_le {a : Fam M} (ha : a.Mul) (sat : SatBy a (rowLinearForm g 1) 1) (e j : ℕ) :
    span (a e) (e + j + 1) ⊓ (a (e + j)).map (mulLin (g 0 0) (g 0 1) (e + j)) ≤
      (span (a e) (e + j)).map (mulLin (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := map_mono (mulLin (g 0 0) (g 0 1) (e + j)) (span_le_of_mul ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (span_succ_le hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [eq_of_isEmpty (a 0) ⊥, PP.Sub.map_bot, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := HermiteInterpolation.natDegree_rowLinearForm_pow_le g 1
  have deg₀ := HermiteInterpolation.natDegree_rowLinearForm_le g 0
  have deg₁ := HermiteInterpolation.natDegree_rowLinearForm_le g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (mulLin (g 0 0) (g 0 1) d)).1 := by
    have := comap_pow_range_le (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (mem_comap.2 ⟨f₁, mem_top _, e₁⟩)
  have comm : mulBy (rowLinearForm g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * mulLin (g 0 0) (g 0 1) d =
      mulLin (g 0 0) (g 0 1) (d + 1 + j) * mulBy (rowLinearForm g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [mulLin_eq, mulLin_eq, mulBy_mul_mulBy _ (by have := natDegree_lin_le (g 0 0) (g 0 1); omega),
      mulBy_mul_mulBy _ (by have := deg (j + 1); omega), mul_comm]
  rw [act_act, comm, ← act_act] at e₁ ⊢
  have e₂ : f₁ = act M.W (mulBy (rowLinearForm g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (mem_bot.1 ((SaturatedFamilies.ker_mulLin hl _).le (mem_comap.2 (mem_bot.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (mem_comap.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← mulBy_mul_mulBy _ (e' := d + 1) (by omega), ← act_act]
  exact le_span (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end SectionSpans
end HarderNarasimhan
end AbcFoundations
