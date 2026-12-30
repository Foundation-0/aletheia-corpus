module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
public import AbcConjecture.Foundations.HarderNarasimhan.SectionProducts.TensorImages
public import AbcConjecture.Foundations.HarderNarasimhan.SectionProducts.Multiplication
import AbcConjecture.Foundations.HarderNarasimhan.HermiteInterpolation.CoefficientColumns
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace SectionProducts
open PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem map_mult_directSum_le {U U' U'' : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ U'' (i + j)) (e e' n : ℕ) :
    ((directSumSub fun i : Fin e => U i).tens (directSumSub fun j : Fin e' => U' j)).map (mult K e e' n) ≤
      directSumSub fun r : Fin n => U'' r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_tens.1 hx
  refine (mem_directSumSub _ _).2 fun r => ?_
  have sum : (fun _ : Unit => act M.W (mult K e e' n) x r) = ∑ q, mult K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [act_apply]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [mult]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(mem_directSumSub _ _).1 (col q.2) q.1, (mem_directSumSub _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem word_directSumSub {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, PP.Word 𝒰 Unit (A j)) :
    PP.Word 𝒰 J (directSumSub A) := by
  rw [directSumSub, ← Finset.inf_univ_eq_iInf]
  exact PP.Word.finsetInf _ fun j _ => (hA j).comap _

theorem linearFormProduct_lt (D : Data M k) (n : ℕ) : D.linearFormProduct.natDegree + n < n + 2 * D.RR + 1 := by
  have deg : D.linearFormProduct.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => HermiteInterpolation.natDegree_rowLinearForm_pow_le _ _ _)
  rw [← Finset.mul_sum, ← Data.RR] at deg
  omega

theorem hFam_eq (D : Data M k) {d n m N : ℕ} (hm : m = min d (2 * D.RR)) (hN : N = n + 2 * D.RR) :
    D.hFam (d + 1) (n + 1) = (D.GeneratedSections (m + 1) (N + 1)).comap (mulBy D.linearFormProduct (n + 1) (N + 1)) := by
  rw [hm, hN, Data.hFam, Nat.add_min_add_right, add_right_comm n 1]

structure Setting (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data M k) : Prop where
  prod : HasProductLengths 𝒰 𝒰'
  word : ∀ v a, PP.Word 𝒰 Unit ((D.z v).step a)
  word' : ∀ v a, PP.Word 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace Setting
variable {D D' D'' : Data M k} (h : Setting 𝒰 𝒰' D D' D'')
include h

theorem RR : D''.RR = D.RR + D'.RR := by simp only [Data.RR, h.R, Finset.sum_add_distrib]

theorem linearFormProduct : D''.linearFormProduct = D.linearFormProduct * D'.linearFormProduct := by
  simp only [Data.linearFormProduct, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem Gam (d d' : ℕ) : ((D.Gam (d + 1)).tens (D'.Gam (d' + 1))).map (mult K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.Gam (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (map_mono _ (tens_mono (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.tens_map (word_directSumSub fun _ => h.word v _) (word_directSumSub fun _ => h.word' v _), map_map, h.g', h.g'',
    mult_mul_formMat, ← map_map]
  refine map_mono _ (map_mult_directSum_le (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (U'' := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (Fil.inf_le_box_step ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem map_mult_tens_sections_le {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.GeneratedSections (d + 1) (n + 1)).tens (D'.GeneratedSections (d' + 1) (n' + 1))).map (mult K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.GeneratedSections (d + d' + 1) (n + n' + 1) := by
  have word := (D.word_hFam h.word 0 (d + 1)).2
  have word' := (D'.word_hFam h.word' 0 (d' + 1)).2
  refine map_le_iff.2 (h.prod.iSup_tens_iSup_le (fun _ => word.map _) (fun _ => word'.map _) fun i j => ?_)
  rw [← map_le_iff, ← h.prod.tens_map word word', map_map,
    mult_mul_mulBy (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← map_map, ← pow_add]
  exact (map_mono _ (h.Gam d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem hFam (d d' n n' : ℕ) :
    ((D.hFam (d + 1) (n + 1)).tens (D'.hFam (d' + 1) (n' + 1))).map (mult K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.hFam (d + d' + 1) (n + n' + 1) := by
  have RR := h.RR
  have le : min d (2 * D.RR) + min d' (2 * D'.RR) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.hFam_mono le _)
  rw [hFam_eq D rfl rfl, hFam_eq D' rfl rfl,
    hFam_eq D'' (m := min d (2 * D.RR) + min d' (2 * D'.RR)) (N := n + 2 * D.RR + (n' + 2 * D'.RR)) (by omega)
      (by omega), map_le_iff, comap_comap, h.linearFormProduct, ← mult_mul_mulBy (linearFormProduct_lt D n) (linearFormProduct_lt D' n'), ← comap_comap]
  exact (comap_tens_le ..).trans (comap_mono _ (map_le_iff.1 (h.map_mult_tens_sections_le (by omega) (by omega))))

theorem fib {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.labelWordSubbundle (d + 1)).fib p ⊓ (D'.labelWordSubbundle (d' + 1)).fib p ≤ (D''.labelWordSubbundle (d + d' + 1)).fib p := by
  rw [D.labelWordSubbundle_fib _ hp, D'.labelWordSubbundle_fib _ hp, D''.labelWordSubbundle_fib _ hp]
  refine le_trans ?_ (map_mono _ (h.hFam d d' d d'))
  rw [map_map, evRow_mul_mult, ← map_map,
    h.prod.tens_map (D.word_hFam h.word _ _).1 (D'.word_hFam h.word' _ _).1]
  exact fun y hy => mem_map_selection_iff.2 ⟨fun _ => y (), mem_tens.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem step {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.hn.fib p).step a ⊓ (D'.hn.fib p).step b ≤ (D''.hn.fib p).step (a + b) := by
  have bot : ∀ E : Data M k, (E.labelWordSubbundle 0).fib p = ⊥ := fun E => by rw [E.labelWordSubbundle_fib _ hp, E.hFam_zero, PP.Sub.map_bot]
  simp only [Data.hnCurve_fiber_step]
  rcases ha : D.idx a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.idx b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.fib hp d d').trans (Subbundle₂.fib_mono (D''.hFam_mono ?_) p)
  have ceil := Int.ceil_add_le a b
  have RR := h.RR
  simp only [Data.idx] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.hn.fib p = D.hn.fib p ⊞₂ D'.hn.fib p :=
  (Fil.box_eq_of_levels (h.step hp) (by
    simp only [Data.mean_fib _ hp, h.z, Fil.mean_box, Finset.sum_add_distrib, le_refl])).symm
end Setting

end SectionProducts
end HarderNarasimhan
end AbcFoundations
