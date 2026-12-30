import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
namespace PCurvatureTheory.Gain.Rungs
open Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B B' : Set V} {m e : ℕ} {γ M : ℝ}

def InHull (B : Set V) (c : ℝ) (v : V) : Prop := ∀ (φ : Dual ℂ V) (M : ℝ), 0 ≤ M → (∀ x ∈ B, ‖φ x‖ ≤ M) → ‖φ v‖ ≤ c * M

def Near (e : ℕ) (γ : ℝ) (B B' : Set V) : Prop := ∃ E : Submodule ℂ V, finrank ℂ E ≤ e ∧
  ∀ v ∈ B, ∀ φ ∈ E.dualAnnihilator, ∀ M : ℝ, 0 ≤ M → (∀ x ∈ B', ‖φ x‖ ≤ M) → ‖φ v‖ ≤ γ * M

theorem Near.mono (h : Near e γ B B') {e' : ℕ} {γ' : ℝ} (he : e ≤ e') (hγ : γ ≤ γ') : Near e' γ' B B' :=
  h.imp fun _ h => ⟨h.1.trans he, fun v hv φ hφ M hM b => (h.2 v hv φ hφ M hM b).trans (by gcongr)⟩

theorem multilinear_le (f : MultilinearMap ℂ (fun _ : Fin m => V) ℂ) (hM : 0 ≤ M) (hf : ∀ x, (∀ i, x i ∈ B) → ‖f x‖ ≤ M)
    {c : Fin m → ℝ} {v : Fin m → V} (hc : ∀ i, 0 ≤ c i) (hv : ∀ i, InHull B (c i) (v i)) : ‖f v‖ ≤ (∏ i, c i) * M := by
  induction m with
  | zero => simpa using hf v (by simp)
  | succ m ih =>
    have := hv 0 (f.toLinearMap v 0)
      ((∏ i : Fin m, c i.succ) * M) (mul_nonneg (Finset.prod_nonneg fun _ _ => hc _) hM) fun x hx => by
        have := ih (f.curryLeft x) (fun y hy => hf _ (Fin.cases hx hy)) (v := Fin.tail v) (fun i => hc i.succ) fun i => hv i.succ
        rwa [f.toLinearMap_apply, ← Fin.cons_self_tail v, Fin.update_cons_zero]
    simpa [Fin.prod_univ_succ, mul_assoc] using this

variable [FiniteDimensional ℂ V]

theorem exists_inHull (hB : Bornology.IsBounded B) (E : Submodule ℂ V) (hγ : 0 ≤ γ) {v : V}
    (h : ∀ φ ∈ E.dualAnnihilator, ∀ M : ℝ, 0 ≤ M → (∀ x ∈ B, ‖φ x‖ ≤ M) → ‖φ v‖ ≤ γ * M) : ∃ r, v - r ∈ E ∧ InHull B γ r := by
  let q (x : B) : Seminorm ℂ (Dual ℂ V) := (normSeminorm ℂ ℂ).comp (Dual.eval ℂ V x)
  have bd (φ : Dual ℂ V) : BddAbove (Set.range fun x => q x φ) := by
    obtain ⟨M, hM⟩ := (hB.image φ.toContinuousLinearMap).exists_norm_le
    exact ⟨M, Set.forall_mem_range.2 fun x => hM _ ⟨x, x.2, rfl⟩⟩
  have eq (φ) : (⨆ x, q x) φ = ⨆ x, q x φ := Seminorm.iSup_apply (Seminorm.bddAbove_range_iff.2 bd)
  obtain ⟨g, hg, le⟩ := Dual.exists_extension_of_le_seminorm E.dualAnnihilator ((Dual.eval ℂ V v).domRestrict _)
    (p := NNReal.mk γ hγ • ⨆ x, q x) fun φ => h φ φ.2 ((⨆ x, q x) φ) (apply_nonneg _ _) fun x hx => eq φ ▸ le_ciSup (bd φ) ⟨x, hx⟩
  obtain ⟨r, rfl⟩ := (evalEquiv ℂ V).surjective g
  refine ⟨r, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff E _).1 fun φ hφ => ?_, fun φ M hM b => (le φ).trans ?_⟩
  · rw [map_sub, sub_eq_zero]; exact (hg ⟨φ, hφ⟩).symm
  · exact mul_le_mul_of_nonneg_left ((eq φ).trans_le (Real.iSup_le (fun x => b x x.2) hM)) hγ

theorem Near.alternating_le (h : Near e γ B B') (sub : B ⊆ B') (hB : Bornology.IsBounded B') (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (f : V [⋀^Fin m]→ₗ[ℂ] ℂ) (hM : 0 ≤ M) (hf : ∀ x, (∀ i, x i ∈ B') → ‖f x‖ ≤ M) {x : Fin m → V} (hx : ∀ i, x i ∈ B) :
    ‖f x‖ ≤ 4 ^ m * γ ^ (m - e) * M := by
  obtain ⟨E, dim, h⟩ := h
  choose r mem hr using fun i => exists_inHull hB E h₀ (h _ (hx i))
  have term (s : Finset (Fin m)) : ‖f (s.piecewise (x - r) r)‖ ≤ 2 ^ m * γ ^ (m - e) * M := by
    by_cases li : LinearIndependent ℂ (s.piecewise (x - r) r)
    swap
    · rw [f.map_linearDependent _ li, norm_zero]; positivity
    have hs : s.card ≤ e := by
      have : LinearIndependent ℂ fun i : s => (⟨x i - r i, mem i⟩ : E) := .of_comp E.subtype <| by
        convert li.comp (fun i : s => i.1) Subtype.val_injective using 1
        ext i; simp
      simpa using this.fintype_card_le_finrank.trans dim
    refine (multilinear_le f.toMultilinearMap hM hf (c := s.piecewise (fun _ => 2) fun _ => γ) (fun i => ?_) fun i => ?_).trans ?_
    · by_cases hi : i ∈ s <;> simp [hi, h₀]
    · by_cases hi : i ∈ s <;> simp only [Finset.piecewise, hi, ite_true, ite_false, hr]
      intro φ M hM b
      rw [Pi.sub_apply, map_sub]
      nlinarith [norm_sub_le (φ (x i)) (φ (r i)), b _ (sub (hx i)), hr i φ M hM b]
    · simp only [Finset.prod_piecewise, Finset.prod_const, Finset.univ_inter, Finset.card_univ_sdiff, Fintype.card_fin]
      gcongr ?_ * ?_ * _
      · exact pow_le_pow_right₀ one_le_two (by simpa using s.card_le_univ)
      · exact pow_le_pow_of_le_one h₀ h₁ (by omega)
  rw [← sub_add_cancel x r, f.map_add_univ]
  refine (norm_sum_le_of_le _ fun s _ => term s).trans_eq ?_
  norm_num [← mul_assoc, ← mul_pow]

variable {ι : Type*}

noncomputable def minor (k : Fin m → ι) : (ι → ℂ) [⋀^Fin m]→ₗ[ℂ] ℂ := Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft ℂ ℂ k)

theorem minor_apply (k : Fin m → ι) (x : Fin m → ι → ℂ) : minor k x = (Matrix.of fun i j => x i (k j)).det := rfl

theorem minor_le (k : Fin m → ι) {x : Fin m → ι → ℂ} (hM : 0 ≤ M) (h : ∀ i j, ‖x i j‖ ≤ M) : ‖minor k x‖ ≤ (m * M) ^ m := by
  refine (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (A := .of fun i j => x i (k j)) fun i j => h i (k j)).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul, mul_pow]
  gcongr
  exact_mod_cast m.factorial_le_pow

theorem exists_subspace {B : Set (ι → ℂ)} {η : ℝ} (hη : 0 < η) (h : ∀ (k : Fin m → ι) x, (∀ i, x i ∈ B) → ‖minor k x‖ < η ^ m) :
    ∃ E : Submodule ℂ (ι → ℂ), finrank ℂ E < m ∧ ∀ v ∈ B, ∃ z ∈ E, ∀ j, ‖v j - z j‖ ≤ η := by
  induction m with
  | zero => simpa [minor_apply] using h Fin.elim0 Fin.elim0 (by simp)
  | succ m ih =>
    by_cases! H : ∀ (k : Fin m → ι) x, (∀ i, x i ∈ B) → ‖minor k x‖ < η ^ m
    · exact (ih H).imp fun E h => ⟨by omega, h.2⟩
    obtain ⟨k, x, hx, big⟩ := H
    have pos := pow_pos hη m
    have ne : minor k x ≠ 0 := norm_pos_iff.1 (pos.trans_le big)
    refine ⟨.span ℂ (.range x), ((finrank_range_le_card x).trans_lt (by simp)), fun v hv => ?_⟩
    let y : Fin (m + 1) → ι → ℂ := Fin.cons v x
    let z := (minor k x)⁻¹ • ∑ i : Fin m, ((-1) ^ (i : ℕ) * minor k (y ∘ i.succ.succAbove)) • x i
    refine ⟨z, Submodule.smul_mem _ _ ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨_, rfl⟩), fun j => ?_⟩
    have eq : minor (Fin.cons j k) y = minor k x * (v j - z j) := by
      simp only [z, Pi.smul_apply, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ ne, Finset.sum_apply]
      rw [minor_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · simp [minor_apply, y, Matrix.submatrix, mul_comm]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [minor_apply, y, Matrix.submatrix]; ring
    have := h (Fin.cons j k) y (Fin.cases hv hx)
    rw [eq, norm_mul, pow_succ] at this
    nlinarith [norm_nonneg (v j - z j)]

end PCurvatureTheory.Gain.Rungs
