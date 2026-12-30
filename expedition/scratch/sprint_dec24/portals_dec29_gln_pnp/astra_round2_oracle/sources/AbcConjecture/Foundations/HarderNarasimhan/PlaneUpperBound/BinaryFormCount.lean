module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs
public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.Lengths
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.HarderNarasimhan
namespace PlaneUpperBound
open PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem act_mem_directSum (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (directSumSub fun _ : ι => S).1) :
    act M.W t x ∈ (directSumSub fun _ : κ => S).1 := by
  refine (mem_directSumSub _ _).2 fun k => ?_
  have e : (fun _ : Unit => act M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [act_apply]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((mem_directSumSub _ _).1 hx i)

theorem mem_directSum_of_act [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : act M.W t x ∈ (directSumSub fun _ : ι => S).1) : x ∈ (directSumSub fun _ : ι => S).1 := by
  have := act_mem_directSum t⁻¹ hx
  rwa [act_act, Matrix.nonsing_inv_mul t ht.isUnit, act_one] at this

theorem length_map_le₃ (t : Matrix κ ι K) (A : M.Sub ι) : lg (M := M) (A.map t) ≤ lg A := by
  rw [length_eq_map_add_ker t A]
  exact le_add_of_nonneg_right (length_nonneg₃ _)

theorem length_le_of_map_le (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    lg A ≤ lg (M := M) (A ⊓ Z.comap t) + lg B := by
  have h₁ := length_eq_map_add_ker t A
  have h₂ := length_eq_map_add_ker t (A ⊓ Z.comap t)
  have h₃ := length_modular₂ (M := M) (A.map t) Z
  have h₄ := length_modular₂ B Z
  have h₅ := length_mono₂ (M := M) (sup_le h le_sup_right)
  have h₆ := length_nonneg₃ (B ⊓ Z)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem flag_le_flag {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : FrobeniusContact.flag g A e ≤ FrobeniusContact.flag g' A e := by
  have hl : rowLinearForm g 0 = C c * rowLinearForm g' 0 := by simp [rowLinearForm, h, mul_add, mul_assoc]
  have := FrobeniusContact.flag_map_le_flag g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * rowLinearForm g 1 ^ (e - 1 - i), FrobeniusContact.low_mul (m := 0) (by rw [← C_pow, natDegree_C]) (FrobeniusContact.low_snd g hi) le_rfl, by
      simp only [FrobeniusContact.bas, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [FrobeniusContact.opMat_id, PP.Sub.map_one] at this

theorem length_le_sum_eval {a : Fam M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).comap (mulLin p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    lg (a e) ≤ ∑ r ∈ Finset.range e, lg (M := M) ((a (r + 1)).map (evRow p (r + 1))) := by
  induction e with
  | zero => rw [eq_of_isEmpty (a 0) ⊥, length_bot₂, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, length_eq_map_add_ker (evRow p (e + 1)), comap_evRow_bot hp, inf_comm, ← map_comap]
    linarith [length_map_le₃ (mulLin p.2 (-p.1) e) ((a (e + 1)).comap (mulLin p.2 (-p.1) e)), length_mono₂ (h e)]

theorem evRow_mul_mulBy (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    evRow (s, 1) e' * mulBy q e e' = q.eval s • evRow (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, evRow, mulBy, this, mul_comm]

variable {k : ℕ} (D : Data M k)

def nodePow (i : ℕ) : K[X] := ∏ v, rowLinearForm (D.g v) 0 ^ i

theorem natDegree_prod_le (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, rowLinearForm (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => FrobeniusContact.natDegree_linearPoly_pow_le _ 0 i).trans_eq (smul_eq_mul ..))

theorem natDegree_nodePow (i : ℕ) : (nodePow D i).natDegree ≤ k * i := by
  simpa [nodePow] using natDegree_prod_le D Finset.univ i

def tw (S : M.Sub Unit) (i : ℕ) : Fam M := fun e =>
  (D.Gam (k * i + e) ⊓ directSumSub fun _ => S).comap (mulBy (nodePow D i) e (k * i + e))

theorem mem_tw {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (directSumSub fun _ => S).1)
    (hx : ∀ v, x ∈ (FrobeniusContact.flag (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (tw D S i e).1 := by
  refine mem_comap.2 ⟨BundleJets.mem_iInf.2 fun v => ?_, act_mem_directSum _ hS⟩
  refine FrobeniusContact.flag_map_le_flag (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (nodePow D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := natDegree_prod_le D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, FrobeniusContact.low_mul hd (FrobeniusContact.low_snd (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, nodePow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), FrobeniusContact.bas]
    ring

variable [Infinite K]

theorem exists_off : ∃ s : K, ∀ v, (rowLinearForm (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, rowLinearForm (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [rowLinearForm, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem length_le_line_count (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    lg (tw D S i e) ≤ ∑ r ∈ Finset.range e, lg (M := M) (S ⊓ (D.hn.fib p).step (D.RR - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_off D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.Off (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [Data.lin] at h
    simp only [rowLinearForm, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := natDegree_nodePow D i
  refine (length_le_sum_eval hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : mulBy (nodePow D i) (e + 1) (k * i + e + 1) * mulLin 1 (-s) e =
        mulLin 1 (-s) (k * i + e) * mulBy (nodePow D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [mulLin_eq, FrobeniusContact.mulBy_eq]
      rw [FrobeniusContact.opMat_mul _ _ _ fun j hj => FrobeniusContact.low_mul h₁ (FrobeniusContact.low_X_pow hj) le_rfl,
        FrobeniusContact.opMat_mul _ _ _ fun j hj => FrobeniusContact.low_mul hd (FrobeniusContact.low_X_pow hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (nodePow D i)]
    intro x hx
    have hx' : act M.W (mulLin 1 (-s) (k * i + e)) (act M.W (mulBy (nodePow D i) e (k * i + e)) x) ∈
        (D.Gam (k * i + e + 1) ⊓ directSumSub fun _ => S).1 := by
      rw [act_act, ← comm, ← act_act]
      exact hx
    exact ⟨(D.Gam_comap (α := 1) (β := -s) hoff _).le hx'.1, (Fam.sat_const S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.labelWordSubbundle (k * i + r + 1)).inf (Subbundle₂.const S)
    have h₁ : (tw D S i (r + 1)).map (evRow (s, 1) (r + 1)) ≤ 𝔟.fib (s, 1) := by
      have hc : (nodePow D i).eval s ≠ 0 := by
        rw [nodePow, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← map_smul_of_isUnit hc.isUnit, ← evRow_mul_mulBy s (e' := k * i + (r + 1)) (by omega), ← PP.Sub.map_map]
      refine le_iSup_of_le (k * i + r + 1) (map_mono _ ((map_comap_le _ _).trans ?_))
      exact inf_le_inf_right _ (D.Gam_le_hFam le_rfl)
    have h₂ : 𝔟.fib p ≤ S ⊓ (D.hn.fib p).step (D.RR - (k * i + r : ℕ)) := by
      refine le_inf ((Subbundle₂.fib_mono (fun _ => inf_le_right) p).trans_eq (Subbundle₂.const_fib S p)) ?_
      have : D.idx (D.RR - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [Data.idx, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [Data.hnCurve_fiber_step, this]
      exact Subbundle₂.fib_mono (fun _ => inf_le_left) p
    exact (length_mono₂ h₁).trans (((𝔟.length_fiber_eq_rank hs₀).trans (𝔟.length_fiber_eq_rank hp).symm).trans_le (length_mono₂ h₂))

end PlaneUpperBound
end AbcFoundations.HarderNarasimhan
