module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.LocalLattices
public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleRank
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
open HarderNarasimhan
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def emb (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (pol (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem emb_apply (e : ℕ) (x : Fin e → W) : emb K e x = ∑ i : Fin e, pol (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [emb, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem emb_cols {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    emb K e (act W t x) = ∑ j, pol (f j) ⊗ₜ x j := by
  simp only [emb_apply, act_apply, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem emb_mulBy {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    emb K e' (act W (mulBy q e e') x) = pol q • emb K e x := by
  rw [emb_cols (fun i : Fin e => q * X ^ (i : ℕ)) (mulBy q e e') (fun _ _ => rfl) x
    fun j => .inl (FrobeniusContact.low_mul le_rfl (FrobeniusContact.low_X_pow j.2) h), emb_apply, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem emb_formMat (c : K) (e : ℕ) (u : Fin e → W) :
    emb K e (act W (formMat (nodeMat (c : OnePoint K)) e) u) = ∑ j : Fin e, pol ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine emb_cols _ _ (fun r j => ?_) u fun j => .inl (FrobeniusContact.low_of_lt (by simp [natDegree_pow]))
  simp [formMat, rowLinearForm, nodeMat, sub_eq_add_neg]

theorem hasVal_emb (c : K) (e : ℕ) (x : Fin e → W) : HasVal c (emb K e x) (act W (evRow (c, 1) e) x ()) := by
  rw [emb_apply, act_apply]
  exact hasVal_sum _ fun i _ => by simpa [evRow] using hasVal_pol_tmul c (X ^ (i : ℕ)) (x i)

theorem exists_emb_of_infty {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (pol q)⁻¹) • emb K e' y ∈ locAt OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, emb K e x = emb K e' y := by
  refine ⟨act W (mulBy (1 : K[X]) e' e) y, ?_⟩
  rw [emb_cols (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (mulBy 1 e' e) (fun _ _ => by simp [mulBy]) y, emb_apply]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp FrobeniusContact.low_X_pow fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := co_mem φ h
  rw [map_smul, emb_apply, co_sum, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (mem_infty_iff c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : FiniteLengthSystem.{0} K} {a : Fam M}

def InFam (a : Fam M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = emb K e y

theorem InFam.add_smul (h : a.Mul) {w w'} (hw : InFam a w) (hw' : InFam a w') (q q' : K[X]) :
    InFam a (pol q • w + pol q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have he' : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (FrobeniusContact.map_mulBy h he ⟨y, hy, rfl⟩) (FrobeniusContact.map_mulBy h he' ⟨y', hy', rfl⟩),
    by rw [map_add, emb_mulBy he, emb_mulBy he']⟩

theorem InFam.of_uni_smul (h : a.Sat) {c : K} {w} (hw : w ∈ locAt (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : InFam a (uni c • w)) : InFam a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, uni c • u = uni c • u' → u = u' := fun h =>
    smul_right_injective _ (uni_ne_zero c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, emb_apply])⟩
  | succ e =>
    have h₀ : act M.W (evRow (c, 1) (e + 1)) y () = 0 := (he ▸ hasVal_emb c _ y).unique (hasVal_uni_smul hw)
    have hk : y ∈ (PP.Sub.comap (M := M.toPP) (evRow (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [comap_evRow_bot (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, mulLin_eq, emb_mulBy (Nat.add_le_add_left natDegree_linear_le e), ← pol_uni]
    simp [sub_eq_add_neg]

theorem InFam.of_smul [IsAlgClosed K] (h : a.Sat) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ locAt (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : InFam a (pol q • w)) :
    InFam a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.add_smul h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, pol_uni, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.of_uni_smul h (smul_mem_locAt (pol_mem c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.Mul) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ InFam a (pol q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.add_smul h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.add_smul h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denom_mul_self r]
    congr 1; ring

theorem exists_emb [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ locAt (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = emb K e y := by
  have hs : Fam.Sat (M := M) fun _ => ⊤ := fun _ _ _ _ => PP.Sub.comap_top _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [emb_apply]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.of_smul hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def el (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_elements_iff₂ {A : M.Sub Unit} {x : M.W} : x ∈ el A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem elements_mono {A B : M.Sub Unit} (h : A ≤ B) : el A ≤ el B := Submodule.comap_mono h
theorem le_of_elements_subset {A B : M.Sub Unit} (h : ∀ x ∈ el A, x ∈ el B) : A ≤ B := fun x hx => h (x ()) hx

theorem mem_fib [IsAlgClosed K] (𝔟 : Subbundle₂ M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : HasVal s w x) :
    x ∈ el (𝔟.fib (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have hv := hasVal_pol_smul q' hx
  obtain ⟨e, y, hy, he⟩ := h.of_smul 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact mem_locAt_of_hasVal hv
  have hy' : act M.W (evRow (s, 1) e) y () ∈ el (𝔟.fib (s, 1)) :=
    elements_mono (le_iSup (fun e => (𝔟.b e).map (evRow (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at hv
  rw [← hv.unique (hasVal_emb s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end AbcFoundations.JetTheory.SectionTransport
