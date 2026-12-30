module

public import AbcConjecture.Foundations.Places.Degree

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
namespace SubobjectElements
variable {A : Arith} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem sub_ext {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem act_bijectionMatrix_eq_comp (e : ι ≃ κ) (x : ι → A.M.W) : AbcFoundations.act A.M.W (bijectionMatrix ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [AbcFoundations.act, bijectionMatrix, ← Equiv.eq_symm_apply]

theorem act_fstProjMatrix_eq_comp (x : ι ⊕ κ → A.M.W) : AbcFoundations.act A.M.W (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [AbcFoundations.act, fstProjMatrix]

omit [Fintype ι] in
theorem act_inrMatrix_eq_elim_zero (x : κ → A.M.W) : AbcFoundations.act A.M.W (intCastMatrix₂ ℚ (inrMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [AbcFoundations.act, inrMatrix, Sum.inr.injEq]

theorem mem_bot {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_subDirectSum_iff {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (subDirectSum S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_perm {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [act_bijectionMatrix_eq_comp]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [act_bijectionMatrix_eq_comp]; funext k; simp⟩

theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← act_inrMatrix_eq_elim_zero]
  rfl

theorem mem_sharp {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (sharp S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [act_fstProjMatrix_eq_comp, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [act_fstProjMatrix_eq_comp]; rfl⟩

theorem mem_iInf {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key : ∀ s : Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

theorem mem_tensorDirectSum_iff_forall {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (HarderNarasimhan.directSumSub U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [HarderNarasimhan.directSumSub, mem_iInf]
  refine forall_congr' fun j => ?_
  change AbcFoundations.act A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [AbcFoundations.act]

theorem mem_copies {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (copies n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [copies, PP.Sub.pi, Submodule.mem_iInf]
  rfl

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem perm_refl : perm (Equiv.refl ι) S = S := sub_ext fun _ => mem_perm

theorem perm_trans (e : ι ≃ κ) (f : κ ≃ μ) : perm (e.trans f) S = perm f (perm e S) :=
  sub_ext fun _ => by simp only [mem_perm]; rfl

theorem perm_symm {e : ι ≃ κ} (h : perm e S = T) : perm e.symm T = S := by
  rw [← h, ← perm_trans, Equiv.self_trans_symm, perm_refl]

theorem perm_sumCongr {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    perm (e.sumCongr f) (subDirectSum S T) = subDirectSum (perm e S) (perm f T) :=
  sub_ext fun _ => by simp only [mem_perm, mem_subDirectSum_iff]; rfl

theorem perm_comm : perm (Equiv.sumComm ι κ) (subDirectSum S T) = subDirectSum T S :=
  sub_ext fun _ => by simp only [mem_perm, mem_subDirectSum_iff]; exact and_comm

theorem perm_assoc : perm (Equiv.sumAssoc ι κ μ) (subDirectSum (subDirectSum S T) V) = subDirectSum S (subDirectSum T V) :=
  sub_ext fun _ => by simp only [mem_perm, mem_subDirectSum_iff]; exact and_assoc

def swapLeft (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem perm_swapLeft : perm (swapLeft ι κ μ) (subDirectSum S (subDirectSum T V)) = subDirectSum T (subDirectSum S V) :=
  sub_ext fun _ => by simp only [mem_perm, mem_subDirectSum_iff]; exact and_left_comm

theorem perm_sumEmpty [IsEmpty κ] : perm (Equiv.sumEmpty ι κ) (subDirectSum S T) = S := by
  refine sub_ext fun x => ?_
  rw [mem_perm, mem_subDirectSum_iff, Subsingleton.elim (_ ∘ Sum.inr) (0 : κ → A.M.W)]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := by
  refine sub_ext fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem tensorDirectSum_elim_eq_subDirectSum (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    HarderNarasimhan.directSumSub (Sum.elim U U') = subDirectSum (HarderNarasimhan.directSumSub U) (HarderNarasimhan.directSumSub U') :=
  sub_ext fun _ => by simp only [mem_subDirectSum_iff, mem_tensorDirectSum_iff_forall, Sum.forall]; rfl

theorem perm_familyDirectSum (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : perm e (HarderNarasimhan.directSumSub U) = HarderNarasimhan.directSumSub (U ∘ e.symm) := by
  refine sub_ext fun x => ?_
  simp only [mem_perm, mem_tensorDirectSum_iff_forall]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem tensorDirectSum_unit_eq (U : A.M.Sub Unit) : HarderNarasimhan.directSumSub (fun _ : Unit => U) = U := by
  refine sub_ext fun x => ?_
  rw [mem_tensorDirectSum_iff_forall, Unique.forall_iff]

theorem tensorDirectSum_bot : HarderNarasimhan.directSumSub (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine sub_ext fun x => ?_
  simp only [mem_tensorDirectSum_iff_forall, mem_bot, funext_iff, Pi.zero_apply, forall_const]

def succRows (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem copies_succ (n : ℕ) : perm (succRows ι n) (subDirectSum S (copies n S)) = copies (n + 1) S :=
  sub_ext fun _ => by simp only [mem_perm, mem_subDirectSum_iff, mem_copies, Fin.forall_fin_succ]; rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem flat_frame : flat (perm (Equiv.sumSumSumComm ι κ μ ν) (subDirectSum Q (subDirectSum V T'))) = subDirectSum (flat Q) T' := by
  refine sub_ext fun x => ?_
  simp only [mem_flat, mem_perm, mem_subDirectSum_iff]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl

theorem sharp_frame : sharp (perm (Equiv.sumSumSumComm ι κ μ ν) (subDirectSum Q (subDirectSum V T'))) = subDirectSum (sharp Q) V := by
  refine sub_ext fun x => ?_
  simp only [mem_sharp, mem_perm, mem_subDirectSum_iff]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem fstProjMatrix_sum_sum : fstProjMatrix (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (fstProjMatrix ι κ) 0 0 (fstProjMatrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [fstProjMatrix, Sum.inl.injEq, Sum.inr.injEq]

theorem fstProjMatrix_mul_graph [DecidableEq ι] (t : Matrix κ ι ℤ) :
    fstProjMatrix κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [fstProjMatrix, Matrix.mul_apply]

end SubobjectElements
end Arith
end AbcFoundations
