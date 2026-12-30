module

public import AbcConjecture.Foundations.Places.Degree

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
namespace DegreeCycle
variable {A : Arith} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem act_apply (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : act A.M.W t x k = ∑ i, t k i • x i := rfl

theorem mem_map (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (PP.Sub.map t S).1 ↔ ∃ y ∈ S.1, act A.M.W t y = x := Submodule.mem_map

theorem mem_comap (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (PP.Sub.comap t S).1 ↔ act A.M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_subDirectSum (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (subDirectSum S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_pi {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (PP.Sub.pi S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _

theorem mem_bot (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_inf (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem act_bijectionMatrix_rat (e : ι ≃ κ) (x : ι → A.M.W) : act A.M.W (bijectionMatrix ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [act_apply, Finset.sum_eq_single (e.symm k)]
  · simp [bijectionMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by simp [← h])
    simp [bijectionMatrix, this]
  · simp

theorem act_fstProjMatrix_rat (x : ι ⊕ κ → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [act_apply, fstProjMatrix, apply_ite (Int.cast (R := ℚ))]

omit [Fintype ι] in
theorem act_inrMatrix_rat (x : κ → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (inrMatrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [act_apply, inrMatrix, apply_ite (Int.cast (R := ℚ))]

theorem mem_perm (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (perm e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [act_bijectionMatrix_rat] using hy
  · intro h
    exact ⟨_, h, by simp [act_bijectionMatrix_rat]⟩

theorem mem_sharp (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (sharp S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [act_fstProjMatrix_rat]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [act_fstProjMatrix_rat]⟩

theorem mem_flat (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [mem_comap, act_inrMatrix_rat]

open Classical in
theorem act_row (j : ι) (x : ι → A.M.W) :
    act A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1 : ℚ) else 0) • x i = x j
  simp

theorem tensorDirectSum_eq_perm_pi (U : ι → A.M.Sub Unit) : HarderNarasimhan.directSumSub U = perm (Equiv.uniqueProd ι Unit) (PP.Sub.pi U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [mem_perm, mem_pi]
    intro j
    have := (mem_comap _ _ _).1 ((iInf_le _ j : HarderNarasimhan.directSumSub U ≤ _) hx)
    rwa [act_row] at this
  · rw [mem_perm, mem_pi] at hx
    refine (mem_comap _ _ _).2 ?_
    rw [act_row]
    exact hx j

theorem mem_tensorDirectSum (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (HarderNarasimhan.directSumSub U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [tensorDirectSum_eq_perm_pi, mem_perm, mem_pi]
  rfl

end DegreeCycle
end Arith
end AbcFoundations
