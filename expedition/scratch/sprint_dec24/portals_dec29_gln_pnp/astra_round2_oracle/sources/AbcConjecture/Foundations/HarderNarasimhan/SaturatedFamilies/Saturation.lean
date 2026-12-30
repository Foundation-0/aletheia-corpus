module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.PolynomialColumns
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.LinearFormLeftInverse

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace SaturatedFamilies
open PP.Sub FiniteLengthSystem BundleJets
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem comap_iSup_of_directed (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    comap t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).comap t : M.Sub ι) := by
  refine RkLat.map_iSup_of_directed (L := M.Sub κ) (L' := M.Sub ι) (f := comap t) (fun _ _ => comap_mono t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, val_eq_length, val_eq_length, val_eq_length, val_eq_length, ← toReal_rel_of_le hxy,
    ← toReal_rel_of_le (comap_mono t hxy)]
  exact ENNReal.toReal_mono (rel_ne_top _ _) (M.rel_comap_le t x y)

theorem length_iSup_le {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, lg (A j) ≤ c) :
    lg (⨆ j, A j : M.Sub ι) ≤ c :=
  (RkLat.isLUB_val_iSup (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive LinProd : K[X] → ℕ → Prop
  | one : LinProd 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : LinProd q m → LinProd ((C α * X + C β) * q) (m + 1)

theorem LinProd.natDegree_le {q : K[X]} {m : ℕ} (h : LinProd q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (natDegree_lin_le _ _) ih).trans_eq (add_comm _ _))

theorem LinProd.mul {q q' : K[X]} {m m' : ℕ} (h : LinProd q m) (h' : LinProd q' m') : LinProd (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem linProd_prod {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    LinProd (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using LinProd.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem LinProd.exists_prod {q : K[X]} {m : ℕ} (h : LinProd q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section Satur
variable {a : Fam M}

abbrev Prods (K : Type) [Field K] := {x : K[X] × ℕ // LinProd x.1 x.2}

instance : Nonempty (Prods K) := ⟨⟨(1, 0), .one⟩⟩

def member (a : Fam M) (e : ℕ) (x : Prods K) : M.Sub (Fin e) := (a (e + x.1.2)).comap (mulBy x.1.1 e (e + x.1.2))

theorem satur_eq (a : Fam M) (e : ℕ) : a.satur e = ⨆ x, member a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (member a e) ⟨(_, m), linProd_prod l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.exists_prod
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [member, hx]))

theorem comap_le_satur {q : K[X]} {m e e' : ℕ} (h : LinProd q m) (he : e' = e + m) :
    (a e').comap (mulBy q e e') ≤ a.satur e := by
  subst he
  exact satur_eq a e ▸ le_iSup (member a e) ⟨(q, m), h⟩

theorem le_satur (a : Fam M) (e : ℕ) : a e ≤ a.satur e := by
  simpa [mulBy_one] using comap_le_satur (a := a) (e := e) (e' := e) LinProd.one rfl

theorem comap_le_comap_mul (h : a.Mul) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').comap (mulBy q e e') ≤ (a e'').comap (mulBy (q' * q) e e'') := by
  rw [← mulBy_mul_mulBy q' hq, ← comap_comap]
  exact comap_mono _ (map_le_iff.1 (map_mulBy_le h fun j hj => by omega))

theorem directed_member (h : a.Mul) (e : ℕ) : Directed (· ≤ ·) (member a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.natDegree_le
  have d' := hq'.natDegree_le
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, comap_le_comap_mul h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [member, mul_comm q' q] at *
    exact comap_le_comap_mul h (by omega) (by omega)

theorem sat_satur (h : a.Mul) : a.satur.Sat := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := natDegree_lin_le α β
    omega
  have lin : LinProd (C α * X + C β) 1 := by simpa using LinProd.one.cons h₀
  rw [satur_eq a (e + 1), comap_iSup_of_directed _ (directed_member h _)]
  simp only [member, comap_comap, mulLin_eq, mulBy_mul_mulBy _ hl]
  refine le_antisymm (iSup_le fun x => comap_le_satur (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [satur_eq]
  refine iSup_mono fun x => ?_
  have d := x.2.natDegree_le
  have := natDegree_lin_le α β
  rw [mul_comm x.1.1]
  exact comap_le_comap_mul h (by omega) (by omega)

end Satur

theorem directSumSub_const {J : Type} [Fintype J] (S : M.Sub Unit) : (directSumSub fun _ : J => S) = S.pow J :=
  ext_mem fun x => (mem_directSumSub _ x).trans mem_pow.symm

theorem sat_const (S : M.Sub Unit) : Fam.Sat fun e => directSumSub fun _ : Fin e => S := fun α β e h₀ => by
  simp only [directSumSub_const]
  refine le_antisymm ?_ (map_le_iff.1 (map_pow_le _ S))
  obtain ⟨s, hs⟩ := exists_mul_mulLin_eq_one
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc comap (mulLin α β e) (S.pow _) ≤ comap (mulLin α β e) (comap s (S.pow _)) :=
        comap_mono _ (map_le_iff.1 (map_pow_le s S))
    _ = S.pow _ := by rw [comap_comap, hs, PP.Sub.comap_one]

theorem formMat_mul_mulLin (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    formMat g (e + 1) * mulLin α β e =
      mulLin (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * formMat g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * rowLinearForm g 0 + C β * rowLinearForm g 1 := by
    simp only [rowLinearForm, map_add, map_mul]
    ring
  rw [mulLin_eq (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (mulBy_mul_cols _ (natDegree_formCol_lt g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [mul_mulLin_apply, formMat, cols, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem map_formMat (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (formMat (γ : Matrix (Fin 2) (Fin 2) K) e) = A.comap (formMat (γ⁻¹ : GL (Fin 2) K) e) :=
  map_eq_comap (by rw [← formMat_mul, Units.inv_mul, formMat_one])
    (by rw [← formMat_mul, Units.mul_inv, formMat_one]) A

theorem sat_comap_formMat (γ : GL (Fin 2) K) {a : Fam M} (h : a.Sat) :
    Fam.Sat fun e => (a e).comap (formMat (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [comap_comap, formMat_mul_mulLin, ← comap_comap, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem sat_map_formMat (γ : GL (Fin 2) K) {a : Fam M} (h : a.Sat) :
    Fam.Sat fun e => (a e).map (formMat (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [map_formMat] using sat_comap_formMat γ⁻¹ h

end SaturatedFamilies
end HarderNarasimhan
end AbcFoundations
