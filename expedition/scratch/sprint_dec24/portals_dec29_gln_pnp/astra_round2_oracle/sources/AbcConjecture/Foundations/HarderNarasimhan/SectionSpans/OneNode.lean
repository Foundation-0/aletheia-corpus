module

public import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.LagrangeBound
public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.SeveralPoints
import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.TriangularDirectSum

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace SectionSpans
open PP.Sub FiniteLengthSystem BundleJets
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

variable {U : ℕ → M.Sub Unit}

def flag (U : ℕ → M.Sub Unit) : Fam M := fun e => directSumSub fun j : Fin e => U j

theorem map_flag_le (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (flag U e).map T ≤ flag U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_directSumSub _ _).2 fun i => ?_
  have sum : (fun _ : Unit => act M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [act_apply]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_directSumSub _ x).1 hx j))

theorem map_trunc_flag_le (hU : Monotone U) (q e : ℕ) : (flag U e).map (trunc K q e) ≤ flag U q :=
  map_flag_le hU fun _ _ h => ite_eq_right h.ne

theorem flag_mul (hU : Monotone U) : (flag U).Mul := fun α β e =>
  map_flag_le hU fun i j h => by simp [mulLin, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem flag_comap (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (flag U (e + 1)).comap (mulLin α β e) = flag U e := by
  refine le_antisymm ?_ (map_le_iff.1 (flag_mul hU α β e))
  refine (comap_mono _ (map_le_iff.1 (map_trunc_flag_le hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * mulLin α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [mul_mulLin_apply, trunc]
  rw [comap_comap]
  refine comap_directSum_of_triangular (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem flag_eq_comap_trunc (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    flag U e = (flag U q).comap (trunc K q e) := by
  refine le_antisymm (map_le_iff.1 (map_trunc_flag_le hU q e)) fun x hx => (mem_directSumSub _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : act M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [act_apply, trunc, Fin.val_inj]
    simpa only [coeff] using (mem_directSumSub _ _).1 (mem_comap.1 hx) ⟨j, h⟩
  · exact hU h (hq.ge (mem_top _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def node (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : Fam M := fun e => (flag U e).map (formMat g e)

theorem node_eq_jets (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    node g U e = (flag U q).comap (jetMat g q e) := by
  have unit := (formMat_det hg e).isUnit
  rw [node, map_eq_comap (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    flag_eq_comap_trunc hU hq e, comap_comap, jetMat]

theorem mulLin_mul_formMat (hg : g.det ≠ 0) (α β : K) (e : ℕ) : mulLin α β e * formMat g e = formMat g (e + 1) *
    mulLin ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [SaturatedFamilies.formMat_mul_mulLin]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem node_mul (hg : g.det ≠ 0) (hU : Monotone U) : (node g U).Mul := fun α β e => by
  rw [node, node, map_map, mulLin_mul_formMat hg, ← map_map]
  exact map_mono _ (flag_mul hU _ _ e)

theorem node_comap (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (node g U (e + 1)).comap (mulLin α β e) = node g U e := by
  rw [← map_comap_of_det (formMat_det hg e) (comap _ _), comap_comap, mulLin_mul_formMat hg, ← comap_comap, node,
    comap_map_of_det (formMat_det hg _), flag_comap hU _ (div_ne_zero h hg), node]

end SectionSpans
end HarderNarasimhan
end AbcFoundations
