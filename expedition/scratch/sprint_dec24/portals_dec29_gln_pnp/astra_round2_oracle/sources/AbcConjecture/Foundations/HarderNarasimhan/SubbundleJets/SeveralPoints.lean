module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.JetAtZero
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace BundleJets
open PP.Sub FiniteLengthSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (𝔟 : Subbundle₂ M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def jetsMat (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => jetMat (g i.1) (q i.1) e i.2 j

abbrev jetsSum (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := blockSum (fun v => Sigma.mk v) Λ

theorem length_jetsSum (Λ : ∀ v, M.Sub (Fin (q v))) : lg (jetsSum q Λ) = ∑ v, lg (Λ v) :=
  length_blockSum Function.bijective_id Λ

theorem comap_jetsSum (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (jetsSum q Λ).comap (jetsMat g q e) = ⨅ v, (Λ v).comap (jetMat (g v) (q v) e) :=
  ext_mem fun _ => (mem_comap.trans (mem_blockSum _)).trans (Iff.symm mem_iInf)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem map_jetsMat_le (e : ℕ) : (𝔟.b e).map (jetsMat g q e) ≤ jetsSum q fun v => 𝔟.jet (g v) (q v) :=
  map_le_blockSum _ fun v => (map_jetMat (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).comap (formMat (g v) e)).map (trunc K (q v) e)) e)

theorem satBy_prod : SatBy 𝔟.b (∏ v, rowLinearForm (g v) 0 ^ q v) (∑ v, q v) :=
  SatBy.prod _ fun v => (SatBy.lin 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem prod_ne_zero : ∏ v, rowLinearForm (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [rowLinearForm, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (apart : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include apart

theorem length_inf_comap_jetsMat (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    lg (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.comap (jetsMat g q _)) - lg (𝔟.b e) =
      lg (M := M) ((𝔟.b (e + ∑ v, q v)).map (jetsMat g q _) ⊓ T) := by
  have hsat := satBy_prod 𝔟 q hg
  have hker : comap (jetsMat g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (hermite g hg apart q e).2
  have htop : (T.comap (jetsMat g q (e + ∑ v, q v))).comap (mulBy (∏ v, rowLinearForm (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (map_le_iff.1 (hker.ge.trans (comap_mono _ bot_le)))
  rw [length_eq_length_map_add_length_comap (comap_mulBy_bot (prod_ne_zero q hg) e _ hsat.deg) hker, map_inf_comap, comap_inf, htop,
    inf_top_eq, hsat.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendsto_jets (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => lg (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (jetMat (g v) (q v) _)) -
      lg (𝔟.b e)) atTop (𝓝 (∑ v, lg (M := M) (𝔟.jet (g v) (q v) ⊓ Λ v))) := by
  set T := jetsSum q fun v => 𝔟.jet (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (jetsMat g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => map_jetsMat_le 𝔟 q hg _
  have hlim : Tendsto (fun e => lg (I e)) atTop (𝓝 (lg T)) := by
    have h := tendsto_length_add_sub 𝔟 (∑ v, q v)
    simp only [hT, length_jetsSum, length_jet_eq_mul_rank _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using length_inf_comap_jetsMat 𝔟 q hg apart e ⊤
  simp only [← comap_jetsSum, length_inf_comap_jetsMat 𝔟 q hg apart]
  rw [← length_jetsSum, show (jetsSum q fun v => 𝔟.jet (g v) (q v) ⊓ Λ v) = T ⊓ jetsSum q Λ from
    (blockSum_inf _ _ _).symm]
  have hlow : Tendsto (fun e => lg (M := M) (T ⊓ jetsSum q Λ) - (lg T - lg (I e))) atTop
      (𝓝 (lg (M := M) (T ⊓ jetsSum q Λ))) := by
    simpa using (hlim.const_sub (lg T)).const_sub (lg (M := M) (T ⊓ jetsSum q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun e => ?_) fun e =>
    length_mono₂ (inf_le_inf_right _ (hle e))
  have h := ValLat.val_inf_sub_le (L := M.Sub _) (jetsSum q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end BundleJets
end HarderNarasimhan
end AbcFoundations
