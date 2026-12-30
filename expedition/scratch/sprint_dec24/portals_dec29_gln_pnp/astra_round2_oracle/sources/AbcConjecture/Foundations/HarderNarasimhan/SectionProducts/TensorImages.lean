module

public import AbcConjecture.Foundations.Models.FiltrationModel
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace SectionProducts
open PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem mem_tens {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.tens T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi (mem_comap.trans (mem_pi.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (act_pick Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem tens_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.tens T ≤ S'.tens T' :=
  fun _ hx => mem_tens.2 ⟨fun k => h ((mem_tens.1 hx).1 k), fun i => h' ((mem_tens.1 hx).2 i)⟩

theorem inf_tens (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').tens T = S.tens T ⊓ S'.tens T := ext_mem fun x => by
  simp only [mem_tens, mem_inf, forall_and]
  tauto

theorem bot_tens (T : M.Sub κ) : (⊥ : M.Sub ι).tens T = ⊥ := bot_unique fun _ hx =>
  mem_bot.2 (funext fun p => congrFun (mem_bot.1 ((mem_tens.1 hx).1 p.2)) p.1)

theorem tens_swap (S : M.Sub ι) (T : M.Sub κ) : T.tens S = (S.tens T).comap (sel K (Equiv.prodComm ι κ)) :=
  ext_mem fun x => by
    rw [mem_comap_selection_iff, mem_tens, mem_tens]
    exact and_comm

theorem tens_le_swap {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.tens S ≤ B.comap (sel K (Equiv.prodComm ι κ)) ↔ S.tens T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (tens_swap S T).trans_le (comap_mono _ h)⟩
  exact mem_comap_selection_iff (x := fun p => x p.swap).1 (h (mem_tens.2 (mem_tens.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem act_kron_col (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => act M.W (t ⊗ₖ t') x (i', k')) = act M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [act_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem act_kron_row (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => act M.W (t ⊗ₖ t') x (i', k')) = act M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [act_apply, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem map_tens_le (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.tens T).map (t ⊗ₖ t') ≤ (S.map t).tens (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_tens.1 hx
  refine mem_tens.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (act_kron_col t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (act_kron_row t t' x i').symm⟩

theorem comap_tens_le (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.comap t).tens (T.comap t') ≤ (S.tens T).comap (t ⊗ₖ t') :=
  map_le_iff.1 ((map_tens_le _ _ t t').trans (tens_mono (map_le_iff.2 le_rfl) (map_le_iff.2 le_rfl)))

theorem tens_inf_ker [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.tens T ⊓ comap (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ comap t ⊥).tens T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => act M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      act M.W t fun i => x (i, k) := fun x k => by
    simp [act_kron_col, Matrix.one_apply]
  refine ext_mem fun x => ?_
  simp only [mem_inf, mem_tens, mem_comap, mem_bot, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def HasProductLengths (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), PP.Word 𝒰 ι S → PP.Word 𝒰' κ T →
    lg (M := M) (S.tens T) = lg S * lg T

namespace HasProductLengths
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : HasProductLengths 𝒰 𝒰')
include h

theorem symm : HasProductLengths 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [tens_swap, length_comap_equiv, h S T hS hT, mul_comm]

theorem map_left [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : PP.Word 𝒰 ι S) (hT : PP.Word 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.tens T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).tens T := by
  refine eq_of_le_of_length_le₂ ((map_tens_le S T t 1).trans_eq (by rw [PP.Sub.map_one])) (le_of_eq ?_)
  have whole := length_eq_map_add_ker (t ⊗ₖ (1 : Matrix κ κ K)) (S.tens T)
  rw [tens_inf_ker, h _ _ hS hT, h _ _ (hS.inf ((PP.Word.bot _).comap t)) hT, length_eq_map_add_ker t S] at whole
  rw [h _ _ (hS.map t) hT]
  linarith

theorem map_right [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : PP.Word 𝒰 ι S) (hT : PP.Word 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.tens T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.tens (T.map t) := by
  refine le_antisymm ((map_tens_le S T 1 t).trans_eq (by rw [PP.Sub.map_one])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.map_left hT hS t).ge
    (mem_tens (x := fun p => y p.swap).2 (mem_tens.1 hy).symm)
  refine ⟨fun p => x p.swap, mem_tens.2 (mem_tens.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem tens_map {S : M.Sub ι} {T : M.Sub κ} (hS : PP.Word 𝒰 ι S) (hT : PP.Word 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.tens T).map (t ⊗ₖ t') = (S.map t).tens (T.map t') := by
  classical
  rw [← h.map_right (hS.map t) hT, ← h.map_left hS hT, map_map, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem sup_tens {S S' : M.Sub ι} {T : M.Sub κ} (hS : PP.Word 𝒰 ι S) (hS' : PP.Word 𝒰 ι S')
    (hT : PP.Word 𝒰' κ T) : (S ⊔ S').tens T = S.tens T ⊔ S'.tens T := by
  refine (eq_of_le_of_length_le₂ (sup_le (tens_mono le_sup_left le_rfl) (tens_mono le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have products := length_modular₂ (M := M) (S.tens T) (S'.tens T)
  rw [← inf_tens, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at products
  rw [h _ _ (hS.sup hS') hT]
  linear_combination lg T * length_modular₂ S S' - products

theorem iSup_tens_le {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, PP.Word 𝒰 ι (S j))
    (hT : PP.Word 𝒰' κ T) : PP.Sub.tens (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).tens T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (bot_tens T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.sup_tens (hS j) (PP.Word.finsetSup s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem iSup_tens_iSup_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, PP.Word 𝒰 ι (S j)) (hT : ∀ j, PP.Word 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).tens (T j') ≤ B) : PP.Sub.tens (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : PP.Word 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ PP.Word.finsetSup _ fun j _ => hT j
  refine (h.iSup_tens_le hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact tens_le_swap.1 ((h.symm.iSup_tens_le hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => tens_le_swap.2 (hB j j')))
end HasProductLengths

end SectionProducts
end HarderNarasimhan
end AbcFoundations
