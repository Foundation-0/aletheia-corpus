module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.Lengths

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneLowerBound
open HCone Hadamard HarderNarasimhan PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def colength₂ (A : M.Sub ι) : ℝ := lg (⊤ : M.Sub ι) - lg A

theorem colength_anti₂ {A B : M.Sub ι} (h : A ≤ B) : colength₂ B ≤ colength₂ A := sub_le_sub_left (length_strictMono.monotone h) _

theorem colength_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    colength₂ (M := M) (B.comap t) = colength₂ B - colength₂ (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := length_eq_map_add_ker t (⊤ : M.Sub ι)
  have h₂ := length_eq_map_add_ker (M := M) t (B.comap t)
  have h₃ := length_modular₂ (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [map_comap, inf_eq_right.2 (comap_mono t bot_le)] at h₂
  simp only [colength₂]
  linarith

theorem colength_cokernel_le₂ {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (onto : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    colength₂ B' - colength₂ (M := M) (B'.comap t') ≤ colength₂ B - colength₂ (M := M) (B.comap t) := by
  have h₁ := colength_comap (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : colength₂ (M := M) (comap J (map t' ⊤ ⊔ B')) ≤ colength₂ (M := M) (map t ⊤ ⊔ B) :=
    colength_anti₂ (map_le_iff.1 (by rw [PP.Sub.map_sup]; exact sup_le_sup ht hB))
  rw [onto, top_sup_eq, colength₂.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [colength_comap, colength_comap t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem colength_blockSum (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    colength₂ (BundleJets.blockSum f A) = ∑ j, colength₂ (A j) := by
  have top : BundleJets.blockSum f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (BundleJets.mem_blockSum f).2 fun _ => mem_top _
  simp only [colength₂, Finset.sum_sub_distrib]
  rw [← top, BundleJets.length_blockSum hf, BundleJets.length_blockSum hf]

theorem colength_pi (A : J → M.Sub ι) : colength₂ (M := M) (PP.Sub.pi A) = ∑ j, colength₂ (A j) := by
  have e : PP.Sub.pi A = BundleJets.blockSum (fun j i => (i, j)) A :=
    ext_mem fun _ => mem_pi.trans (BundleJets.mem_blockSum _).symm
  rw [e]
  exact colength_blockSum ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem sum_cokernel_colength_le {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, colength₂ (B x v) - colength₂ (⨅ v, B x v)) ≤ ∑ l, colength₂ (E l) - colength₂ (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have act𝒥 (F : ι × L → M.W) (φ : X × V) :
      (fun j => act M.W 𝒥 F (j, φ)) = act M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, act_apply, Fintype.sum_prod_type]
  have key := colength_cokernel_le₂ (M := M) (t := sel K (Prod.fst : ι × L → ι))
    (t' := sel K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := PP.Sub.pi E)
    (B' := PP.Sub.pi fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : comap (sel K (Prod.fst : ι × L → ι)) (PP.Sub.pi E) = (⨅ l, E l : M.Sub ι) :=
      ext_mem fun F => mem_comap_selection_iff.trans (mem_pi.trans (BundleJets.mem_iInf (x := F)).symm)
    have e' : comap (sel K fun k : τ × X × V => (k.1, k.2.1)) (PP.Sub.pi fun φ : X × V => B φ.1 φ.2) =
        PP.Sub.pi fun x => (⨅ v, B x v : M.Sub τ) := ext_mem fun _ => by
      simp only [mem_comap_selection_iff, mem_pi, BundleJets.mem_iInf, Prod.forall]
      rfl
    rwa [e, e', colength_pi, colength_pi, colength_pi, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine map_top (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine mem_map_selection_iff.2 ⟨fun k => act M.W (J k.2) F k.1, mem_top _, funext fun k => ?_⟩
    rw [act_sel_apply_eq_comp]
    exact (congrFun (act𝒥 (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact mem_pi.2 fun φ => act𝒥 F φ ▸ hB φ.1 φ.2 ⟨_, mem_pi.1 hF _, rfl⟩

end PlaneLowerBound
end AbcFoundations.JetTheory
