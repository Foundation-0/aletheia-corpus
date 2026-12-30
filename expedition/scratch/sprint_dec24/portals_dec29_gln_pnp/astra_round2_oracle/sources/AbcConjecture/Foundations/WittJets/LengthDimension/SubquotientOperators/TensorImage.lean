module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.SubquotientOps
open FiniteLengthSystem PP Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  col_mem : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_isFrame (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hv => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section Act
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem act_tmul (t : Matrix κ ι K) (v : ι → K) (w : W) : act W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [act_apply, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem act_eq_sum (t : Matrix κ ι K) (y : ι → W) : act W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [act_apply]

theorem dual_act (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (act W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [act_apply, mulVec, dotProduct]
end Act

variable {M : FiniteLengthSystem.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev tensorSpan (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toPP.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toPP.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem tmul_mem_pow {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toPP.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.mem_pow.2 fun i => U.1.smul_mem (v i) hw

theorem IsFrame.coe_map_pow (h : IsFrame b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = tensorSpan b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [act_eq_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.col_mem j, y j, Sub.mem_pow.1 hy j, rfl⟩
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨_, tmul_mem_pow (s *ᵥ v) hw, by rw [act_tmul, h.fix v hv]⟩

theorem IsFrame.length_map_pow_of_isFrame (h : IsFrame b t s) (U : M.Sub Unit) : lg ((U.pow (Fin r)).map t : M.Sub ι) = r * lg U := by
  have ker : (Sub.comap t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : act M.toPP.W t y = 0 := hy
    have := congrArg (act M.toPP.W s) e
    rwa [act_act, h.left_inv, act_one, map_zero] at this
  have := length_eq_map_add_ker t (U.pow (Fin r))
  rw [ker, inf_bot_eq, length_bot₂, add_zero, length_pow₃, Fintype.card_fin] at this
  exact this.symm

theorem mem_tensorSpan {U : M.Sub Unit} {x : ι → M.toPP.W} :
    x ∈ tensorSpan b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toPP.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_isFrame b
  rw [← h.coe_map_pow]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.map_pow_le t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [dual_act, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.col_mem j)
  · rintro ⟨hx, hl⟩
    refine ⟨act _ s x, Sub.map_pow_le s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := dual_act l t (act _ s x)
    rw [dual_act l s, h.fix _ (hl l)] at e
    exact congrFun e i

end AbcFoundations.WittJets.AutomorphicFormDictionary.SubquotientOps
