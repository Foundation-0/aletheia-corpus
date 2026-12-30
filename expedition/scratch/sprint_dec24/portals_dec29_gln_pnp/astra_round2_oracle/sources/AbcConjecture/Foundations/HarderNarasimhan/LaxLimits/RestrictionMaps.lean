module

public import AbcConjecture.Foundations.HarderNarasimhan.LaxLimits.LaxMaps
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepwiseInequalities
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.HarderNarasimhan
open HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem mem_liftSq_res (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ PP.liftSq A B (res A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (exists_res A B h).choose_spec Unit S x
  rwa [directSumSub_unit_eq, directSumSub_unit_eq] at this
theorem res_inf_self (S : M.Sub Unit) : res A B h Unit (S ⊓ A) = res A B h Unit S := by
  refine le_antisymm ((res A B h Unit).mono inf_le_left) (liftSq_le_iff.1 fun x hx => ?_)
  rwa [mem_liftSq_res, inf_assoc, inf_idem, ← mem_liftSq_res A B h]
theorem res_unit_top : res A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := res_surjective A B h Unit ⊤
  exact top_unique (hS ▸ (res A B h Unit).mono le_top)
theorem res_unit_bot : res A B h Unit ⊥ = ⊥ :=
  RkLat.eq_bot_of_val (by rw [FiniteLengthSystem.val_eq_length, length_res, bot_inf_eq, bot_inf_eq, sub_self])
theorem inducedFiltration_step (x : M.F) (a : ℝ) : (inducedFiltration₂ A B h x).step a = res A B h Unit (x.step a) := rfl
theorem within_inducedFiltration {x : M.F} {R : ℝ} (hx : x.Within R) : (inducedFiltration₂ A B h x).Within R :=
  ⟨fun a ha => by rw [inducedFiltration_step, hx.low a ha, res_unit_top], fun a ha => by rw [inducedFiltration_step, hx.high a ha, res_unit_bot]⟩

end Res

section Chain
variable (C : M.FChain)

theorem mem_liftSq_grMap (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ PP.liftSq _ _ (C.grMap Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.exists_grMap Unit).choose_spec.2.2 S x).trans ?_
  simp only [PP.Sub.pow_unit]

def summand (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem act_summand {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    act M.W (summand K j) y q = if q.2 = j then y () else 0 := by
  simp [act_apply, summand, ite_smul]

theorem exists_lax_gr : ∃ ρ : ∀ j : Fin C.n, Lax (sq (C.c j.castSucc) ⊥ bot_le) C.gr, ∀ S H,
    C.grMap Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (res (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (summand K j) ≤ PP.Sub.pi fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine PP.Sub.mem_pi.2 fun k => ?_
    simp only [act_summand]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => exists_lax_sq bot_le C.pi_le (summand K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (liftSq_le_iff.1 fun x hx => ?_) h,
    fun h => liftSq_le_iff.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [mem_liftSq_res, sup_bot_eq] at hy
    refine (mem_liftSq_grMap C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => act M.W (summand K j) (fun u => y ((), u)) ((), k), ?_, _, PP.Sub.mem_pi.1 hx k, ?_⟩
    · simp only [act_summand]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_liftSq_grMap C S x).1 hx j)
    have sum : x = ∑ j, fun q => act M.W (summand K j) (a j + b j) q.2 := by
      funext q
      simp [act_summand, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => liftSq_le_iff.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (mem_liftSq_res _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine PP.Sub.mem_pi.2 fun k => ?_
    simp only [Pi.sub_apply, act_summand]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end AbcFoundations.HarderNarasimhan
