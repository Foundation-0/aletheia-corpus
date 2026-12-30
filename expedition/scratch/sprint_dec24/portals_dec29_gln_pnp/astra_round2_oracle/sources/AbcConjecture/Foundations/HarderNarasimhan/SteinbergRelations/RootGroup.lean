module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.Blocks

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open PP
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem coeff_eq_zero_of_sum_pow_smul [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure RootGroup (G : IntGrading M) (ε : ℤ) (U : ℕ → M.toPP.defEnd) (u : K → M.toPP.defEnd) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  blk : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem PreSL2Structure.rootGroup_one (S : PreSL2Structure M) : RootGroup S.toIntGrading 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.U_deg]
  blk α i l := by rw [one_mul, S.u_low]
  off α i j h := S.u_up α i j (by omega)
  add := S.u_add

theorem PreSL2Structure.rootGroup_neg_one (S : PreSL2Structure M) : RootGroup S.toIntGrading (-1) S.V S.v where
  sign := .inr rfl
  zero := S.V_zero
  deg i l := by simpa using S.V_deg (i + -1 * l) l
  blk α i l := by simpa using S.v_up α (i + -1 * l) l
  off α i j h := S.v_low α i j (by omega)
  add := S.v_add

namespace RootGroup
variable {G : IntGrading M} {ε : ℤ} {U : ℕ → M.toPP.defEnd} {u : K → M.toPP.defEnd} (h : RootGroup G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | hge
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hge]
    rcases h.sign with rfl | rfl <;> ring

theorem diag (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.blk α i 0

theorem u_zero : u 0 = 1 := by
  refine G.ext_blocks fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.orth i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.diag, G.idem]
    · rw [h.blk, zero_pow l.succ_ne_zero, zero_smul, G.orth]
      rcases h.sign with rfl | rfl <;> omega

def unit (α : K) : M.toPP.defEndˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.u_zero]
  inv_val := by rw [← h.add, neg_add_cancel, h.u_zero]

theorem unit_add (α β : K) : h.unit (α + β) = h.unit α * h.unit β := Units.ext (h.add α β)

theorem unit_zero : h.unit 0 = 1 := Units.ext h.u_zero

theorem unit_neg (α : K) : h.unit (-α) = (h.unit α)⁻¹ := Units.ext rfl

theorem fn_mul_u {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.fn τ * u (α * t) = u α * G.fn τ := by
  refine G.ext_blocks fun i j => ?_
  rw [G.block_fn_mul, G.block_mul_fn]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.blk, h.blk, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem stab {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.stab_of_blocks (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.zero T
  · rw [h.blk]
    exact ((hU l).mul (hπ _)).smul _

theorem blk_mul (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.mul_eq_sum ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.blk, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.blk, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.ext_right fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := coeff_eq_zero_of_sum_pow_smul (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.blk_mul α 1 i (l + m)
    rw [← h.add, h.blk, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem iSup_components (s : Set ℤ) :
    ⨆ i, ((G.cell s).mapEnd (u 1)).mapEnd (G.π i) = ⨆ l ∈ s, ⨆ m, im (U m * G.π l) := by
  simp only [← Sub.mapEnd_mul]
  simp only [G.mapEnd_cell]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, im_zero]
      exact bot_le
    · rw [h.blk]
      exact (im_smul_le _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => im (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.blk, one_pow, one_smul]

theorem stab_span [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, im (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, im (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, im (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, im (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => im (U m * G.π l)) m)
  simp only [Stab, FiniteLengthSystem.mapEnd_iSup, ← im_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.π_mul_π]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, im_zero]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (im_smul_le _ _).trans (le l hl _)
end RootGroup
end AbcFoundations.JetTheory
