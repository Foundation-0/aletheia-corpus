module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs
import AbcConjecture.Foundations.Tiling.AdditiveLaws.AdditiveFunctions
import AbcConjecture.Foundations.Tiling.AdditiveLaws.Splitting
import AbcConjecture.Foundations.Tiling.AdditiveLaws.Laws

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling

open AdditiveLaws in
theorem exists_additive (I : Finset Bit) (E : Finset ℝ) (J : SysFun Bit) (hadd : LawAdd I E J)
    (hdiag : LawDiag I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → SysFun Bit)
    (hq : ∀ ℓ ∈ P, Shared I E (q ℓ) J ℓ ∧ LawSub I E (q ℓ) ∧ LawDouble I E (q ℓ)) (hstar : LawStar I E J P q) :
    ∃ Δ : ℕ → SysFun Bit, (∀ ℓ ∈ P, Shared I E (Δ ℓ) J ℓ ∧ LawAdd I E (Δ ℓ) ∧ LawDiag I E (Δ ℓ)) ∧
      LawStar I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, LawMono I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have hdg : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → LeveledPartitionParty Bit} (hx : ∀ j, Local I E (x j)) (β : ρ → ℝ),
      (AdditiveLaws.cls (valid_diag hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        belowPairs hadd hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (Sys.diag x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨valid_diag hx β⟩, rfl, hW ▸ below_diag hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (valid_diag hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := exists_additive_monoid (B := belowPairs hadd hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => onCls (q ℓ))
    (fun ℓ a b => a.ind fun hs => b.ind fun ht => by
      rw [cls_add, onCls_cls (hmono ℓ), onCls_cls (hmono ℓ), onCls_cls (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.ind fun hs => by
      rw [cls_add, onCls_cls (hmono ℓ), onCls_cls (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.ind fun hs => by
      obtain ⟨x, β, hx, h⟩ := AdditiveLaws.exists_diag hs
      exact ⟨_, _, (hdg hx β).1, fun ℓ => (onCls_cls (hmono ℓ) _).trans_le ((hdg hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (lawStar_iff.1 hstar _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [onCls_cls (hmono ℓ)])
  let D' : ℕ → Cls I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => ofCls (D' ℓ), fun ℓ hℓ => ?_, lawStar_iff.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨shared_ofCls (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, lawAdd_ofCls _, fun x β hx => ?_⟩
    refine (ofCls_eq _ (valid_diag hx β)).trans (eq_of_star hw (fun ℓ => ?_) (hB _ (hdg hx β).1) _)
    rw [← ofCls_eq (D ℓ) (valid_diag hx β)]
    exact (ofCls_le (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (valid_diag hx β)).trans ((hdg hx β).2 ℓ)
  · refine (hB (AdditiveLaws.cls hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, ofCls_eq _ hs]

end AbcFoundations.Tiling
