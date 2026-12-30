module
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
public import AbcConjecture.NumberFields.Vojta.GaussMap.ComponentDerivations

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Gauss AbcNumberFields.V.Gauss.Exit GaussHyp MvPolynomial

namespace Homogenise

theorem le_iterate_succ {G : ℕ → ℕ} (hG : Good G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem pow_le_of_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((le_iterate_succ h.1 g 98).trans (h.2 g))

theorem le_pow_self (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem degree_leadPad_le (D : ℕ) (α : S.σ →₀ ℕ) :
    (leadPad S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [leadPad, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ freeBlocks S, (D - Finsupp.weight (blockWeight S) α b) ≤ ∑ _b ∈ freeBlocks S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (freeBlocks S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem totalDegree_homogenize_le (p : MvPolynomial S.σ ℤ) :
    (homogenize S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [homogenize]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + leadPad S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (degree_leadPad_le _ α)

theorem natAbs_coeff_homogenize_le (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((homogenize S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [homogenize, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem sum_natAbs_rename {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def dehomogenize (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.Free lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem aeval_dehomogenize (hl : S.IsLead lead) (H : MvPolynomial (S.Free lead) ℤ) :
    aeval (dehomogenize S lead) (homogenize S lead (rename Subtype.val H)) = H := by
  erw [aeval_homogenize (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [dehomogenize, t.2]
  · intro s
    simp [dehomogenize, hl s]

end Homogenise

open Homogenise in
theorem homogeniseOf : HomogeniseOf := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, hH0, hHb, hHx⟩
  have hpow := pow_le_of_lift hGG' g
  have hsmall := le_pow_self g
  refine ⟨homogenize S lead (rename Subtype.val H), ?_, ⟨⟨_, isWeightedHomogeneous_homogenize hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply hH0
    rw [← aeval_dehomogenize hl H, h0, map_zero]
  · refine (totalDegree_homogenize_le _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans hHb.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := hsmall.1.trans hpow
  · intro γ
    refine (natAbs_coeff_homogenize_le _ γ).trans ?_
    rw [sum_natAbs_rename Subtype.val_injective]
    exact hHb.2.trans (hsmall.2.trans hpow)
  · rw [aeval_homogenize (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact hHx

end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
