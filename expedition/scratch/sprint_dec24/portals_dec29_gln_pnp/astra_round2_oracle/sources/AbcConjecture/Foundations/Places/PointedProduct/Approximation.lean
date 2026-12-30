module

public import AbcConjecture.Foundations.Places.PointedProduct.Bigrading
public import AbcConjecture.Foundations.Places.Pointed.Defs
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone FiniteLengthSystem

theorem LeveledPartitionParty.IsOn.eq_zero_of_disjoint {x : LeveledPartitionParty Name} {I I' : Finset Name} (h : x.IsOn I) (h' : x.IsOn I')
    (hd : Disjoint I I') : x = .zero := by
  have h₀ := h.inter h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [Supp.zero_apply]
  split_ifs with ht
  · rw [h₀.neg t ht, Supp.off_empty, inf_bot_eq]
  · exact top_unique (Supp.fine_empty.ge.trans (h₀.pos t (not_le.1 ht)))

theorem LeveledPartitionParty.F_fine_ne_zero {I : Finset Name} (hI : I.Nonempty) : LeveledPartitionParty.F (fine I) ≠ .zero := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : fine I = ⊤ := by simpa [LeveledPartitionParty.F, LeveledPartitionParty.zero, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : fine I (fun _ => 0) fun k => ⟨1, Alphabet.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using Supp.fine_iff.1 h₂ n hn

namespace ModelOn
variable (m : ModelOn Name)

abbrev words (I : Finset Name) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | PP.Word (stepsOn LeveledPartitionParty.Chain m.F I) ι S}
abbrev top (I : Finset Name) : m.M.F := m.F (.F (fine I))

variable {I I' : Finset Name} {x x' : LeveledPartitionParty Name}
theorem stepsIn_words (hx : x.Chain) (h : x.IsOn I) : StepsIn (m.words I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem stepsIn_top (I : Finset Name) : StepsIn (m.words I) (m.top I) :=
  m.stepsIn_words (LeveledPartitionParty.chain_F le_rfl) (LeveledPartitionParty.isOn_F le_rfl)
theorem mean_top (I : Finset Name) : (m.top I).mean = 0 :=
  (m.rep.mean_eq isLeveledPartitionPartyClass_chain m.isModel (LeveledPartitionParty.chain_F le_rfl)).1
theorem law_top (hI : I.Nonempty) (a : ℝ) : (m.top I).law {a} = 0 :=
  m.rep.law_singleton isLeveledPartitionPartyClass_chain m.isModel (LeveledPartitionParty.chain_F le_rfl) (LeveledPartitionParty.F_fine_ne_zero hI) a
theorem F_lift_zero (I : Finset Name) (ϱ : ℝ≥0) : m.F (LeveledPartitionParty.zero.lift ϱ I) = ϱ • m.top I := by
  rw [m.F_lift isLeveledPartitionPartyClass_chain.zero LeveledPartitionParty.isOn_zero, m.rep.zero, box_zero]
theorem box_F_lift (h : x.IsOn I) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (hc : (x.lift ϱ I).Chain) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_lift, m.F_lift hc (h.lift hϱ)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → LeveledPartitionParty Name) (β : κ → ℝ)

def twoLift (I I' : Finset Name) (ϱ ϱ' : ℝ) : ℝ :=
  jd v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift ϱ' I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem twoLift_comm (ϱ ϱ' : ℝ) : m.twoLift v y y' β I I' ϱ ϱ' = m.twoLift v y' y β I' I ϱ' ϱ := by
  simp only [twoLift, box_comm (m.F ((y _).lift ϱ I))]

variable {v y y'} (hv : HasUnits v) (hd : Disjoint I I') (hy : ∀ i, (y i).IsOn I) (hy' : ∀ i, (y' i).IsOn I')
  {ϱ₀ : ℝ} (h₀ : 0 ≤ ϱ₀) (ch : ∀ ϱ ≥ ϱ₀, ∀ i, ((y i).lift ϱ I).Chain) (ch' : ∀ ϱ ≥ ϱ₀, ∀ i, ((y' i).lift ϱ I').Chain)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem twoLift_self {ϱ : ℝ} (hϱ : ϱ₀ ≤ ϱ) : m.twoLift v y y' β I I' ϱ ϱ =
    joinDeg m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : Sys Name ρ κ).mapLeveledPartitionParty (LeveledPartitionParty.lift ϱ (I ∪ I'))) := by
  rw [joinDeg_eq, twoLift]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ hϱ i) (ch' ϱ hϱ i) ((hy i).lift (h₀.trans hϱ)) ((hy' i).lift (h₀.trans hϱ)) hd,
    ← LeveledPartitionParty.lift_add (hy i) (hy' i) hd (h₀.trans hϱ)]
  rfl

include hv
theorem twoLift_anti {ϱ σ ϱ' : ℝ} (hϱ : ϱ₀ ≤ ϱ) (hσ : ϱ ≤ σ) (hϱ' : ϱ₀ ≤ ϱ') :
    m.twoLift v y y' β I I' σ ϱ' ≤ m.twoLift v y y' β I I' ϱ ϱ' := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := joinDegree_box_le m.mass hv (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift ϱ' I')) β
  rw [Fil.mean_smul, mean_top, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [twoLift]
  congr 1
  funext i
  rw [← m.box_F_lift (hy i) (h₀.trans hϱ) (ch ϱ hϱ i)]
  exact Indep.box_assoc (m.prod.indep hd) (PP.closed_word _) (PP.closed_word _)
    ((m.stepsIn_top I).smul (PP.closed_word _) τ) (m.stepsIn_words (ch ϱ hϱ i) ((hy i).lift (h₀.trans hϱ)))
    (m.stepsIn_words (ch' ϱ' hϱ' i) ((hy' i).lift (h₀.trans hϱ')))

theorem le_twoLift {L : ℝ} (lim : Tendsto (fun ϱ => m.twoLift v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ ϱ' : ℝ}
    (hϱ : ϱ₀ ≤ ϱ) (hϱ' : ϱ₀ ≤ ϱ') : L ≤ m.twoLift v y y' β I I' ϱ ϱ' := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop ϱ'] with σ h h'
  refine (m.twoLift_anti β hv hd hy hy' h₀ ch ch' hϱ h (hϱ'.trans h')).trans ?_
  rw [twoLift_comm, m.twoLift_comm v y]
  exact m.twoLift_anti β hv hd.symm hy' hy h₀ ch' ch hϱ' h' hϱ

theorem joinDegree_bigraded_between {L : ℝ} (lim : Tendsto (fun ϱ => m.twoLift v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (hϱ : ϱ₀ ≤ ϱ) {η : ℝ} (B : Bigr (m.words I) (m.words I') (m.top I) (m.top I') ϱ η) :
    jd v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.twoLift v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.stepsIn_words (ch ϱ hϱ i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.stepsIn_words (ch' ϱ hϱ i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, ϱ₀ ≤ ϱ + σ := fun σ => hϱ.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower hv _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper hv _ _ β s s'⟩
  · rw [m.box_F_lift (hy' i) ϱ.coe_nonneg (ch' ϱ hϱ i)]
    exact m.stepsIn_words (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.box_F_lift (hy i) ϱ.coe_nonneg (ch ϱ hϱ i),
      fun i => m.box_F_lift (hy' i) ϱ.coe_nonneg (ch' ϱ hϱ i)]
    exact m.le_twoLift β hv hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : Bigr (m.words I) (m.words I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : LeveledPartitionParty Name) : B.N.F :=
  if x = .zero then 0 else if x.IsOn I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approx_zero : approx B .zero = 0 := ite_eq_left rfl

theorem stepsIn_approx (h : x.IsOn I) (hc : (x.lift ϱ I).Chain) : StepsIn B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.zero B.closed, B.steps _ (m.stepsIn_words hc (h.lift ϱ.coe_nonneg))]

theorem stepsIn_approx' (hd : Disjoint I I') (h : x.IsOn I') (hc : (x.lift ϱ I').Chain) :
    StepsIn B.𝒱' (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.zero B.closed', absurd (h₁.eq_zero_of_disjoint h hd) h₀,
    B.steps' _ (m.stepsIn_words hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem dist_approx_le (x : LeveledPartitionParty Name) :
    dist (approx B x) (B.G (m.F ((if x.IsOn I then x else .zero).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.IsOn I then .zero else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.small'
  have h₃ := (nrm_nonneg _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := dist_box 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [box_zero, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [F_lift_zero, F_lift_zero]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ LeveledPartitionParty.isOn_zero) h
  · rw [F_lift_zero, dist_box_self]; linarith
  · rw [F_lift_zero, box_comm, dist_box_self]; linarith

theorem IsPointed.tendsto_approx {J : SysFun Name} (hJ : m.IsPointed J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, Bigr (m.words I) (m.words I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Name ρ κ)
    (hs : s.Valid fun x => x.IsOn I ∨ x.IsOn I') :
    Tendsto (fun n => joinDeg (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have hv : HasUnits v := hs.2
  set y : κ → LeveledPartitionParty Name := fun i => if (x i).IsOn I then x i else .zero with hy₀
  set y' : κ → LeveledPartitionParty Name := fun i => if (x i).IsOn I then .zero else x i with hy₀'
  have hy : ∀ i, (y i).IsOn I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, LeveledPartitionParty.isOn_zero]
  have hy' : ∀ i, (y' i).IsOn I' := fun i => by
    simp only [hy₀']; split_ifs with h
    exacts [LeveledPartitionParty.isOn_zero, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, hy₀']; split_ifs
    exacts [LeveledPartitionParty.add_zero' _, (LeveledPartitionParty.add_comm' _ _).trans (LeveledPartitionParty.add_zero' _)]
  have on : Sys.IsSystemOn ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨ϱ₀, hϱ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).eventually_chain_lift).and
      (eventually_all.2 fun i => (hy' i).eventually_chain_lift)))
  have h₀ := (hϱ₀ ϱ₀ le_rfl).1
  have ch := fun ϱ h => (hϱ₀ ϱ h).2.1
  have ch' := fun ϱ h => (hϱ₀ ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.twoLift v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (hJ ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, hv⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop ϱ₀] with ϱ hϱ
    rw [m.twoLift_self β hd hy hy' h₀ ch ch' hϱ, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have near : ∀ n : ℕ, |joinDeg (approx (B n)) ⟨v, x, β⟩ - jd v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [joinDeg_eq]
    refine (abs_joinDegree_sub_le (B n).mass hv _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => dist_approx_le (B n) (x i)
  have large : ∀ᶠ n : ℕ in atTop, ϱ₀ ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop ϱ₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [large] with n hn
    have h₁ := (m.joinDegree_bigraded_between β hv hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (near n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [large] with n hn
    have h₁ := (m.joinDegree_bigraded_between β hv hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (near n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end ModelOn
end AbcFoundations
