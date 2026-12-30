module

public import AbcConjecture.Foundations.WittJets.LengthDimension.CellOperators
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

private theorem val_inf_le {L : Type*} [RkLat L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZ : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ValLat.val_mono (inf_le_inf_left E hZ)
  have h₂ := ValLat.val_inf_sub_le E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ValLat.modular (Y ⊔ V') T
  have h₄ := RkLat.val_nonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ValLat.val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section Operators
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

private theorem length_mapEnd_aeval_eq {g : M.toPP.defEnd} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) : lg (A.mapEnd (Polynomial.aeval g f) : M.Sub Unit) = lg A := by
  have cop : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := cop.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.comapEnd (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.mapEnd_one _).ge.trans ?_)
    rw [← one]
    refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mapEnd_mul] <;>
      refine (Sub.mapEnd_mono _ ((Sub.gc_mapEnd _).l_le ?_)).trans (Sub.mapEnd_bot _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [length_eq_mapEnd_add_inf_ker (Polynomial.aeval g f) A, bot, length_bot₂, add_zero]

private theorem mapEnd_aeval_le {g : M.toPP.defEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) (h : ∀ i ≤ n, A.mapEnd (g ^ i) ≤ B) : A.mapEnd (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.mapEnd_sum_le fun i _ => (Sub.mapEnd_smul_le _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mapEnd_mul]
    exact ((Sub.mapEnd_mono _ ((Sub.gc_mapEnd _).l_le hA)).trans (Sub.mapEnd_bot _).le).trans bot_le
end Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace BlockActionData
variable (S : BlockActionData dep)

private theorem Nn_lt : (S.DegreeCeiling : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.N_pos.le

private theorem N_ge : 8 ≤ S.P.N := by
  have h₁ := S.Δ_ge
  have h₂ := S.ok.ε_le
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) * S.P.ε := by positivity
  rw [S.ok.Δ_eq] at h₁
  nlinarith [S.N_pos]

private theorem measurableSet_low (c : ℝ) :
    MeasurableSet (S.P.SubquotientRegion ∩ {ω | ∀ β' : WittPolynomials.Var dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurable_y (B := WittPolynomials.Var dep)
  refine S.P.measurableSet_subquotientRegion.inter ?_
  measurability

private theorem x_bounds {ω : Lv (WittPolynomials.Var dep)} (h : ω ∈ S.P.SubquotientRegion) (β : WittPolynomials.Var dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [vv] at h₁
  exact ⟨(h.2 β).1, by simp only [Par.y]; linarith⟩

private theorem low_mass_le : (gl (blockOrder₂ dep) S.κ).real (S.P.SubquotientRegion ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.DegreeCeiling + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WittPolynomials.Var dep)) := by
  have hN := S.N_ge
  have hNn := S.Nn_lt
  let G : Set (WittPolynomials.Var dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.SubquotientRegion ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.DegreeCeiling + 2} ⊆ S.P.cylinderX₂ G := fun ω h =>
    ⟨h.1.1, fun β => (S.x_bounds h.1 β).1, fun β => by linarith [(S.x_bounds h.1 β).2, h.2 β]⟩
  have vol : volume.real G = (3 * S.P.N) ^ Fintype.card (WittPolynomials.Var dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.flatX G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [vol] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WittPolynomials.Var dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.ε_le, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem meet_cell_le (β : WittPolynomials.Var dep) :
    lg (S.X.C.cell (S.P.SubquotientRegion ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.DegreeCeiling + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.DegreeCeiling)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.DegreeCeiling - 2) _ S.P.s (S.measurableSet_low _) S.ok.s_nonneg
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [Par.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.x_bounds h.1 β
    have gap := S.ok.gap β
    simp only [Par.y] at h₁
    have hj : (0 : ℝ) < (blockOrder₂ dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (blockOrder₂ dep β * (ω β).1 + (ω β).2) / (blockOrder₂ dep β + 1) + (S.P.A + S.P.Δ) / (blockOrder₂ dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (blockOrder₂ dep β)) (h₀.trans h₁.le)]
    linarith [S.Nn_lt, S.N_pos]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.low_mass_le (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem meet_le (β : WittPolynomials.Var dep) :
    lg (S.m.lift (S.X.C.cell (S.P.SubquotientRegion ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.DegreeCeiling + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.DegreeCeiling))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := by
  have meet := S.meet_cell_le β
  set E := S.X.C.cell (S.P.SubquotientRegion ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.DegreeCeiling + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.DegreeCeiling) with hY
  let T : Set (Lv (WittPolynomials.Var dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurableSet_levelBox (B := WittPolynomials.Var dep)
  have hK : S.X.K0 S.P ≤ S.X.C.cell S.P.levelBoxᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cell_union _ _ hV.compl hT]
    refine S.X.C.cell_mono (S.P.measurableSet_levelRegion₂.diff S.P.measurableSet_subquotientRegion) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.levelBox ⊔ Y ⊓ S.X.C.cell S.P.levelBoxᶜ :=
    S.X.keepV β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have loss : lg (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.K0 S.P)) ≤ lg (E ⊓ Y) + val (S.X.C.cell T) :=
    val_inf_le (S.X.C.isCompl_cell hV) keep
      (S.X.C.cell_mono (S.measurableSet_low _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.val_cell T hT, S.X.law] at loss
  rw [← S.m.lift_trace Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.lengthLiftLeSubAdd _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [length_mono₂ (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.K0 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    length_nonneg₃ (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.K0 S.P) ⊓ S.X.K0 S.P)]

private theorem Nb_pow_eq_mu_X_pow (β : WittPolynomials.Var dep) (i : ℕ) :
    S.BlockLevelEndomorphism β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [BlockLevelEndomorphism, ← pow_mul, map_pow]

private theorem mapEnd_Nb_pow_le (β : WittPolynomials.Var dep) (i : ℕ) {H H' : Set (WittPolynomials.Var dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.dr d' β = S.dr d β + i → (∀ β' ≠ β, S.dr d' β' = S.dr d β') → d' ∈ H') :
    (S.m.a.G.sub H).mapEnd (S.BlockLevelEndomorphism β ^ i) ≤ S.m.a.G.sub H' := by
  have mv := S.moves_μ (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← Nb_pow_eq_mu_X_pow] at mv
  refine (S.m.a.G.mapEnd_sub_of_shift (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.sub_mono ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [AutomorphicFormDictionary.dr, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [AutomorphicFormDictionary.dr, Finsupp.single_eq_of_ne hβ]

private theorem sub_le_lift_low : S.m.a.G.sub {d | ∀ β', S.dr d β' ≤ 2 * S.DegreeCeiling} ≤
    S.m.lift (S.X.C.cell (S.P.SubquotientRegion ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.DegreeCeiling + 2})) := by
  refine S.m.a.G.sub_le fun d hd => (S.m.box₁ d).trans (S.m.mono (S.X.C.cell_mono ?_ (S.measurableSet_low _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurable_y (B := WittPolynomials.Var dep)
    refine S.P.measurableSet_subquotientRegion.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem map_top_le (β : WittPolynomials.Var dep) {J : S.m.N.toPP.defEnd}
    (hJ : J ∈ WittPolynomials.piece S.p (PrimeFieldClosure₂ S.p) (dep := WittPolynomials.blockOrder dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.dd + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.sub {d | S.dr d β ≤ S.DegreeCeiling}).mapEnd
      (pv S.m.a.T (WittPolynomials.auxiliaryPoint S.p (PrimeFieldClosure₂ S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.DegreeCeiling)) := by
  have chi_eq : chi {β} = Pi.single β 1 := by
    funext β'
    simp [chi, Pi.single_apply]
  rw [Sub.mapEnd_mul, ← chi_eq]
  refine (Sub.mapEnd_mono _ (S.map_piece hJ _)).trans (S.m.a.G.mapEnd_sub_le ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.dd + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.dd + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.dr (d + w) β = S.dr d β + (w β : ℝ) / (S.p : ℝ) ^ (S.dd + β.1.2) := by
    simp only [AutomorphicFormDictionary.dr, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.dr d β ≤ S.DegreeCeiling from hd]

theorem ker_one (β : WittPolynomials.Var dep) :
    lg (Sub.comapEnd (S.BlockLevelEndomorphism β ^ S.DegreeCeiling) ⊥ ⊓ S.m.a.G.sub {d | S.dr d β ≤ S.DegreeCeiling ∧ ∀ β', S.dr d β' ≤ 2 * S.DegreeCeiling}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := by
  obtain ⟨J, hJ, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.BlockLevelEndomorphism β) f := e
  rw [← length_mapEnd_aeval_eq hf inf_le_left]
  refine (length_mono₂ (le_inf ?_ ?_)).trans (S.meet_le β)
  · refine (mapEnd_aeval_le f inf_le_left fun i hi => ?_).trans S.sub_le_lift_low
    refine (Sub.mapEnd_mono _ inf_le_right).trans (S.mapEnd_Nb_pow_le β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.mapEnd_mono _ (inf_le_right.trans (S.m.a.G.sub_mono fun d hd _ => hd.1))).trans (S.map_top_le β hJ)

private theorem kernel_finset (T : Finset (WittPolynomials.Var dep)) :
    lg (Sub.comapEnd (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.DegreeCeiling))) ⊥ ⊓
      S.m.a.G.sub {d | (∀ β ∈ T, S.dr d β ≤ S.DegreeCeiling) ∧ ∀ β, S.dr d β ≤ 2 * S.DegreeCeiling}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.comapEnd (1 : S.m.N.toPP.defEnd) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.mapEnd_one _).ge.trans ((Sub.gc_mapEnd _).l_u_le _))
    simp [bot, length_bot₂]
  | insert β T hβ ih =>
    rw [length_eq_mapEnd_add_inf_ker (S.BlockLevelEndomorphism β ^ S.DegreeCeiling), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← Nb_pow_eq_mu_X_pow]
    refine add_le_add ((length_mono₂ (le_inf ?_ ?_)).trans ih) ((length_mono₂ (le_inf inf_le_right ?_)).trans (S.ker_one β))
    · refine (Sub.gc_mapEnd _).le_u ?_
      rw [← Sub.mapEnd_mul]
      exact (Sub.gc_mapEnd _).l_le inf_le_left
    · refine (Sub.mapEnd_mono _ inf_le_right).trans
        (S.mapEnd_Nb_pow_le β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sub_mono fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : lg (S.ker ⊓ S.m.a.G.sub {d | ∀ β, S.dr d β ≤ S.DegreeCeiling}) ≤
    5 * Fintype.card (WittPolynomials.Var dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := by
  refine le_trans (length_mono₂ (inf_le_inf_left _ (S.m.a.G.sub_mono fun d hd _ => ?_)))
    ((S.kernel_finset Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.DegreeCeiling]⟩
  · rw [Finset.card_univ]
    ring
end BlockActionData

end AbcFoundations.WittJets.AutomorphicFormDictionary
