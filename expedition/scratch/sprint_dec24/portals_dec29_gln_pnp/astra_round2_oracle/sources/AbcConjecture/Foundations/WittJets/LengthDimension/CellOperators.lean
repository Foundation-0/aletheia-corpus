module

public import AbcConjecture.Foundations.WittJets.LengthDimension.BlockMonomialAction
public import AbcConjecture.Foundations.WittJets.LengthDimension.Subquotient
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionLift
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations
public import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount
import AbcConjecture.Foundations.WittJets.LengthDimension.ShiftOperators.Basis
import AbcConjecture.Foundations.WittJets.LengthDimension.ShiftOperators.Shift

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem exists_head {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (PrimeFieldClosure₂ p) A] {T : WittPolynomials.Mon (WittPolynomials.blockOrder dep) →₀ A} {D : ℕ}
    (h : WittPolynomials.IsRep p (PrimeFieldClosure₂ p) T) (hcut : ∀ I (β : WittPolynomials.Var dep), p ^ (D + β.1.2 + 1) ≤ WittPolynomials.tw p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (Head p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WittPolynomials.head p dep (PrimeFieldClosure₂ p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h hcut
  obtain ⟨μ, hμ⟩ := ShiftOperators.exists_aeval (K := PrimeFieldClosure₂ p) ν fun β β' => ShiftOperators.commute_of_mem h (hν.nu_mem β) (hν.nu_mem β')
  obtain ⟨b, hb⟩ := ShiftOperators.exists_basis (π N) {a | WittPolynomials.generatorDegree₂ p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem Mod.cut {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ}
    {X : Geo p Ω j κ} {P : Par} {D : ℕ} (m : Mod X P D) (h : P.R + P.Δ + 3 ≤ p) (I : WittPolynomials.Mon (blockDepth₂ j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WittPolynomials.tw p I β) : m.a.T I = 0 := by
  refine ShiftOperators.eq_zero_of_mul_π m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + WittPolynomials.tw p I) = 0 := by
    by_contra hne
    have top := m.top _ hne β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + WittPolynomials.tw p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [dr, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.T_gr, zero, zero_mul]

namespace BlockActionData
variable (S : BlockActionData dep)
abbrev dr (d : WittPolynomials.Var dep → ℕ) (β : WittPolynomials.Var dep) : ℝ := AutomorphicFormDictionary.dr S.p (blockOrder₂ dep) S.dd d β

private theorem ε_le : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.ε_le]
private theorem Δ_pos : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.big]) S.ok.ε_pos.le
private theorem p_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem N_pos : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.Δ_eq, S.Δ_pos]) S.ok.ε_pos.le
theorem Δ_ge : 8 ≤ S.P.Δ := by nlinarith [S.ok.big, S.ε_le, S.Δ_pos]
theorem N_le_p : S.P.N ≤ S.p := by linarith [S.ok.R_ge, S.cut, S.Δ_pos, S.N_pos]
theorem blockPowerProduct_pos : 0 < S.BlockPowerProduct := Finset.prod_pos fun _ _ => pow_pos S.p_pos _

theorem K0_le_O : S.X.K0 S.P ≤ S.X.O S.P := by
  refine S.X.C.cell_mono (S.P.measurableSet_levelRegion₂.diff S.P.measurableSet_subquotientRegion) S.P.measurableSet_levelRegion
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.R_ge, S.N_pos]
theorem O_le_M : S.X.O S.P ≤ S.X.M S.P :=
  S.X.C.cell_mono S.P.measurableSet_levelRegion S.P.measurableSet_levelRegion₂ Set.inter_subset_left.eventuallyLE
private theorem region_diff_eq_levelCylinder_simplex : S.P.LevelRegion₂ \ S.P.LevelRegion = S.P.cylinderX₂ (Spx (WittPolynomials.Var dep) S.P.N) := by
  ext ω
  simp only [Par.LevelRegion, Par.LevelRegion₂, Par.cylinderX₂, Par.levelBox, Spx, Reg, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have hO' := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => hO' (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => hO' (.inr h)⟩
  · rintro ⟨hv, hx, hN⟩
    refine ⟨fun β => ⟨(hv β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (hv β).2.not_ge h
    · exact hN.not_ge h
theorem l0_eq : S.X.l0 S.P = (gl (blockOrder₂ dep) S.κ).real (S.P.cylinderX₂ (Spx (WittPolynomials.Var dep) S.P.N)) := by
  rw [← S.region_diff_eq_levelCylinder_simplex, measureReal_sdiff (s₂ := S.P.LevelRegion) Set.inter_subset_left S.P.measurableSet_levelRegion, Geo.l0, ValLat.rel,
    inf_eq_right.2 S.O_le_M, Geo.M, Geo.O, S.X.C.val_cell _ S.P.measurableSet_levelRegion₂,
    S.X.C.val_cell _ S.P.measurableSet_levelRegion, S.X.law]
theorem l0_near : |S.X.l0 S.P - S.P.r * volume.real (Spx (WittPolynomials.Var dep) S.P.N)| ≤
    10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε * (S.P.r * volume.real (Spx (WittPolynomials.Var dep) S.P.N)) := by
  rw [S.l0_eq]
  refine S.ok.flatX _ (measurableSet_reg _ _ _) fun x hx β => ⟨(reg_subset _ _ _ x hx β).1, ?_⟩
  linarith [(reg_subset _ _ _ x hx β).2, S.N_pos]
private theorem vol_le_l0 : S.P.r * volume.real (Spx (WittPolynomials.Var dep) S.P.N) ≤ 2 * S.X.l0 S.P := by
  have h := (abs_le.1 S.l0_near).1
  have hv := (mul_pos S.ok.r_pos (volume_simplex_pos (B := WittPolynomials.Var dep) S.N_pos)).le
  have hε : 10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.ε_le, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε hv]
theorem l0_pos : 0 < S.X.l0 S.P := by
  linarith [S.vol_le_l0, mul_pos S.ok.r_pos (volume_simplex_pos (B := WittPolynomials.Var dep) S.N_pos)]
theorem rΔ_le : S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) ≤ 2 * S.X.l0 S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_volume_simplex S.N_pos)) S.ok.r_pos.le).trans S.vol_le_l0
  rcases Nat.eq_zero_or_pos (Fintype.card (WittPolynomials.Var dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.Δ_pos.le ?_ _
    have hε : S.P.ε * Fintype.card (WittPolynomials.Var dep) ≤ 1 := by nlinarith [S.ok.ε_le, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.Δ_eq]
    nlinarith [S.N_pos]

theorem mem_cs {t d : WittPolynomials.Var dep → ℕ} : d ∈ S.cs t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.dr d β ∧ S.dr d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.dd := pow_pos S.p_pos _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.p_pos _
  have e : S.dr d β = d β / S.p ^ S.dd / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem add_mem_cs {t d : WittPolynomials.Var dep → ℕ} (s : WittPolynomials.Var dep → ℕ) : d + S.p ^ S.dd • s ∈ S.cs (t + s) ↔ d ∈ S.cs t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem eq_of_mem_cs {t t' d : WittPolynomials.Var dep → ℕ} (h : d ∈ S.cs t) (h' : d ∈ S.cs t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem far_le_O : S.m.a.G.sub {d | S.P.N + Fintype.card (WittPolynomials.Var dep) * (S.P.Δ + 2) ≤ ∑ β, S.dr d β} ≤
    S.m.lift (S.X.O S.P) := by
  refine S.m.a.G.sub_le fun d hd => (S.m.box₁ d).trans (S.m.mono ?_)
  have meas : MeasurableSet {ω : Lv (WittPolynomials.Var dep) | ∀ β, |S.P.y ω β - S.dr d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurable_y).sub_const _).abs) measurable_const
  refine S.X.C.cell_mono (S.P.measurableSet_subquotientRegion.inter meas) S.P.measurableSet_levelRegion (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨hv, hx⟩, hy⟩
  refine ⟨fun β => ⟨(hv β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.dr d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (hv β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.dr d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem O_le_far : S.m.lift (S.X.O S.P) ≤ S.m.a.G.sub {d | S.P.N - 2 * Fintype.card (WittPolynomials.Var dep) ≤ ∑ β, S.dr d β} := by
  refine (S.m.box₂ _ S.P.measurableSet_levelRegion).trans (S.m.a.G.sub_mono ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, hv, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (hv β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.dr d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (hv β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.dr d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem Moves.mul {s s' : WittPolynomials.Var dep → ℕ} {f g} (h : S.Moves s f) (h' : S.Moves s' g) : S.Moves (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem Moves.cell {s : WittPolynomials.Var dep → ℕ} {f} (h : S.Moves s f) (t : WittPolynomials.Var dep → ℕ) :
    (S.cell t).mapEnd f ≤ S.cell (t + s) :=
  ShiftOperators.mapEnd_sub_le_of_shift _ h fun _ hd => (S.add_mem_cs s).2 hd
theorem moves_of_mem {s : WittPolynomials.Mon dep} {f} (h : f ∈ WittPolynomials.cellGr S.p (PrimeFieldClosure₂ S.p) S.dd S.m.a.T s) : S.Moves s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show WittPolynomials.tw S.p I = S.p ^ S.dd • (s : WittPolynomials.Var dep → ℕ) from funext hI]
    exact S.m.a.T_gr I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem moves_one : S.Moves 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem Moves.pow {s : WittPolynomials.Var dep → ℕ} {f} (h : S.Moves s f) (n : ℕ) : S.Moves (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact moves_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem Moves.proj_mul_mul_proj_eq_zero_of_ne {s a : WittPolynomials.Var dep → ℕ} {f} (h : S.Moves s f) (hne : s ≠ a) (t : WittPolynomials.Var dep → ℕ) :
    S.m.a.G.pr (S.cs (t + a)) * f * S.m.a.G.pr (S.cs t) = 0 :=
  ShiftOperators.proj_mul_shift_mul_proj_eq_zero _ h fun _ hd hd' =>
    hne (add_left_cancel (S.eq_of_mem_cs ((S.add_mem_cs s).2 hd) hd'))
variable (S)
theorem moves_μ (a : WittPolynomials.Mon dep) : S.Moves a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ moves_one
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((moves_of_mem (S.h.lift.nu_mem β)).pow n)
theorem map_piece {Q : (WittPolynomials.Var dep → ℕ) → Prop} {f} (h : f ∈ WittPolynomials.piece S.p (PrimeFieldClosure₂ S.p) (dep := WittPolynomials.blockOrder dep) S.m.a.T Q)
    (H : Set (WittPolynomials.Var dep → ℕ)) :
    (S.m.a.G.sub H).mapEnd f ≤ S.m.a.G.sub {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := ShiftOperators.mapsTo _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact ShiftOperators.mapEnd_sub_le_of_shift _ (S.m.a.T_gr I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : WittPolynomials.Mon dep) {U : Submodule (PrimeFieldClosure₂ S.p) S.m.N.toPP.defEnd}
    (hU : ∀ s : WittPolynomials.Mon dep, (∀ ω, WittPolynomials.generatorDegree₂ S.p ω s = WittPolynomials.generatorDegree₂ S.p ω a) → WittPolynomials.hgt S.p a < WittPolynomials.hgt S.p s →
      ∀ f, S.Moves s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← ShiftOperators.map_monomial] at h
  refine (iSup₂_le fun s hs f hf => hU s (ShiftOperators.bdeg_eq_of_bdeg_indicator_eq hs.1) hs.2 f (moves_of_mem hf) : _ ≤ U) h

theorem map_ϱ (a : WittPolynomials.Mon dep) (t : WittPolynomials.Var dep → ℕ) : (S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.sub {d | ∃ s : WittPolynomials.Mon dep, (∀ ω, WittPolynomials.generatorDegree₂ S.p ω s = WittPolynomials.generatorDegree₂ S.p ω a) ∧ d ∈ S.cs (t + s)} := by
  have one : ∀ s : WittPolynomials.Mon dep, (∀ ω, WittPolynomials.generatorDegree₂ S.p ω s = WittPolynomials.generatorDegree₂ S.p ω a) → ∀ f, S.Moves s f → f ∈ ShiftOperators.mapsTo (S.cell t)
      (S.m.a.G.sub {d | ∃ s : WittPolynomials.Mon dep, (∀ ω, WittPolynomials.generatorDegree₂ S.p ω s = WittPolynomials.generatorDegree₂ S.p ω a) ∧ d ∈ S.cs (t + s)}) :=
    fun s hs f hf => (hf.cell t).trans (S.m.a.G.sub_mono fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.moves_μ a))).1 (S.lead a fun s hs _ => one s hs)
theorem proj_mul_rho_monomial_mul_proj_self (a : WittPolynomials.Mon dep) (t : WittPolynomials.Var dep → ℕ) :
    S.m.a.G.pr (S.cs (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.pr (S.cs t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.pr (S.cs t) := by
  have h := S.lead a (U := ShiftOperators.killed (S.m.a.G.pr (S.cs (t + a))) (S.m.a.G.pr (S.cs t)))
    fun s _ hs f hf => hf.proj_mul_mul_proj_eq_zero_of_ne (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [ShiftOperators.mem_killed, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (ShiftOperators.proj_mul_shift_mul_proj _ (S.moves_μ a) fun _ hd => (S.add_mem_cs a).2 hd)
theorem proj_mul_rho_monomial_mul_proj_eq_zero {a a' : WittPolynomials.Mon dep} (hne : a' ≠ a) (h : WittPolynomials.hgt S.p a ≤ WittPolynomials.hgt S.p a') (t : WittPolynomials.Var dep → ℕ) :
    S.m.a.G.pr (S.cs (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.pr (S.cs t) = 0 := by
  have one : ∀ s : WittPolynomials.Mon dep, s ≠ a → ∀ f, S.Moves s f →
      f ∈ ShiftOperators.killed (S.m.a.G.pr (S.cs (t + a))) (S.m.a.G.pr (S.cs t)) :=
    fun s hs f hf => hf.proj_mul_mul_proj_eq_zero_of_ne (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' hne _ (S.moves_μ a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : WittPolynomials.Mon dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.DegreeCeiling
private theorem ker_eq : S.ker = Sub.comapEnd (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem ker_μ_le {a : WittPolynomials.Mon dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.DegreeCeiling) :
    Sub.comapEnd (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.ker := by
  have e : (MvPolynomial.monomial S.top 1 : WittPolynomials.O (PrimeFieldClosure₂ S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.ker_eq, e, map_mul, ← (Sub.gc_mapEnd _).le_iff_le, Sub.mapEnd_mul,
    le_bot_iff.1 ((Sub.gc_mapEnd _).l_u_le ⊥), Sub.mapEnd_bot]
theorem graded_ker : S.m.a.G.Graded S.ker := S.ker_eq ▸ S.m.a.G.graded_ker (S.moves_μ S.top)
end BlockActionData

end AbcFoundations.WittJets.AutomorphicFormDictionary
