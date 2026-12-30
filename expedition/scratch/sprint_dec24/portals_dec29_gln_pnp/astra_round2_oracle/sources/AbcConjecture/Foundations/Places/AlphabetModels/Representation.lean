module

public import AbcConjecture.Foundations.Places.AlphabetModels.Model
import AbcConjecture.Foundations.Places.NormalLaw.Basic
import AbcConjecture.Foundations.Places.NormalLaw.SpanConvergence
import AbcConjecture.Foundations.Preliminaries.Filtrations.MeanIntegral
import AbcConjecture.Foundations.Preliminaries.Probability.IntegratedTail

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N]

namespace Rep
variable {Q : LeveledPartitionParty N → Prop} {J : SysFun N} {Δ : ℕ → SysFun N} {M : FiniteLengthSystem.{0} ℚ} {F : LeveledPartitionParty N → M.F}
  (r : Rep Q J M F) (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ)

omit [DecidableEq N] in
private theorem valid_pair {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (Sys.pair x x' ϑ).Valid Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem joinDegree_eq_J {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (hv : HasUnits v)
    {x : κ → LeveledPartitionParty N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : jd v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (joinDeg_eq F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, hv⟩)

include r h in
private theorem mean_zero {x : LeveledPartitionParty N} (hx : Q x) : (F x).mean = 0 := by
  have deg := r.joinDegree_eq_J (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.laws.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [joinDegree_one_eq_sum r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem pair_eq {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (Sys.pair x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Fil.law2 (F x) (F x') := by
  have snd := Fil.integrable_snd (F x) (F x')
  have raised : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Fil.law2 (F x) (F x')) := snd.add (integrable_const ϑ)
  have excess : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Fil.law2 (F x) (F x')) :=
    StopLoss.integrable_cut ((Fil.integrable_fst (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (Sys.pair x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂Fil.law2 (F x) (F x') := by
    rw [← r.deg _ (valid_pair hx hx' ϑ), joinDeg_eq, ← joinDegree_pair_eq_integral_max r.mass]
    simp only [Sys.pair, apply_ite F]
  simp only [deg, split]
  rw [integral_add raised excess, integral_add snd (integrable_const ϑ), ← Fil.mean_eq_snd, r.mean_zero h hx',
    integral_const, Fil.jointLaw_univ, FiniteLengthSystem.mass_eq, r.mass, one_smul, zero_add]

private theorem law_eq {x : LeveledPartitionParty N} (hx : Q x) :
    (F x).law = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine NormalLaw.law_eq_normal fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← NormalLaw.integral_excess_zero, ← r.zero, ← r.pair_eq hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.oneChain_zero,
    hI.entropyDist_zero]

theorem length_step_eq_normalTail {x : LeveledPartitionParty N} (hx : Q x) (b : ℝ) : FiniteLengthSystem.lg ((F x).step b) = normalTail x.norm b := by
  rw [← FiniteLengthSystem.val_eq_length, ← Fil.law_Ici, r.law_eq hQ h hx, NormalLaw.normal_Ici]
theorem law_singleton {x : LeveledPartitionParty N} (hx : Q x) (h0 : x ≠ LeveledPartitionParty.zero) (b : ℝ) : (F x).law {b} = 0 := by
  rw [r.law_eq hQ h hx, NormalLaw.normal_singleton (mt (hQ.plus hx).norm_eq_zero.1 h0)]

private theorem pair_sub {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    J (Sys.pair x x' ϑ) - ϑ = Fil.ell (F x) (F x') ϑ := by
  rw [r.pair_eq hQ h hx hx', Fil.ell_eq _ _ _ hϑ, add_sub_cancel_left]

theorem dist_sq_eq {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (Sys.pair x x' ϑ) - ϑ) + (J (Sys.pair x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (Sys.pair x x' ϑ) - ϑ) + (J (Sys.pair x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => Fil.ell (F x) (F x') ϑ + Fil.ell (F x') (F x) ϑ)
      (fun ϑ => (J (Sys.pair x x' ϑ) - ϑ) + (J (Sys.pair x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ hϑ => by
    simp only [r.pair_sub hQ h hx hx' (le_of_lt hϑ), r.pair_sub hQ h hx' hx (le_of_lt hϑ)]
  refine ⟨((Fil.integrableOn_ell _ _).add (Fil.integrableOn_ell _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ Fil.ell y y' ϑ := fun _ _ _ => integral_nonneg fun _ => ValLat.rel_nonneg _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, Fil.dist_def,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem pair_zero_le {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') : J (Sys.pair x x' 0) ≤ dist (F x) (F x') := by
  have e := r.pair_sub hQ h hx hx' le_rfl
  simp only [sub_zero, Fil.ell] at e
  exact e.trans_le (Fil.integral_rel_step_le (L := M.Sub Unit) r.mass _ _)
theorem dist_chain {I : Finset N} {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (hc : LeveledPartitionParty.OneChain I x x') :
    dist (F x) (F x') = LeveledPartitionParty.entropyDist I x x' := by
  have comm : LeveledPartitionParty.entropyDist I x' x = LeveledPartitionParty.entropyDist I x x' := by
    simp only [LeveledPartitionParty.entropyDist, sub_sq_comm (x.level I _)]
  have sq := (r.dist_sq_eq hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    NormalLaw.two_mul_integral_excess] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem mean_eq {x : LeveledPartitionParty N} (hx : Q x) : (F x).mean = 0 ∧ nrm (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.mean_zero h hx, by rw [nrm, ← r.zero, r.dist_chain hQ h hx hQ.zero hI.oneChain_zero, hI.entropyDist_zero]⟩
theorem F_scale {x : LeveledPartitionParty N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.scale ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.oneChain_scale pos one_pos
  have apart := hI.entropyDist_scale pos one_pos
  rw [LeveledPartitionParty.scale_one] at chain apart
  refine NormalLaw.eq_smul_of_dist ?_ ?_
  · rw [(r.mean_eq hQ h (hQ.scale hx pos)).2, (r.mean_eq hQ h hx).2, (hQ.plus hx).norm_scale pos]
  · rw [r.dist_chain hQ h (hQ.scale hx pos) hx chain, apart, (r.mean_eq hQ h hx).2]
theorem tendsto_word {I : Type*} (l : Filter I) (Q' : LeveledPartitionParty N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' LeveledPartitionParty.zero)
    (M' : I → FiniteLengthSystem.{0} ℚ) (hM' : ∀ i, (M' i).mass = 1) (F' : ∀ i, LeveledPartitionParty N → (M' i).F)
    (h0 : ∀ i, F' i LeveledPartitionParty.zero = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ), s.Valid Q' →
      Tendsto (fun i => joinDeg (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : FW ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FiniteLengthSystem.lg (M := M' i) (w.eval (leveledPartitionPartyStepAtom Q' (F' i)))) l
      (𝓝 (FiniteLengthSystem.lg (M := M) (w.eval (leveledPartitionPartyStepAtom Q' F)))) := by
  refine FW.tendsto_length_word l M' _ M _ (fun v a => ?_) w
  refine NormalLaw.tendsto_length_span_rat l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = LeveledPartitionParty.zero) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.law_singleton hQ h (le _ x.2) hx) (fun v c β hv => ?_) v a
  rw [r.joinDegree_eq_J hv fun k => le _ (c k).2]
  simpa only [joinDeg_eq] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, hv⟩

private theorem length_span_congr_top {κ₀ : Type} (x x' : κ₀ → LeveledPartitionParty N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : κ₀} (z : x a₀ = LeveledPartitionParty.zero) (z' : ∀ a, x a = LeveledPartitionParty.zero → x' a = LeveledPartitionParty.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → κ₀) (β : κ → ℝ),
      HasUnits v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (κ₀ × ℝ)) :
    FiniteLengthSystem.lg (M := M) (PP.Sub.span v fun i => (a i).elim ⊤ (stepAtom fun c => F (x' c))) =
      FiniteLengthSystem.lg (M := M) (PP.Sub.span v fun i => (a i).elim ⊤ (stepAtom fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (NormalLaw.tendsto_length_span_rat (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = LeveledPartitionParty.zero) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.law_singleton hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.joinDegree_eq_J hw fun k => hx (c k), r.joinDegree_eq_J hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem length_span_congr {κ₀ : Type} (x x' : κ₀ → LeveledPartitionParty N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = LeveledPartitionParty.zero ∧ x' a = LeveledPartitionParty.zero) (z' : ∀ a, x a = LeveledPartitionParty.zero ↔ x' a = LeveledPartitionParty.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → κ₀) (β : κ → ℝ),
      HasUnits v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → κ₀) (b : κ → ℝ) :
    FiniteLengthSystem.lg (M := M) (PP.Sub.span v fun i => (F (x' (a i))).step (b i)) =
      FiniteLengthSystem.lg (M := M) (PP.Sub.span v fun i => (F (x (a i))).step (b i)) :=
  r.length_span_congr_top hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem exists_gen : ∃ (M' : FiniteLengthSystem.{0} ℚ) (F' : LeveledPartitionParty N → M'.F), Rep Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.WordClosure (stepsOf Q F') ι = Set.univ := by
  have keeps := FiniteLengthSystem.keepsLg_genIncl (M := M) (𝒰 := stepsOf Q F)
  have lift : ∀ x, ∃ y, Q x → FiniteLengthSystem.mapFiltration₂ (M.genIncl (stepsOf Q F)) (keeps Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := FiniteLengthSystem.range_mapFiltration_genIncl.ge fun a =>
        FiniteLengthSystem.mem_cl_of_word (𝒰 := stepsOf Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.genIncl (stepsOf Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, FiniteLengthSystem.mapFiltration_step]
  refine ⟨M.gen (stepsOf Q F), F', ⟨r.mass, (FiniteLengthSystem.isometry_mapFiltration₂ _ (keeps Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, FiniteLengthSystem.mapFiltration_zero₂]
  · rw [← r.deg s hs, joinDeg_eq, joinDeg_eq, ← NormalLaw.joinDegree_mapF keeps]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← FiniteLengthSystem.cl_gen_preimage]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, keeps.injective (e.trans (step x a hx).symm)⟩⟩
theorem exists_act (gen : ∀ (ι : Type) [Fintype ι], M.WordClosure (stepsOf Q F) ι = Set.univ) :
    ∃ a : PP.Act (GG N) M.toPP,
      (∀ g ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := M) ((a.hom g).app ι S) = FiniteLengthSystem.lg S) ∧
      ∀ (g : GG N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (GG N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (leveledPartitionPartyStepAtom Q F) = stepsOf Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.exists_act (G := GG N) (leveledPartitionPartyStepAtom Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← FiniteLengthSystem.span_eq_iSup, ← FiniteLengthSystem.span_eq_iSup]
    exact (r.length_span_congr_top hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, LeveledPartitionParty.move_zero])
      (fun v c β hv => h.laws.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, hv⟩ g.2) t c).symm
  exact ⟨a.toAct, a.lg, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end Rep

end AbcFoundations
