module

public import AbcConjecture.Foundations.JetTheory.BandMoments.Rotation
public import AbcConjecture.Foundations.Preliminaries.Filtrations.FlatLaws
public import AbcConjecture.Foundations.Preliminaries.Probability.Moments
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Unif
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → Γ}

theorem Unif.one (hE : Unif fun ω α => E α ω) (α : σ) : Unif (E α) := (unif_pi_iff.1 hE).1 α

theorem Unif.reindex [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : Unif fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : Unif fun ω t => E (i t) ω :=
  hE.comp (balanced_hom (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem Unif.indep_of_ne (hE : Unif fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : Unif (pair (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (balanced_equiv (Equiv.funSplitAt a Γ))
  (unif_pair_iff.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem exists_unif_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → NameSampleSpace → ZMod p, Unif fun ω α => E α ω :=
  ⟨_, unif_coord (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem Unif.exists_conj {E' : σ → NameSampleSpace → Γ} (hE : Unif fun ω α => E α ω) (hE' : Unif fun ω α => E' α ω) :
    ∃ g : Ren, ∀ α, JetTheory.variableMap₂ g (E α) = E' α :=
  (conj' hE.1 hE'.1 fun c => (hE.2 c).trans (hE'.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end Unif

theorem rep_finsetBox {L : Type} [RkLat L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Fil.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → Fil L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (finsetBoxSum s x) := by
  simp only [← Finset.sum_map_toList, finsetBoxSum]
  induction s.toList with
  | nil => exact Φ.zero
  | cons a l ih => exact Φ.add (h a) ih

section MapF
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
  (hφ : ∀ S : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit S) = FiniteLengthSystem.lg S)

theorem mapFiltration_finsetBox {σ : Type} (s : Finset σ) (x : σ → M.F) :
    FiniteLengthSystem.mapFiltration₂ φ hφ (finsetBoxSum s x) = finsetBoxSum s fun α => FiniteLengthSystem.mapFiltration₂ φ hφ (x α) := by
  simp only [finsetBoxSum]
  induction s.toList with
  | nil => exact FiniteLengthSystem.mapFiltration_zero₂ φ hφ
  | cons a l ih => exact (FiniteLengthSystem.mapFiltration_box φ hφ _ _).trans (congrArg _ ih)

theorem law_mapFiltration₂ (x : M.F) : (FiniteLengthSystem.mapFiltration₂ φ hφ x).law = x.law := Fil.law_mapVal _ _ _ x

theorem sqOn_mapFiltration (x y : M.F) (a : ℝ) : Fil.sqOn (FiniteLengthSystem.mapFiltration₂ φ hφ x) (FiniteLengthSystem.mapFiltration₂ φ hφ y) a = Fil.sqOn x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (Fil.law2_mapVal _ _ _ (fun A B => φ.app_inf A B) x y)

theorem comm_mapFiltration {J : Type} {x x' : J → M.F} (h : Fil.Comm x x') :
    Fil.Comm (fun j => FiniteLengthSystem.mapFiltration₂ φ hφ (x j)) fun j => FiniteLengthSystem.mapFiltration₂ φ hφ (x' j) :=
  ⟨fun j => (FiniteLengthSystem.mapFiltration_opp_iff φ hφ).2 (h.opp j), fun i j =>
    ⟨FiniteLengthSystem.mapFiltration_keeps φ hφ (h.opp i) (h.keeps i j).1, FiniteLengthSystem.mapFiltration_keeps φ hφ (h.opp i) (h.keeps i j).2⟩⟩
end MapF

section Model
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ : Type}

theorem sqOn_g (g : Ren) (x y : W.M.F) (a : ℝ) : Fil.sqOn (g • x) (g • y) a = Fil.sqOn x y a :=
  sqOn_mapFiltration (W.act.hom g) (W.act_length g Unit) x y a

theorem Fix.ind_inf_sup {Z : NameSampleSpace → Γ} {y z : W.M.F} (hy : Fix Z y) (hz : Fix Z z) (a b : ℝ) :
    Fix Z (Fil.ind (y.step a ⊓ z.step b) : W.M.F) ∧ Fix Z (Fil.ind (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : Ren) (S : W.M.Sub Unit), g • (Fil.ind S : W.M.F) = Fil.ind ((W.act.hom g).app Unit S) :=
    fun g S => Fil.mapVal_ind _ (W.act_length g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, PP.Hom.app_inf, ← W.mv_step, ← W.mv_step, ← W.smul_def, ← W.smul_def, hy g hg, hz g hg]
  · rw [ind, PP.Hom.app_sup, ← W.mv_step, ← W.mv_step, ← W.smul_def, ← W.smul_def, hy g hg, hz g hg]

theorem val_step_inf_eq_mul [W.IsDense] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (h : Indep E Z) {y : W.M.F} (hy : Fix Z y) (a b : ℝ) :
    val ((FZ W E).step a ⊓ y.step b) = val ((FZ W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.exists_blk
  have on : Var.IsVariableOn (Setoid.ker (variableMap₂ B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change fine B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := ind (U := (B.g⁻¹ • FZ W E).step a)
    ⟨_, a, plus_F (h.1.variableMap₅ _), LeveledPartitionParty.isOn_F on, by rw [smul_varFiltration _ h.1]; rfl⟩ (hy.off hB' b)
  rw [PP.Sub.pow_unit, W.smul_def, W.smul_def, W.mv_step, W.mv_step, ← PP.Hom.app_inf, W.act_length, W.act_length,
    W.act_length] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] (D : Digits W)
namespace Digits
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod p} {e : NameSampleSpace → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem m_finite : IsFiniteMeasure D.m := D.m_mass.1
theorem m_supp : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.m_mass.2.1

theorem congr_on (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') (he : Unif e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.band γ e = D.band γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.m_supp) h)

theorem band_comp_rotation_of_even_pow (hγ : IsBoundedBorelProfile p γ) (he : Unif e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.band (γ ∘ rot p √q) e = D.band γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.congr_on (hγ.rot (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (rot_pow n hμ)

theorem dist_sq (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') (he : Unif e) :
    dist (D.band γ e) (D.band γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.m_finite
  have h := hγ.memLp D.m_supp
  have h' := hγ'.memLp D.m_supp
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, D.inner_band_eq_integral hγ hγ he, D.inner_band_eq_integral hγ' hγ' he, D.inner_band_eq_integral hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def bandBoxSum (γ : σ → ℝ → ℝ≥0) (E : σ → NameSampleSpace → ZMod p) : W.M.F := finsetBoxSum Finset.univ fun α => D.band (γ α) (E α)

omit [W.IsDense] in
theorem fix_band_of_unif (hγ : IsBoundedBorelProfile p γ) (hE : Unif fun ω α => E α ω) (α : σ) :
    Fix (fun ω α => E α ω) (D.band γ (E α)) :=
  ((D.eqv γ hγ).fix (hE.one α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem fix_bandSum {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedBorelProfile p (γ α)) (hE : Unif fun ω α => E α ω) :
    Fix (fun ω α => E α ω) (D.bandBoxSum γ E) := (cone_fix _).1.finsetBoxSum₂ fun α _ => D.fix_band_of_unif (hγ α) hE α

omit [W.IsDense] in
theorem smul_bandSum (g : Ren) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedBorelProfile p (γ α)) (hE : Unif fun ω α => E α ω) :
    g • D.bandBoxSum γ E = D.bandBoxSum γ fun α => variableMap₂ g (E α) := by
  simp only [bandBoxSum, renaming_smul_finsetBoxSum, fun α => D.eqv _ (hγ α) g _ (hE.one α)]

theorem inner_band_eq_zero_of_fix (hγ : IsBoundedBorelProfile p γ) (hE : Unif fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : Fix (fun ω t => E (i t) ω) y) : ip (D.band γ (E a)) y = 0 :=
  N_var (hE.indep_of_ne hi) ((D.isNormalPoint₂ hγ).inN _ (hE.one a)) ((D.eqv γ hγ).fix (hE.one a)) hy

theorem exists_flat (hE : Unif fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, IsBoundedBorelProfile p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Fil.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.band (γ j) (E (a j))) := by
  obtain ⟨E', hE'⟩ := exists_unif_family p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.power (fun _ => 1) (fun _ => one_pos) hE hE'
  have all := comm_mapFiltration φ hφ comm
  have sub : Fil.Comm (fun j => FiniteLengthSystem.mapFiltration₂ φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => FiniteLengthSystem.mapFiltration₂ φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.opp _, fun _ _ => all.keeps _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.exists_flat
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Fil.Flat (W.M.Sub Unit) ν}

theorem integral_mul_eq_zero (hγ : IsBoundedBorelProfile p γ) (he : Unif e) {Δ : Type} {Z : NameSampleSpace → Δ} (hZ : Loc Z) {y z : W.M.F}
    (fy : Fix Z y) (fz : Fix Z z) (oy : ip (D.band γ e) y = 0) (oz : ip (D.band γ e) z = 0) {f g h : Ω → ℝ}
    (rx : Φ.Rep f (D.band γ e)) (ry : Φ.Rep g y) (rz : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, Fix Z u → 0 ≤ ip u (D.band γ e) := fun u hu =>
    (inner_nonneg_of_le_self (D.isNormalPoint₂ hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.inPlus hZ)).trans_eq (coneInner_comm _ _)
  have steps : ∀ u : W.M.F, Fix Z u → ip (D.band γ e) u = 0 → ∀ a, ip (Fil.ind (u.step a)) (D.band γ e) = 0 :=
    fun u hu h0 => Fil.inner_indicator_step_eq_zero ((D.isNormalPoint₂ hγ).inN e he).mean
      (fun a => by simpa using pos _ (hu.ind_inf_sup hu a a).1) ((coneInner_comm _ _).trans h0)
  exact Fil.Flat.integral_mul_eq_zero rx ry rz (fun a b => pos _ (fy.ind_inf_sup fz a b).1)
    (fun a b => pos _ (fy.ind_inf_sup fz a b).2) (steps y fy oy) (steps z fz oz) hF int

theorem sqOn_box (hγ : IsBoundedBorelProfile p γ) (he : Unif e) {Δ : Type} {Z : NameSampleSpace → Δ} (hZ : Loc Z) {y z : W.M.F}
    (fy : Fix Z y) (fz : Fix Z z) (oy : ip (D.band γ e) y = 0) (oz : ip (D.band γ e) z = 0) {f g h : Ω → ℝ}
    (rx : Φ.Rep f (D.band γ e)) (ry : Φ.Rep g y) (rz : Φ.Rep h z) (a : ℝ) :
    Fil.sqOn (D.band γ e ⊞₂ y) z a = Fil.sqOn (D.band γ e) z a + Fil.sqOn y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.meas rz measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.integral_mul_eq_zero hγ he hZ fy fz oy oz rx ry rz
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp rx).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact Fil.Flat.sqOn_box rx ry rz a ((integral_indicator hA).symm.trans this)

theorem integrable_pow (hγ : IsBoundedBorelProfile p γ) (he : Unif e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.band γ e).law := by
  obtain ⟨ϱ, hϱ⟩ := hγ.exists_le
  have hc : IsBoundedBorelProfile p ((fun _ => ϱ) - γ) := (IsBoundedBorelProfile.const ϱ).sub hγ.1
  have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
  have total : D.band γ e ⊞₂ D.band ((fun _ => ϱ) - γ) e = ϱ • FZ W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.congr_on (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (hϱ μ hμ)]
  have prob : ∀ x : W.M.F, IsProbabilityMeasure x.law := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Fil.law_univ x).trans W.mass)⟩
  have := prob (D.band γ e)
  have := prob (ϱ • FZ W e)
  have fix := (D.eqv γ hγ).fix he
  refine integrable_pow_of_stopLoss (μ' := (ϱ • FZ W e).law) ((Fil.memLp_law _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ Fil.convex_order (fun a => ?_) c) n
  · rw [Fil.law_smul, law_varFiltration he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.isNormalPoint₂ hγ).inN e he).mean.trans ((inInvariantPolarCone_variableFiltration he.1).smul ϱ).mean.symm
  · rw [coneInner_comm]
    simpa using inner_nonneg_of_le_self (D.isNormalPoint₂ hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.ind_inf_sup fix a a).1.inPlus he.1)

omit [IsFiniteMeasure ν] in
theorem allMom (hγ : IsBoundedBorelProfile p γ) (he : Unif e) {f : Ω → ℝ} (rx : Φ.Rep f (D.band γ e)) : HasAllMoments ν f :=
  ⟨Φ.meas rx, fun n => (Fil.Flat.integrable_law rx (by fun_prop)).1 (D.integrable_pow hγ he n)⟩
end Digits

end AbcFoundations.JetTheory
