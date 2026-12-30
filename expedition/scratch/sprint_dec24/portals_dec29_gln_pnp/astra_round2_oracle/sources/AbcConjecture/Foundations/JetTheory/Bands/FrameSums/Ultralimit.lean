module

public import AbcConjecture.Foundations.JetTheory.Bands.FrameSums.FiniteLevel

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.Top
open HCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem exists_act_germ {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteLengthSystem.{0} K} {N : FiniteLengthSystem.{0} K} (U : FiniteLengthSystem.IsUltra 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, Act (H i) (P i)) : ∃ (B : FiniteLengthSystem.Act Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.cls S) = U.cls fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.exists_act fun i => ⟨(b i).toAct, (b i).lg⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.cls_surjective S
    rw [hB, hB]
    exact U.cls_congr (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.lg (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

structure Tower (O : Obj K (FinitaryGL p)) (Q : Half O.a) where
  N : ℕ → FiniteLengthSystem.{0} K
  c : ∀ n, FiniteLengthSystem.Degen O.M (N n)
  V' : ∀ n, (N n).F
  along : ∀ n, FiniteLengthSystem.IsGrAlong (c n) (tot Q (A p n)) (V' n)
  Ω : Obj K (FinitaryGL p)
  U : FiniteLengthSystem.IsUltra (hyperfilter ℕ) N Ω.M
  equi : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.degen c).gr ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.degen c).gr ι S)
  act_low : ∀ g (x : ℕ → O.M.F), (Fil.UniformlySquareIntegrable (hyperfilter ℕ) fun n => (c n).fil (x n) ⊞₂ V' n) →
    Ω.a.fil g (U.lim fun n => (c n).fil (x n) ⊞₂ V' n) = U.lim fun n => (c n).fil (O.a.fil g (x n)) ⊞₂ V' n

variable {O : Obj K (FinitaryGL p)} {Q : Half O.a}
private theorem far {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem exists_tower (hQ : Q.Far) : Nonempty (Tower O Q) := by
  choose O' c V' along fix using fun n => exists_equivariant_grAlong (O.res (stab (A p n)).subtype) (tot Q (A p n))
    fun g => (act_tot hQ g.1 _).trans (congrArg _ (map_stab g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteLengthSystem.exists_ultra (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := exists_act_germ U _ (fun g => far (eventually_mem_stab g)) fun n => (O' n).a
  have equi : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).gr ι S) = (c n).gr ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).equi (π g n) ι S).symm.trans (congrArg (fun γ => (c n).gr ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toDegen
    V' := V'
    along := along
    Ω := ⟨Ω, ⟨B.toAct, B.lg⟩, (U.degen fun n => (c n).toDegen).mass.trans O.one⟩
    U := U
    equi := fun g ι _ S => ((hB g ι _).trans (U.cls_congr ((equi g).mono fun n hn => hn ι S))).symm
    act_low := fun g x hx => ?_ }⟩
  refine (U.act_lim (b := B) (fun n => (O' n).a.lg (π g n)) (hB g Unit) hx).trans ?_
  refine (U.toRkLat Unit).lim_congr ((equi g).mono fun n hn => ?_)
  rw [FiniteLengthSystem.mapFiltration_box]
  exact congrArg₂ _ (Fil.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace Tower
variable (T : Tower O Q)
def d : EDegen O.a T.Ω.a := ⟨T.U.degen T.c, T.equi⟩
def low (φ : Form p) (n : ℕ) : (T.N n).F := (T.c n).fil (tot Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : Form p) : T.Ω.M.F := T.U.lim (T.low φ)

theorem d_fil (x : O.M.F) : T.d.fil x = T.U.lim fun n => (T.c n).fil x := T.U.degen_fil T.c x
private theorem inner_ultralimit_eq_zero {x y : ∀ n, (T.N n).F} (hx : Fil.UniformlySquareIntegrable (hyperfilter ℕ) x) (hy : Fil.UniformlySquareIntegrable (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, ip (x n) (y n) = 0) : ip (T.U.lim x) (T.U.lim y) = 0 :=
  tendsto_nhds_unique ((T.U.toRkLat Unit).tendsto_inner_lim hx hy) (tendsto_const_nhds.congr' (far (h.mono fun _ => .symm)))

variable (hQ : Q.Far) {u v : Vec p} {φ ψ : Form p}
include hQ
theorem opp_low (h : φ u ≠ 0) : ∀ᶠ n in atTop, Fil.Opp ((T.c n).fil (Q.F u)) (T.low φ n) :=
  (eventually_mem_A u).mono fun n hn => Top.opp_low hQ (T.along n) hn h
theorem ui_hyperfilter_low (h : φ ≠ 0) : Fil.UniformlySquareIntegrable (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .of_const_law (far ((T.opp_low hQ hu).mono fun n hn => by rw [hn.law, degen_law]))
theorem opp (h : φ u ≠ 0) : Fil.Opp (T.d.fil (Q.F u)) (T.H φ) := by
  have ui := T.ui_hyperfilter_low hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [Fil.Opp, d_fil, H, ← ((T.U.toRkLat Unit).lim_box (FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil T.c _) ui).2,
    (T.U.toRkLat Unit).lim_congr (y := fun _ => Fil.const 0) (far (T.opp_low hQ h)),
    ((T.U.toRkLat Unit).lim_const 0).2, Fil.zero_def]
theorem orth_F (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    ip (T.d.fil (Q.F u)) (T.d.fil (Q.F v)) = 0 ∧ ip (T.d.fil (Q.F u)) (T.H ψ) = 0 := by
  have level := ((eventually_mem_A u).and (eventually_mem_A v)).mono fun n hn =>
    Top.orth_F hQ (T.along n) hn.1 hn.2 u0 h₀ h₁
  rw [d_fil, d_fil]
  exact ⟨T.inner_ultralimit_eq_zero (FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil T.c _) (FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil T.c _) (level.mono fun _ => And.left),
    T.inner_ultralimit_eq_zero (FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil T.c _) (T.ui_hyperfilter_low hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem orth_H (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : ip (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.lim fun n => (T.c n).fil (tot Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((eventually_mem_A u).and (eventually_mem_A v)).mono fun n hn =>
    Top.orth_H hQ (T.along n) hn.1 hn.2 hφ h₀ h₁
  have ui := T.ui_hyperfilter_low hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have ui' := T.ui_hyperfilter_low hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.inner_ultralimit_eq_zero ui ui' (level.mono fun _ => And.left), ((T.U.toRkLat Unit).lim_box ui ui').2.symm.trans
    ((T.U.toRkLat Unit).lim_congr (far (level.mono fun _ => And.right)))⟩
theorem act_H (g : FinitaryGL p) (h : φ ≠ 0) : T.Ω.a.fil g (T.H φ) = T.H (coact g φ) := by
  refine (T.act_low g _ (T.ui_hyperfilter_low hQ h)).trans ((T.U.toRkLat Unit).lim_congr (far ?_))
  filter_upwards [eventually_mem_stab g] with n hn
  rw [act_tot hQ, map_inf_ker hn, low]
theorem d_box (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.fil (Q.F u ⊞₂ Q.F v) = T.d.fil (Q.F u) ⊞₂ T.d.fil (Q.F v) :=
  degen_box _ ((T.orth_F hQ u0 h₀ h₁).1.trans_le (inner_F_F_nonneg Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem isMember : IsMember T.Ω.a (fun v => T.d.fil (Q.F v)) T.H where
  F_g g v hv := by rw [← T.d.fil_act, Q.F_g g v hv]
  H_g g φ hφ := T.act_H hQ g hφ.1
  F_smul c v hc := by rw [Q.F_smul c v hc]
  H_smul c φ hc := congrArg T.U.lim (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (degen_mean _ _).trans Q.mean
  opp := T.opp hQ (by simp)
  inner_F_F_eq_zero := (T.orth_F hQ (ψ := eStar p 1) (e_ne_zero 0) (by simp) (by simp)).1
  inner_F_H_eq_zero := (T.orth_F hQ (v := e p 1) (e_ne_zero 0) (by simp) (by simp)).2
  inner_H_H_eq_zero := (T.orth_H hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  flatF := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (eStar p 0) h
    rw [← T.d_box hQ (ψ := eStar p 1 - eStar p 0) ne (by simp) (by simp),
      ← T.d_box hQ (ψ := eStar p 1) (e_ne_zero 0) (by simp) (by simp), Q.flatF]
  flatH := by
    rw [(T.orth_H hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.orth_H hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.lim (funext fun n => congrArg (fun B => (T.c n).fil (tot Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem keeps {n n' : O.M.F} (ho : Fil.Opp n n') (hk : ∀ i, Fil.Keeps n n' (Q.F (e p i))) :
    Fil.Opp (T.d.fil n) (T.d.fil n') ∧ ∀ i, Fil.Keeps (T.d.fil n) (T.d.fil n') (T.H (eStar p i)) := by
  have level := fun i m => keeps_low (T.along m) ho (keeps_tot hQ ho hk _)
    (coord_inf_ker (p := p) (Finset.range m) i ▸ keeps_tot hQ ho hk _)
  have opp : Fil.Opp (T.d.fil n) (T.d.fil n') := T.U.opp_degen T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨opp, fun i => (opp.keeps_iff _).2 ?_⟩
  have ui := T.ui_hyperfilter_low hQ (finForm_eStar i).1
  have lim := ((T.U.toRkLat Unit).tendsto_inner_lim ui (FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil T.c n)).add
    ((T.U.toRkLat Unit).tendsto_inner_lim ui (FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil T.c n'))
  rw [d_fil, d_fil]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.keeps_iff _).1 (level i m).2).symm)
end Tower

theorem exists_member (O : Obj K (FinitaryGL p)) (Q : Half O.a) (hQ : Q.Far) :
    ∃ (O' : Obj K (FinitaryGL p)) (d : EDegen O.a O'.a) (P : Member O'.a), (∀ v ≠ 0, P.F v = d.fil (Q.F v)) ∧
      ∀ G : Member O.a, Q.KeptBy G → ∃ G' : Member O'.a, d.Carries G G' ∧ Member.Compat G' P := by
  obtain ⟨T⟩ := exists_tower hQ
  refine ⟨T.Ω, T.d, (T.isMember hQ).member, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨opp, kept⟩ := T.keeps hQ G.opp (keeps_e hG)
  have kept' := fun i => (degen_keeps T.d.toDegen opp (keeps_e hG i)).1
  exact ⟨G.map T.d opp, Member.carries_map T.d opp, Member.Compat.symm ⟨kept' 0, kept 0, kept' 1, kept 1⟩⟩

end AbcFoundations.JetTheory.Top
