import PCurvature.Hull.Unit.World.Matrices

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open Maass Maass.HardSubspace₂ GaussianFoundations Maass.First
variable (K : Type) [Field K] [NumberField K]

structure Heights (L : Lin) [Ranked L] [Degrees L] extends PrimeDivisors L (Spot K), Kernels K (AddMonoid.End L.M) where
  act_morphism {I k D} : Good I k → Small (fun n => .of (k n)) D → IsMorphism (act k) (Finsupp.linearCombination ℝ div D)

variable {K} in
structure Heights.Const {L : Lin} [Ranked L] [Degrees L] (H : Heights K L) {ι : Type} [Finite ι] (X : L.Sub ι) : Prop where
  bdl : Bdl X
  ht_eq : ht X = 0
  keeps {I k} : Good I k → ∀ x ∈ X, (fun i => H.act k (x i)) ∈ X

def FirstFlag {ι : Type} [Fintype ι] (T : Letters ι) (D : ℝ) : Prop :=
  ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L) (y : GaussianFoundations.Flag (L.Sub ι)), (∀ t, H.Const (y t)) ∧ IsFar T D y

class HasViews : Prop where
  out (K ι : Type) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : Letters ι) (D : ℝ) : T.Spans → 0 < D →
    (∀ (A P : Type) [Ring A] [Fintype P] (Φ : GaussianFoundations.Cost.Coeffs K A) (v : P → AbsoluteValue K ℝ), Φ.Covers v → Nonempty (Volumes Φ T v D)) →
    FirstFlag K T D

end

section
open Maass Maass.HardSubspace₂
namespace View
open Maass.HardSubspace₂.View GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit Maass.First NumberField IsDedekindDomain Filter Lin.Sub
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (s : Type) [Fintype s] [DecidableEq s] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (T : Letters ι) (D B : ℝ)

structure Stage where
  L : Lin
  [ranked : Ranked L]
  pre : PreDegrees (finsuppDivisors K) L
  degree (E : Spot K →₀ ℝ) : E.support.eraseNone ⊆ S → pre.degree (divisor E) = (finsuppDivisors K).degree (divisor E)
  op : Cube.Adm s S →+* AddMonoid.End L.M
  wide (a : Cube.Adm s S) : ∃ G, IsGraph (op a) G ∧ pre.Def G ∧
    ∀ E, Small a.1 E → pre.ht G ≤ pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) G
  y : GaussianFoundations.Flag (L.Sub ι)
  top : y (-B) = ⊤
  bot : y B = ⊥
  obeys : Obeys T y
  far : D ≤ displacement y unimodular_swap ^ 2
  keeps (a t) : ∀ x ∈ y t, (fun i => op a (x i)) ∈ y t
  neutral (t) : neutral pre (y t)

attribute [instance] Stage.ranked

variable {s S T D B}

theorem Fibre.stage [DecidableEq ι] (F : Fibre (coeffs s S) T (places S) D B) (hD : 0 ≤ D) : Nonempty (Stage s S T D B) := by
  obtain ⟨p, deg, const, graph⟩ := F.lengths.exists_pre F.top_mem (𝒟 := finsuppDivisors K) (fun q => (part S q).comp (finsuppDivisors K).group.subtype) (by
    rintro (_ | _) E E'; exacts [mul_min_of_nonneg _ _ (by positivity), rfl])
  refine ⟨{ L := F.L, pre := p, y := F.y.map (turning (Cube.Adm s S) ι), top := by simp [F.top], bot := by simp [F.bot]
            far := by linarith [F.far]
            degree E h := (deg _).trans ((sum_part S h).trans (degree_divisor E).symm)
            op := (Module.toAddMonoidEnd _ _).comp (Matrix.scalar ι)
            wide a := (graph (Matrix.scalar ι a)).imp fun G h => ⟨h.1, h.2.1, fun E l => h.2.2 _ fun q => Subring.subset_closure ⟨_, _, fun i j => ?_, rfl⟩⟩
            obeys q h t _ := letter_mem_turn (F.obeys q h t)
            keeps a t _ := scalar_mem_turn (F.keeps a t)
            neutral t := class_image _ (Class.pow _ ?_) fun i k => (graph _).imp fun G h => ⟨h.1, h.2.1, ?_⟩ }⟩
  · obtain ⟨j, e⟩ := F.step_mem t; exact e ▸ (const j).imp_right le_of_eq
  · refine (h.2.2 0 fun q => Subring.subset_closure ⟨_, _, fun i j => ?_, rfl⟩).trans_eq (by rw [Sum.elim_lam_const_lam_const, p.vol_zero])
    rw [map_zero, exchange, Matrix.of_apply, Matrix.single_apply]; split; exacts [CubeVolumes.small_one le_rfl, Volume.small_nil]
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]; split; exacts [small_part l q, Volume.small_nil]

namespace Stage
open Maass.HardSubspace₂.View.Stage
variable (W : Stage s S T D B)

theorem op_congr {a b : Cube.Adm s S} (h : ∀ᶠ n in AnyUnit.𝒰, a.1 n = b.1 n) : W.op a = W.op b := by
  suffices W.op (a - b) = 0 by rwa [map_sub, sub_eq_zero] at this
  obtain ⟨G, e, b, d⟩ := W.wide (a - b)
  have d := d (.single none (-1)) fun v c _ => h.mono fun n e i j => by simp [e, Real.exp_nonneg]
  have l := ((W.degree (.single none (-1)) (by simp)).trans (degree_divisor _)).trans_lt (c := 0) (by simp [-Finsupp.single_neg])
  generalize divisor (K := K) (.single none (-1)) = E at d l
  have := (sub_nonneg.2 d).trans (W.pre.exact (f := .snd) (E := fun _ => 0 + E) (by simp +contextual [Mat.Integral]) b)
  have n := W.pre.ht_nonneg (X := G ⊓ ker .snd) (by in_class)
  have k : G ⊓ ker .snd = (G.comap .inl).prod ⊥ := by ext; simp +contextual [e _, funext_iff, Unique.forall_iff]
  rw [k] at this n
  rw [W.pre.vol_prod _ _ (by in_class) (by in_class), W.pre.vol_add _ _ (by in_class), W.pre.vol_zero, W.pre.vol_zero, W.pre.vol_bot] at this
  have z : G.map .snd = ⊥ := rk_eq_zero.1 (le_antisymm (by nlinarith [W.pre.ht_nonneg (X := G.map .snd) (by in_class)]) (rk_nonneg _))
  refine DFunLike.ext _ _ fun x => ?_
  simpa using congrFun (mem_bot.1 (z.le (mem_map.2 ⟨Sum.elim (fun _ => x) fun _ => W.op _ x, (e _).2 rfl, rfl⟩))) ()

end Stage
end View
end

section
open Maass Maass.HardSubspace₂
namespace View
open Maass.HardSubspace₂.View GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit Maass.First NumberField IsDedekindDomain Filter Topology Lin.Sub
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {letters : Letters ι} {D B : ℝ} {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {T : I → Finset Site} {S : I → Finset (HeightOneSpectrum (𝓞 K))} (W : ∀ i, Stage (T i) (S i) letters D B)
  (hT : ∀ J, ∀ᶠ i in 𝒰, J ⊆ T i) (hS : Tendsto S 𝒰 atTop)

omit [Unbounded (𝒰 : Filter I)] in
include hT hS in
theorem exists_kernels {L : Lin} [Ranked L] {Q : Families fun i => (W i).L} (Λ : UltraOn 𝒰 Q L) (P : AddMonoid.End L.M → (Spot K →₀ ℝ) → Prop)
    (h : ∀ (a : ∀ i, Cube.Adm (T i) (S i)) E₀, (∀ᶠ i in 𝒰, Small (a i).1 E₀) →
      ∃ b, HasOperatorLimit Λ (fun i => (W i).op (a i)) b ∧ ∀ E, (∀ᶠ i in 𝒰, Small (a i).1 E) → P b E) :
    ∃ ρ : Kernels K (AddMonoid.End L.M), ∀ {J k}, Good J k →
      (∃ a : ∀ i, Cube.Adm (T i) (S i), HasOperatorLimit Λ (fun i => (W i).op (a i)) (ρ.act k)) ∧ ∀ E, Small (fun n => .of (k n)) E → P (ρ.act k) E := by
  have (k : Kernel K) : ∃ (a : ∀ i, Cube.Adm (T i) (S i)) (b : _), ∀ {J}, Good J k → (∀ᶠ i in 𝒰, ∀ᶠ n in AnyUnit.𝒰, (a i).1 n = k.res (T i) n) ∧
      HasOperatorLimit Λ (fun i => (W i).op (a i)) b ∧ ∀ E, Small (fun n => .of (k n)) E → P b E := by
    by_cases! g : ∃ J, Good J k; swap; exact ⟨1, 1, fun h => (g _ h).elim⟩
    obtain ⟨J, g⟩ := g
    have ne i : Nonempty (Cube.Adm (T i) (S i)) := ⟨1⟩
    obtain ⟨a, e⟩ := (skolem (P := fun i (c : Cube.Adm (T i) (S i)) => ∀ᶠ n in AnyUnit.𝒰, c.1 n = k.res (T i) n)).1
      ((hS.eventually g.eventually).mono fun i h => h (T i))
    have s E (h : Small (fun n => .of (k n)) E) : ∀ᶠ i in 𝒰, Small (a i).1 E := e.mono fun i e => (Among.of_eq e).small ((among_res k _).small h)
    obtain ⟨b, t, p⟩ := h a _ (s _ (exists_small g.adm).choose_spec)
    exact ⟨a, b, fun _ => ⟨e, t, fun E h => p E (s E h)⟩⟩
  choose a b e t p using this
  have one : Good (K := K) ∅ fun _ => .index 1 := .index (by simp)
  refine ⟨⟨b, (t _ one).eq_one ?_, fun x y h => (t _ x).mul (t _ y) .one ?_, fun x y => (t _ (x.add y)).add (t _ x) (t _ y) ?_,
    fun {J _ _} x y => (t _ (x.comp y)).mul (t _ x) (t _ y) ?_⟩, fun g => ⟨⟨_, t _ g⟩, p _ g⟩⟩
  · refine (e _ one).mono fun i e => ((W i).op_congr (e.mono fun n e => e.trans ?_)).trans (map_one _)
    ext u v; simp only [Kernel.res, Ker.res, Ker.index, Matrix.of_apply, Subring.coe_one, Pi.one_apply, Matrix.one_apply]; congr 1
    exact propext ⟨fun e => funext fun s => by simpa [Function.updateFinset] using congrFun e s, by rintro rfl; rfl⟩
  · filter_upwards [e _ x, e _ y] with i e f
    refine (W i).op_congr ?_; filter_upwards [e, f, h] with n e f h; simp [e, f, Kernel.res, h]
  · filter_upwards [e _ x, e _ y, e _ (x.add y)] with i e f g
    rw [← map_add]; refine (W i).op_congr ?_; filter_upwards [e, f, g] with n e f g
    rw [Subring.coe_add, Pi.add_apply, e, f, g]; rfl
  · filter_upwards [e _ x, e _ y, e _ (x.comp y), hT J] with i e f g l
    rw [← map_mul]; refine (W i).op_congr ?_; filter_upwards [e, f, g] with n e f g
    rw [Subring.coe_mul, Pi.mul_apply, e, f, g]; exact ((x.loc n).mono l).res_comp _

include W hT hS in
theorem firstFlag : FirstFlag K letters D := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 (tame 𝒰 fun i => (W i).pre)
  have cpl := Λ.complete closed_tame
  have hp E : ∀ᶠ i in 𝒰, (W i).pre.degree E = (finsuppDivisors K).degree E := by
    obtain ⟨E, rfl⟩ := divisor.surjective E; exact (hS.eventually_ge_atTop _).mono fun i => (W i).degree E
  let dg := degrees Λ hp
  obtain ⟨ρ, tk⟩ := exists_kernels W hT hS Λ (fun b E => IsMorphism b (divisor E)) fun a E₀ h => by
    choose G gr d le using fun i => (W i).wide (a i)
    have le E (h : ∀ᶠ i in 𝒰, Small (a i).1 E) := h.mono fun i => le i E
    obtain ⟨B, hB⟩ := exists_lipschitz hp (Sum.elim (fun _ : Unit => 0) fun _ : Unit => divisor E₀)
    have t : tame 𝒰 (fun i => (W i).pre) G := Tame.of_le (C := |B| * 2) d <| (hB.and (le _ h)).mono fun i h => by
      have := h.1 _ ⊥ (d i) (by simp)
      rw [PreDegrees.vol_bot, dist_zero_right, dist_comm, dist_of_le bot_le, rk_bot, sub_zero] at this
      exact h.2.trans <| (le_abs_self _).trans <| this.trans <| mul_le_mul (le_abs_self B) (by simpa using rk_le_card (G i)) (rk_nonneg _) (abs_nonneg _)
    obtain ⟨b, hb⟩ := InfiniteSiteLimit.exists_graph (Λ := Λ) t gr
    refine ⟨b, ⟨G, t, gr, hb⟩, fun E h => ?_⟩
    have := HtLe.of_tendsto (Λ := Λ) t (le E h) (tendsto_volume Λ hp _ t)
    exact ⟨_, hb, ⟨_, this⟩, sub_nonneg.2 this.le⟩
  have q t : tame 𝒰 (fun i => (W i).pre) fun i => (W i).y t := Tame.of_le (fun i => ((W i).neutral t).1) (.of_forall fun i => ((W i).neutral t).2)
  obtain ⟨y, lim, far⟩ := exists_isFar Λ q (fun i => (W i).top) (fun i => (W i).bot) (fun i => (W i).obeys) fun i => (W i).far
  have mor {J k E} (g : Good J k) (h : Small (fun n => .of (k n)) E) :
      IsMorphism (ρ.act k) (Finsupp.linearCombination ℝ (fun p => divisor (K := K) (.single p 1)) E) := by
    have e : Finsupp.linearCombination ℝ (fun p => divisor (.single p 1)) = (divisor (K := K)).toLinearMap :=
      Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
    exact (congrArg (IsMorphism (ρ.act k)) (DFunLike.congr_fun e E)).mpr ((tk g).2 E h)
  refine ⟨L, _, cpl, dg, {
    toKernels := ρ, act_morphism := mor
    div p := divisor (.single p 1)
    div_nonneg p := (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single p (1 : ℝ))
    divisorDegree_div p := (degree_divisor _).trans (by simp)
    div_inf {p p'} h := Subtype.ext <| funext fun r : Spot K => show min (Finsupp.single p (1 : ℝ) r) (Finsupp.single p' 1 r) = 0 by classical grind }, y, fun t => ?_, far⟩
  have zero t : HtLe Λ (Λ.lim fun i => (W i).y t) 0 := .of_tendsto (q t) (.of_forall fun i => ((W i).neutral t).2) tendsto_const_nhds
  have := (Degrees.closed (L := L) 0).mem_of_tendsto (lim t) (.of_forall fun t => ⟨⟨_, zero t⟩, (zero t).le⟩)
  refine ⟨this.1, this.2.antisymm (Degrees.ht_nonneg this.1), fun g => ?_⟩
  obtain ⟨a, h⟩ := (tk g).1
  exact keeps_limit Λ q h (lim t) fun i => (W i).keeps _

instance : HasViews := ⟨fun K ι _ _ _ _ _ T D spans pos vol => by
  classical
  obtain ⟨B, one, w⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    show ∀ᶠ B : ℝ in atTop, ∃ l : ℕ, l ≤ B ∧ T.Word (.single i j 1) l from
      let ⟨l, w⟩ := spans i j; (eventually_ge_atTop _).mono fun _ h => ⟨l, h, w⟩)).exists
  let I := Finset Site × Finset (HeightOneSpectrum (𝓞 K))
  have h (i : I) : Nonempty (Stage i.1 i.2 T D (B + 1)) := by
    obtain ⟨G⟩ := vol _ _ (coeffs i.1 i.2) _ (covers i.2)
    exact Fibre.stage (Given.fibre ⟨G, spans⟩ (covers i.2) one w).some pos.le
  have : Unbounded (atTop ×ˢ atTop : Filter I) := ⟨_, tendsto_card_atTop_atTop.comp tendsto_fst⟩
  exact firstFlag (𝒰 := .of (atTop ×ˢ atTop : Filter I)) (T := Prod.fst) (S := Prod.snd) (fun i => (h i).some)
    (fun J => Ultrafilter.of_le _ (tendsto_fst.eventually_ge_atTop J)) (tendsto_snd.mono_left (Ultrafilter.of_le _))⟩

end View
end

end PCurvatureTheory.Hull.AnyWorld
