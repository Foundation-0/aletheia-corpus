import PCurvature.Hull.Unit.World.View

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
variable [AnyUnit]

section
open Maass Maass.HardSubspace₂ GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {L : Lin} [Ranked L] [Degrees L]

structure Copies (H : Heights K L) (T : Letters ι) (D : ℝ) where
  z : Site → GaussianFoundations.Flag (L.Sub ι)
  const (s t) : H.Const (z s t)
  bounded : ∃ B, ∀ s, z s (-B) = ⊤ ∧ z s B = ⊥
  obeys (s) : Obeys T (z s)
  mean (s) : (z s).mean = 0
  norm (s) : D * Fintype.card ι ≤ ‖z s‖ ^ 2
  semistable (s) (Y : L.Sub Unit) : (z s).meanOn (.inter fun i => Y.comap (.pull fun _ => i)) ≤ 0
  orthogonal {s s'} (t) : s ≠ s' → ((z s).map (repeats ι)).meanOn ((z s' t).left ι) = 0
  θ : finitary →* AddMonoid.End L.M
  θ_morphism (σ) : IsMorphism (θ σ) 0
  θ_act (σ) {I k} : Good I k → Commute (θ σ) (H.act k)
  θ_z (σ s t) : ∀ x ∈ z s t, (fun i => θ σ (x i)) ∈ z (σ.1 s) t

class HasOrthogonal : Prop where
  out (K ι : Type) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : Letters ι) (D : ℝ) : T.Spans → 0 < D →
    (∀ N > 0, FirstFlag K (T.power N) (D * N)) →
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L), Nonempty (Copies H T (D / 100))

end

section
open Maass Maass.HardSubspace₂ GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First Lin.Sub
variable {K : Type} [Field K] [NumberField K] {L : Lin} [Ranked L] {ι : Type} [Finite ι] {a : AddMonoid.End L.M}
variable [Degrees L]
namespace Heights
open Maass.HardSubspace₂.Heights
variable (H : Heights K L) {X : L.Sub ι}

theorem Const.neutral {H : Heights K L} (h : H.Const X) : Neutral X := ⟨h.1, h.2⟩

theorem const_iff : H.Const X ↔ Neutral X ∧ ∀ I k, Good I k → kept (H.act k) X :=
  ⟨fun h => ⟨h.neutral, fun _ _ => h.keeps⟩, fun h => ⟨h.1.1, h.1.2, h.2 _ _⟩⟩

def consts : Class L where
  Mem := H.Const
  top := H.const_iff.2 ⟨Class.top _, fun _ _ _ => Class.top _⟩
  inf h h' := H.const_iff.2 ⟨Class.inf _ h.neutral h'.neutral, fun _ _ g => (kept _).inf (h.keeps g) (h'.keeps g)⟩
  map h := H.const_iff.2 ⟨Class.map _ h.neutral, fun _ _ g => (kept _).map (h.keeps g)⟩
  comap h := H.const_iff.2 ⟨Class.comap _ h.neutral, fun _ _ g => (kept _).comap (h.keeps g)⟩

theorem exists_morphism {I k} (g : Good I k) : ∃ D, IsMorphism (H.act k) D := let ⟨_, s⟩ := exists_small g.adm; ⟨_, H.act_morphism g s⟩

theorem closed_consts : H.consts.Closed := fun ι _ => IsSeqClosed.isClosed fun X Y h t =>
  H.const_iff.2 ⟨(closed_neutral ι).isSeqClosed (fun n => Const.neutral (h n)) t, fun _ _ g =>
    let ⟨_, _, e, _⟩ := H.exists_morphism g
    (isClosed_sends e).mem_of_tendsto (t.prodMk_nhds t) (.of_forall fun n => Const.keeps (h n) g)⟩

theorem mem_ends : a ∈ ends H.consts ↔ IsMorphism a 0 ∧ ∀ {I k}, Good I k → Commute a (H.act k) := by
  rw [isMorphism_zero]
  exact ⟨fun ⟨G, e, c⟩ => ⟨⟨G, e, Const.neutral c⟩, fun g => (keepers_graph e).1 (Const.keeps c g)⟩,
    fun ⟨⟨G, e, n⟩, c⟩ => ⟨G, e, n.1, n.2, fun g => (keepers_graph e).2 (c g)⟩⟩

end Heights

theorem _root_.PCurvatureTheory.Hull.AnyWorld.Kernels.exists_map {R R' : Type} [Ring R] [Ring R'] (ρ : Kernels K R) {A : Subring R} (f : A →+* R')
    (m : ∀ {I k}, Good I k → ρ.act k ∈ A) : ∃ ρ' : Kernels K R', ∀ {I k} (g : Good I k), ρ'.act k = f ⟨_, m g⟩ := by
  obtain ⟨F, e⟩ : ∃ F : R → R', ∀ a (m : a ∈ A), F a = f ⟨a, m⟩ := ⟨_, fun a m => Subtype.val_injective.extend_apply f 0 ⟨a, m⟩⟩
  refine ⟨⟨fun k => F (ρ.act k), ?_, fun g h c => congrArg F (ρ.act_congr g h c), fun g h => ?_, fun g h => ?_⟩, fun g => e _ _⟩
  · rw [ρ.act_one, e _ A.one_mem]; exact f.map_one
  · rw [ρ.act_add g h, e _ (m g), e _ (m h), ← map_add]; exact e _ _
  · rw [ρ.act_comp g h, e _ (m g), e _ (m h), ← map_mul]; exact e _ _

end

section
open Maass Maass.HardSubspace₂
namespace Heights
open Maass.HardSubspace₂.Heights GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit Maass.First Lin.Sub Filter Topology
open GaussianFoundations.TestsBoundedBy (ends)
variable {K : Type} [Field K] [NumberField K]
section
variable {L : Lin} [Ranked L] [Degrees L] (H : Heights K L)

def toDiv : (finsuppDivisors K).group →ₗ[ℝ] L.Div := Finsupp.linearCombination ℝ H.div ∘ₗ (divisor (K := K)).symm.toLinearMap

theorem toDiv_divisor (D) : H.toDiv (divisor D) = Finsupp.linearCombination ℝ H.div D := by simp [toDiv]

theorem ddeg_toDiv (D) : ddeg (H.toDiv D) = (finsuppDivisors K).degree D := by
  obtain ⟨D, rfl⟩ := divisor.surjective D
  simp [toDiv_divisor, degree_divisor, Finsupp.linearCombination_apply, map_finsuppSum, H.divisorDegree_div]

theorem toDiv_inf (D E) : H.toDiv (D ⊓ E) = H.toDiv D ⊓ H.toDiv E := by
  ext x
  have pos p : 0 ≤ (H.div p).1 x := H.div_nonneg p x
  obtain ⟨p, z⟩ : ∃ p, ∀ q ≠ p, (H.div q).1 x = 0 := by
    by_cases! h : ∀ q, (H.div q).1 x = 0
    · exact ⟨none, fun q _ => h q⟩
    refine h.imp fun p h q n => ?_
    have : min ((H.div q).1 x) ((H.div p).1 x) = 0 := congr($(H.div_inf n).1 x)
    grind
  have e D : (H.toDiv D).1 x = D.1 p * (H.div p).1 x := by
    obtain ⟨D, rfl⟩ := divisor.surjective D
    rw [toDiv_divisor, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single p]
    exacts [rfl, fun q _ n => by simp [z q n], by simp +contextual]
  rw [Lin.Div.inf_apply, e, e, e]; exact min_mul_of_nonneg _ _ (pos p)

theorem toDiv_mono {D E} (l : D ≤ E) : H.toDiv D ≤ H.toDiv E := by rw [← inf_eq_left, ← toDiv_inf, inf_eq_left.2 l]

def pre : PreDegrees (finsuppDivisors K) L where
  degree := (finsuppDivisors K).degree
  Def := Bdl
  ht := ht
  vol D := vol (H.toDiv ∘ D)
  ht_nonneg := ht_nonneg
  ht_top := ht_top
  ht_prod := ht_prod
  lipschitz l _ _ _ := H.ddeg_toDiv _ ▸ abs_vol_sub_le (fun i => abs_le'.2 ⟨H.toDiv_mono (l i).1, by simpa using H.toDiv_mono (l i).2⟩) _ _
  vol_bot _ := vol_bot _
  vol_zero := by simp [Function.comp_def]
  vol_add D E _ _ := by simp only [Function.comp_def, map_add, vol_add_const, ddeg_toDiv]
  vol_prod D E _ _ _ _ := by rw [Sum.comp_elim, vol_prod]
  vol_diagonal D E := by rw [Sum.comp_elim, ← H.ddeg_toDiv, toDiv_inf]; exact Degrees.vol_diagonal ..
  exact i := Degrees.exact fun k x h => i k x fun j l => h j (H.toDiv_mono l)

end
variable {I : Type} (𝒰 : Ultrafilter I) {L : I → Lin} [∀ i, Ranked (L i)] [∀ i, Degrees (L i)] (H : ∀ i, Heights K (L i))

structure Limit where
  lin : Lin
  [ranked : Ranked lin]
  [complete : Complete lin]
  [degrees : Degrees lin]
  heights : Heights K lin
  Has : Families L
  ultra : UltraOn 𝒰 Has lin
  ht_le {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} {C : ℝ} : (∀ i, Bdl (X i)) → (∀ᶠ i in 𝒰, ht (X i) ≤ C) → Has X ∧ Bdl (ultra.lim X) ∧ ht (ultra.lim X) ≤ C
  act {J k} : Good J k → HasOperatorLimit ultra (fun i => (H i).act k) (heights.act k)

attribute [instance] Limit.ranked Limit.complete Limit.degrees

theorem nonempty_limit [Unbounded (𝒰 : Filter I)] : Nonempty (Limit 𝒰 H) := by
  obtain ⟨M, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 (tame 𝒰 fun i => (H i).pre)
  have cpl := Λ.complete closed_tame
  have hp E : ∀ᶠ i in 𝒰, (H i).pre.degree E = (finsuppDivisors K).degree E := .of_forall fun _ => rfl
  let dg := degrees Λ hp
  have (k : Kernel K) : ∃ b, ∀ {J}, Good J k → HasOperatorLimit Λ (fun i => (H i).act k) b ∧ ∀ E, Small (fun n => .of (k n)) E → IsMorphism b (divisor E) := by
    by_cases! g : ∀ J, ¬Good J k
    · exact ⟨0, fun h => (g _ h).elim⟩
    obtain ⟨J, g⟩ := g
    obtain ⟨E₀, s⟩ := exists_small g.adm
    choose G gr d _ using fun i => (H i).act_morphism g s
    have le {E} (s : Small (fun n => .of (k n)) E) i : (H i).pre.ht (G i) ≤ (H i).pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) (G i) := by
      obtain ⟨G', e, -, h⟩ := (H i).act_morphism g s
      rw [TestsBoundedBy.IsGraph.unique e (gr i), deg, sub_nonneg] at h
      refine h.trans_eq (congrArg (vol · _) ?_); funext i; cases i <;> simp [toDiv_divisor]
    obtain ⟨B, hB⟩ := exists_lipschitz hp (Sum.elim (fun _ : Unit => 0) fun _ : Unit => divisor E₀)
    have t : tame 𝒰 (fun i => (H i).pre) G := Tame.of_le (C := |B| * 2) d <| hB.mono fun i h => by
      have := h _ ⊥ (d i) (by simp)
      rw [PreDegrees.vol_bot, dist_zero_right, dist_comm, dist_of_le bot_le, rk_bot, sub_zero] at this
      exact (le s i).trans <| (le_abs_self _).trans <| this.trans <| mul_le_mul (le_abs_self B) (by simpa using rk_le_card (G i)) (rk_nonneg _) (abs_nonneg _)
    obtain ⟨b, hb⟩ := InfiniteSiteLimit.exists_graph (Λ := Λ) t gr
    refine ⟨b, fun _ => ⟨⟨G, t, gr, hb⟩, fun E s => ?_⟩⟩
    have := HtLe.of_tendsto (Λ := Λ) t (.of_forall (le s)) (tendsto_volume Λ hp _ t)
    exact ⟨_, hb, ⟨_, this⟩, sub_nonneg.2 this.le⟩
  choose act h using this
  have t {J k} (g : Good J k) := (h k g).1
  let ρ : Kernels K (AddMonoid.End M.M) := ⟨act, (t (.index (I := ∅) (g := 1) fun _ _ => rfl)).eq_one (.of_forall fun i => (H i).act_one),
    fun g h e => (t g).mul (t h) .one (.of_forall fun i => (H i).act_congr g h e),
    fun g h => (t (g.add h)).add (t g) (t h) (.of_forall fun i => (H i).act_add g h),
    fun g h => (t (g.comp h)).mul (t g) (t h) (.of_forall fun i => (H i).act_comp g h)⟩
  have e : Finsupp.linearCombination ℝ (fun p => divisor (.single p 1)) = (divisor (K := K)).toLinearMap :=
    Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
  let d : PrimeDivisors M (Spot K) := ⟨fun p => divisor (.single p 1), fun p => Finsupp.single_nonneg (i := p).2 zero_le_one,
    fun p => (degree_divisor _).trans (by simp), fun {p q} n => Subtype.ext (funext fun x : Spot K =>
      show min (Finsupp.single p (1 : ℝ) x) (Finsupp.single q (1 : ℝ) x) = 0 by classical simp only [Finsupp.single_apply]; grind)⟩
  refine ⟨⟨M, ⟨d, ρ, fun {_ k E} g s => (congrArg (IsMorphism (act k)) (DFunLike.congr_fun e E)).mpr ((h k g).2 E s)⟩, _, Λ, fun {_ _ X C} b l => ?_, t⟩⟩
  have t : tame 𝒰 (fun i => (H i).pre) X := Tame.of_le b l
  have : HtLe Λ (Λ.lim X) C := .of_tendsto t l tendsto_const_nhds
  exact ⟨t, ⟨_, this⟩, this.le⟩

namespace Limit
open Maass.HardSubspace₂.Heights.Limit
variable {𝒰 H} (Λ : Limit 𝒰 H) {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}

theorem neutral (h : ∀ i, Neutral (X i)) : Λ.Has X ∧ Neutral (Λ.ultra.lim X) :=
  (Λ.ht_le (fun i => (h i).1) (.of_forall fun i => (h i).2.le)).imp_right neutral_iff_le.2

theorem const (h : ∀ i, (H i).Const (X i)) : Λ.Has X ∧ Λ.heights.Const (Λ.ultra.lim X) :=
  have ⟨p, n⟩ := Λ.neutral fun i => (h i).neutral
  ⟨p, n.1, n.2, fun g => maps_lim (Λ.act g) p p (.of_forall fun i => (h i).keeps g)⟩

theorem exists_flag {y : ∀ i, GaussianFoundations.Flag ((L i).Sub ι)} (h : ∀ i t, (H i).Const (y i t)) (U : Flag.UnifSq 𝒰 y) :
    ∃ z, FlagTo Λ.ultra y z ∧ ∀ t, Λ.heights.Const (z t) :=
  (exists_flagTo Λ.ultra (fun t => (Λ.const (h · t)).1) U).imp fun _ f =>
    ⟨f, f.near.isIn (P := Λ.heights.Const) (Λ.heights.closed_consts ι) fun t => (Λ.const (h · t)).2⟩

theorem exists_end {a : ∀ i, AddMonoid.End (L i).M} (h : ∀ i, a i ∈ ends (H i).consts) : ∃ b, HasOperatorLimit Λ.ultra a b ∧ b ∈ ends Λ.heights.consts := by
  choose G g c using h
  have ⟨p, c⟩ := Λ.const c
  exact (InfiniteSiteLimit.exists_graph (Λ := Λ.ultra) p g).imp fun b e => ⟨⟨G, p, g, e⟩, _, e, c⟩

theorem exists_action {G : Type} [Monoid G] {a : G → ∀ i, AddMonoid.End (L i).M} (h : ∀ g i, a g i ∈ ends (H i).consts)
    (one : ∀ᶠ i in 𝒰, a 1 i = 1) (mul : ∀ g g', ∀ᶠ i in 𝒰, a (g * g') i = a g i * a g' i) :
    ∃ θ : G →* AddMonoid.End Λ.lin.M, ∀ g, HasOperatorLimit Λ.ultra (a g) (θ g) ∧ θ g ∈ ends Λ.heights.consts := by
  choose θ t using fun g => Λ.exists_end (h g)
  exact ⟨⟨⟨θ, (t 1).1.eq_one one⟩, fun g g' => (t _).1.mul (t _).1 (t _).1 (mul g g')⟩, t⟩

end Limit
end Heights
end

section
open Maass Maass.HardSubspace₂ GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First Lin.Sub
variable {L : Lin} {ι α : Type} [Finite ι] [Finite α]
namespace Heights
open Maass.HardSubspace₂.Heights Piece
variable {K : Type} [Field K] [NumberField K] [Ranked L] [Complete L] [Degrees L]

theorem exists_subquot (H : Heights K L) (S : Subquot L α) (b : H.Const S.bot) (t : H.Const S.top) :
    ∃ (_ : Degrees S.lin) (H' : Heights K S.lin), ∀ {ι : Type} [Finite ι] {X : L.Sub (ι × α)}, H.Const X → H'.Const (S.induce X) := by
  obtain ⟨_, e, inf, dd, dg⟩ := exists_degrees b.neutral t.neutral
  obtain ⟨f, ind⟩ := exists_endo S
  obtain ⟨ρ, act⟩ := H.toKernels.exists_map (f.comp (diag.restrict ((keeps S).comap diag) _ fun _ => id)) fun g => ⟨t.keeps g, b.keeps g⟩
  have ind {I k} (g : Good I k) : Induces S (diag (H.act k)) (ρ.act k) := by rw [act g]; exact ind ⟨_, _⟩
  refine ⟨‹_›, ⟨⟨fun v => e (H.div v), fun v => ?_, fun v => (dd _).trans (H.divisorDegree_div v), fun n => ?_⟩, ρ, fun {I k D} g s => ?_⟩, fun {ι _ X} c => ?_⟩
  · simpa [H.div_nonneg] using inf 0 (H.div v)
  · rw [← inf, H.div_inf n, map_zero]
  · obtain ⟨G, gr, bd, h⟩ := H.act_morphism g s
    have ⟨b', d⟩ := dg (Y := S.induce (G.left α)) (by have := b.1; have := t.1; rw [S.lift_induce]; in_class)
    refine ⟨_, (ind g).isGraph fun x => mem_left.trans ((forall_congr' fun _ => gr _).trans funext_iff.symm), b', ?_⟩
    have := div_nonneg (sub_nonneg.2 (le_deg_graph b.neutral t.neutral gr (t.keeps g) bd h)) S.size_pos.le
    rw [← S.lift_induce, ← d] at this
    convert this using 2; funext i; cases i <;> simp [Finsupp.apply_linearCombination, Function.comp_def]
  · have n : Neutral (S.lift (S.induce X)) := by have := b.neutral; have := t.neutral; have := c.neutral; rw [S.lift_induce]; in_class
    exact ⟨(dg n.1).1, by simpa [n.2, (Neutral.right b.neutral).2] using (dg n.1).2 0, fun g => (ind g).maps (c.keeps g)⟩

omit [Complete L] in
theorem exists_action {H : Heights K L} {S : Subquot L α} [Degrees S.lin] {H' : Heights K S.lin}
    (c : ∀ {ι : Type} [Finite ι] {X : L.Sub (ι × α)}, H.Const X → H'.Const (S.induce X)) {G : Type} [Group G] (π : G →* Equiv.Perm α)
    (t : ∀ g, ∀ x ∈ S.top, x ∘ (π g).symm ∈ S.top) (b : ∀ g, ∀ x ∈ S.bot, x ∘ (π g).symm ∈ S.bot) :
    ∃ θ : G →* AddMonoid.End S.lin.M, ∀ g, θ g ∈ ends H'.consts ∧ ∀ {ι : Type} [Finite ι] {X Y : L.Sub (ι × α)},
      (∀ x ∈ X, (fun p => x (p.1, (π g).symm p.2)) ∈ Y) → ∀ x ∈ S.induce X, (fun i => θ g (x i)) ∈ S.induce Y := by
  obtain ⟨f, ind⟩ := exists_endo S
  let ρ : G →* keeps S := ⟨⟨fun g => ⟨AddMonoidHom.mk' (fun x : α → L.M => x ∘ (π g).symm) fun _ _ => rfl, t g, b g⟩,
    Subtype.ext (by simp only [_root_.map_one]; rfl)⟩, fun _ _ => Subtype.ext (by simp only [map_mul]; rfl)⟩
  refine ⟨f.toMonoidHom.comp ρ, fun g => ⟨⟨_, (ind (ρ g)).isGraph (G := ker (.pull (fun j => (.inl (), (π g).symm j)) - .pull (.inr (), ·))) fun x => ?_,
    c (H.consts.comap H.consts.bot)⟩, fun h => (ind (ρ g)).maps h⟩⟩
  simp [sub_eq_zero]; rfl

end Heights
end

section
open Maass Maass.HardSubspace₂
namespace Copies
open Maass.HardSubspace₂.Copies GaussianFoundations GaussianFoundations.Flag Lin.Sub Filter Topology Equiv
open GaussianFoundations.TestsBoundedBy (ends finitary)
variable {K ι S : Type} [Field K] [NumberField K] [Fintype ι] {T : Letters ι} {D B ε : ℝ}
section
variable {L : Lin} [Ranked L] {z : S → GaussianFoundations.Flag (L.Sub ι)}

theorem Nearly.exists_symmetric [Complete L] [Degrees L] [Finite S] (h : Nearly T D B ε z) (H : Heights K L) (c : ∀ s t, H.Const (z s t)) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Degrees L) (H : Heights K L) (z : S → GaussianFoundations.Flag (L.Sub ι)) (θ : Perm S →* AddMonoid.End L.M),
      (∀ s t, H.Const (z s t)) ∧ Nearly T D B ε z ∧ (∀ σ, θ σ ∈ ends H.consts) ∧ ∀ σ s t, ∀ x ∈ z s t, (fun i => θ σ (x i)) ∈ z (σ s) t := by
  have := Fintype.ofFinite (Perm S)
  obtain ⟨_, H', k⟩ := H.exists_subquot (whole L (Perm S)) H.consts.bot H.consts.top
  obtain ⟨θ, e⟩ := Heights.exists_action @k (MulAction.toPermHom (Perm S) (Perm S)) (by simp) (by simp)
  refine ⟨_, _, _, H', _, θ, fun s t => k (H.consts.reindex (H.consts.pi fun _ => c _ t)), Nearly.nearly_directSumFlag fun σ : Perm S => h.comp σ⁻¹.injective,
    fun σ => (e σ).1, fun σ s t => (e σ).2 fun x m => ?_⟩
  simp only [mem_reindex, Lin.Sub.mem_pi] at m ⊢
  exact fun τ => by simpa using m (σ⁻¹ * τ)

end

theorem exists_copies (h : ∀ (n : ℕ), ∀ ε > 0, ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L)
    (z : Fin n → GaussianFoundations.Flag (L.Sub ι)), (∀ s t, H.Const (z s t)) ∧ Nearly T D B ε z) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L), Nonempty (Copies H T D) := by
  have (I : Finset Site) : ∃ (L : Lin) (_ : Ranked L) (_ : Degrees L) (H : Heights K L) (z : Site → GaussianFoundations.Flag (L.Sub ι)) (θ : Perm I →* AddMonoid.End L.M),
      (∀ s t, H.Const (z s t)) ∧ (Nearly T D B (1 / (I.card + 1)) fun s : I => z s) ∧ (∀ σ, θ σ ∈ ends H.consts) ∧
        ∀ σ (s : I) t, ∀ x ∈ z s t, (fun i => θ σ (x i)) ∈ z (σ s) t := by
    obtain ⟨L, _, _, _, H, z, c, h⟩ := h I.card (1 / (I.card + 1)) (by positivity)
    obtain ⟨L, _, _, H, z, θ, c, h⟩ := Nearly.exists_symmetric (h.comp I.equivFin.injective) H fun _ => c _
    refine ⟨L, _, _, H, fun s => if m : s ∈ I then z ⟨s, m⟩ else ind ⊥, θ, fun s t => ?_, by simpa only [Finset.coe_mem, dite_true] using h⟩
    dsimp only; split; exact c _ t
    rw [ind_apply]; split_ifs; exacts [H.consts.top, H.consts.bot, H.consts.bot]
  choose L _ _ H y θ c near en maps using this
  have card : Tendsto (Finset.card (α := Site)) atTop atTop := tendsto_card_atTop_atTop
  have : Unbounded (atTop : Filter (Finset Site)) := ⟨_, card⟩
  have le := Ultrafilter.of_le (atTop : Filter (Finset Site))
  obtain ⟨Λ⟩ := Heights.nonempty_limit (.of atTop) H
  generalize Ultrafilter.of (atTop : Filter (Finset Site)) = 𝒰 at *
  have mem s : ∀ᶠ I : Finset Site in 𝒰, s ∈ I := le (eventually_mem_finset s)
  choose z f c using fun s => Λ.exists_flag (c · s) (unifSq_of_bounded ((mem s).mono fun I m => (near I).bounded ⟨s, m⟩))
  have near := Nearly.of_flagTo (J := fun I => I) f (tendsto_one_div_add_atTop_nhds_zero_nat.comp (card.mono_left le)) mem near
  obtain ⟨r, e⟩ : ∃ r : finitary → ∀ I : Finset Site, Perm I, ∀ σ, ∀ᶠ I in 𝒰, Perm.ofSubtype (r σ I) = σ.1 := by
    refine ⟨fun σ I => Function.invFun Perm.ofSubtype σ.1, fun ⟨σ, J, e⟩ => le ((eventually_ge_atTop J).mono fun I l => Function.invFun_eq ?_)⟩
    have k s : σ s ≠ s → s ∈ I := not_imp_comm.1 fun n => e s (mt (@l s) n)
    exact ⟨σ.subtypePerm fun s => by have := k (σ s); have := k s; grind [σ.injective], Perm.ofSubtype_subtypePerm _ k⟩
  obtain ⟨Θ, t⟩ := Λ.exists_action (a := fun σ I => θ I (r σ I)) (fun _ _ => en _ _)
    ((e 1).mono fun I e => by rw [show r 1 I = 1 from Perm.ofSubtype_injective (by simpa using e), _root_.map_one]) fun σ τ => by
      filter_upwards [e σ, e τ, e (σ * τ)] with I a b c
      rw [← map_mul]; congr 1; exact Perm.ofSubtype_injective (by simp [a, b, c])
  refine ⟨_, _, inferInstance, _, Λ.heights, ⟨z, c, ⟨_, near.bounded⟩, near.obeys, fun s => abs_nonpos_iff.1 (near.mean s), near.norm, near.semistable,
    fun t n => near.meanOn_eq n t, Θ, fun σ => (Λ.heights.mem_ends.1 (t σ).2).1, fun σ => (Λ.heights.mem_ends.1 (t σ).2).2,
    fun σ s => (f s).maps (f _) (t σ).1 tendsto_const_nhds ?_⟩⟩
  filter_upwards [mem s, e σ] with I m e
  simpa only [sub_zero, ← e, Perm.ofSubtype_apply_of_mem _ m] using maps I (r σ I) ⟨s, m⟩

end Copies
end

section
open Maass Maass.HardSubspace₂
namespace Copies
open Maass.HardSubspace₂.Copies GaussianFoundations Filter Topology

instance : HasOrthogonal where
  out K ι _ _ _ _ _ T D sp pos first := by
    obtain ⟨l, pl, h⟩ := exists_star sp pos
    refine exists_copies (B := l + 2) fun n ε p => ?_
    have small (f : ℝ → ℝ) (c : Continuous f) {ε} (p : f 0 < ε) : ∀ᶠ k : ℕ in atTop, f (k : ℝ)⁻¹ < ε :=
      ((c.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat).eventually_lt_const p
    obtain ⟨k, pk, k₁, k₂, k₃⟩ := ((eventually_gt_atTop 0).and <| (small (· ^ 2) (ε := D / 100) (by fun_prop) (by simpa)).and <|
      (small (fun x => (Nat.card (Fin n) * (l ^ 2 + 3) * x / 2 + x) * Nat.card ι) (ε := ε) (by fun_prop) (by simpa)).and <|
      small (fun x => 2 * (x * Nat.card ι) ^ 2) (ε := ε) (by fun_prop) (by simpa)).exists
    obtain ⟨N, pN, h⟩ := h n _ ⟨by positivity, k₁⟩
    obtain ⟨L, _, _, _, H, y, c, far⟩ := first N pN
    obtain ⟨M, a, star⟩ := h H.closed_consts c far
    obtain ⟨m, cm, near⟩ := star.nearly pl.le pk k₂.le k₃.le
    obtain ⟨_, H', keep⟩ := H.exists_subquot m.sub (H.consts.pi fun _ => cm _) (H.consts.pi fun _ => cm _)
    exact ⟨_, _, inferInstance, _, H', _, fun s t => keep (H.consts.reindex (H.consts.pi fun _ => star.mem s _)), near⟩

end Copies
end

end PCurvatureTheory.Hull.AnyWorld
