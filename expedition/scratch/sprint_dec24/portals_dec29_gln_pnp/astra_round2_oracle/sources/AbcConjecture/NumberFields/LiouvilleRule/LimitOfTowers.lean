import AbcConjecture.NumberFields.LiouvilleRule.Statements
import AbcConjecture.NumberFields.LiouvilleRule.Frame
import AbcConjecture.Foundations.WittJets.LiouvillePoints.LimitStructure

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale Plus limitHeightInequalitiesOfSetup)

namespace LimitFrameConstruction
open AbcFoundations.WittJets hiding Adm Atom Blk BlockName₂ fr wt res LimitConfiguration Data pnt ww siz atP nb NameWeight Pt LiouvilleLimitExists RelLengthDimensionComparison
open Heights.Setup ValLat

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : Regime} {a b c : ℕ → ℕ}

structure FramedConfig (R : Regime) (τ : ι → ℝ≥0) (W : LimitHeightInequalities R a b c) (Z : BlockVariableName dep → IntVariableSeq) : Prop where
  conf : R.Config Z (frameSizes dep R τ)
  config_fr : ∀ y, Admissible R τ y → R.Config (fr dep y Z) (frameSizes dep R τ)
  hat_fr : ∀ y E, R.Hat Z E → R.Hat (fr dep y Z) fun p => fr dep (residues p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  framePointAdd : ∀ y, Admissible R τ y → ∀ s s' t t',
    framePoint dep W Z y (s + s') (t + t') = framePoint dep W Z y s t ⊞ framePoint dep W Z y s' t'
  framePointSmul : ∀ y, Admissible R τ y → ∀ (ξ : ℝ≥0) s t, framePoint dep W Z y (ξ • s) (ξ • t) = ξ • framePoint dep W Z y s t
  framePoint_eq_zero : ∀ y, Admissible R τ y → ∀ s t, framePoint dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  framePointInvariant : ∀ y, Admissible R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (Blk.l β) = 0) → framePoint dep W Z y s t = framePoint dep W Z 0 s t
  DFramePoint : ∀ y, Admissible R τ y → ∀ s t, W.D (framePoint dep W Z y s t) = ip (framePoint dep W Z y s t) (weightPoint dep W τ Z y)
  innerFramePointEqZero : ∀ y, Admissible R τ y → ∀ s t, ip (framePoint dep W Z y s 0) (framePoint dep W Z y 0 t) = 0
  top_weightPoint : ∀ y, Admissible R τ y → ∀ 𝔭 : LimitPlaceIndex, 𝔭.IsAdmissiblePlace R → 𝔭.depth R = 1 → W.toLimData.Top 𝔭 (weightPoint dep W τ Z y)
  rayFramePoint : ∀ y, Admissible R τ y → ∀ 𝔭 : LimitPlaceIndex, 𝔭.IsAdmissiblePlace R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toLimData.Ray 𝔭 (framePoint dep W Z y s t) (framePoint dep W Z y s' t')
  nuFramePointOfDepthOne : ∀ y, Admissible R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 < (LimitPlaceIndex.fin u).depth R →
    2 * (LimitPlaceIndex.fin u).depth R < τ l → y l = cst u → ∀ s : Blk dep → ℝ≥0, (∀ β, s β = if Blk.l β = l then 1 else 0) →
    W.ν (.fin u) (framePoint dep W Z y s 0) = W.ν (.fin u) (framePoint dep W Z 0 s 0)
  ν_small : W.toLimData.Scale → ∀ u : ℕ → ℕ, (LimitPlaceIndex.inf u).IsAdmissiblePlace R → (LimitPlaceIndex.inf u).depth R = 1 → ∀ y, RateZero R y →
    W.ν (.inf u) (weightPoint dep W τ Z y) = W.ν (.inf u) (weightPoint dep W τ Z 0)
end Frames

def FrameFacts : Prop :=
  ∀ (R : Regime) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : BlockVariableName dep → IntVariableSeq, ∀ {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c), FramedConfig dep R τ W Z

section World
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : Regime}

structure Data (X : ExactnessPredicate) (R : Regime) (τ : ι → ℝ≥0) where
  S : Plus X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : BlockVariableName dep → IntVariableSeq
  frm : FramedConfig dep R τ (limitHeightInequalitiesOfSetup S.toSetup hn) Z
  E : ∀ p : ℕ × Nat.Primes, BlockVariableName dep → JetTheory.NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.Hat Z E

namespace Data
variable {dep} {X : ExactnessPredicate} {τ : ι → ℝ≥0} (d : Data dep X R τ)

abbrev T : Setup R := d.S.toSetup
def s : ℝ := √d.T.κ
def pt (y : ι → IntegerSeq) (s t : Blk dep → ℝ≥0) : d.T.X := framePoint dep (limitHeightInequalitiesOfSetup d.T d.hn) d.Z y s t
def w (y : ι → IntegerSeq) : d.T.X := d.pt y (fun β => τ (Blk.l β)) 0
def val (x : Atom dep (ι → IntegerSeq)) : d.T.SubobjectUltraproduct := (d.T.emb (d.pt x.y x.s x.t)).step (x.β * d.s)
def Tight (z : ι → IntegerSeq) : Set d.T.SubobjectUltraproduct := {U | ∃ V, d.T.cls V = U ∧ d.T.Tight (d.w z) V}
def ix (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubobjectUltraproduct) : ℝ := d.T.len u (g * d.s) (d.T.out U) (d.T.out U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.kp p.1)

theorem s_pos : 0 < d.s := Real.sqrt_pos.2 d.T.κ_pos

include d in
theorem adm_of_small {y : ι → IntegerSeq} (hy : RateZero R y) : Admissible R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem adm₀ : Admissible R τ 0 := by
  refine fun l => ⟨Regime.exp_const _, ?_⟩
  have := (Regime.lim_eq (R := R) (AbcFoundations.WittJets.BlockFrames.tendsto_posLog_const_div (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → IntegerSeq} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : Admissible R τ y) : d.T.data.Top (P₀ R) (d.w y) :=
  d.frm.top_weightPoint y hy _ infinitePlace_admissible_and_depth_eq_one.1 infinitePlace_admissible_and_depth_eq_one.2

theorem pt_inv (hy : Admissible R τ y) {s t : Blk dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (Blk.l β) = 0) :
    d.pt y s t = d.pt 0 s t :=
  d.frm.framePointInvariant y hy s t h

theorem pt_add (hy : Admissible R τ y) (s s' t t' : Blk dep → ℝ≥0) :
    d.pt y (s + s') (t + t') = d.pt y s t ⊞ d.pt y s' t' :=
  d.frm.framePointAdd y hy s s' t t'

theorem pt_smul (hy : Admissible R τ y) (ξ : ℝ≥0) (s t : Blk dep → ℝ≥0) : d.pt y (ξ • s) (ξ • t) = ξ • d.pt y s t :=
  d.frm.framePointSmul y hy ξ s t

theorem D_pt (hy : Admissible R τ y) (s t : Blk dep → ℝ≥0) : d.T.D (d.pt y s t) = ip (d.pt y s t) (d.w y) :=
  d.frm.DFramePoint y hy s t

theorem ip_pt_pt_eq_zero (hy : Admissible R τ y) (s t : Blk dep → ℝ≥0) : ip (d.pt y s 0) (d.pt y 0 t) = 0 :=
  d.frm.innerFramePointEqZero y hy s t

theorem ray (hy : Admissible R τ y) (t : Blk dep → ℝ≥0) : d.T.data.Ray (P₀ R) (d.w y) (d.pt y 0 t) :=
  d.frm.rayFramePoint y hy _ infinitePlace_admissible_and_depth_eq_one.1 (infinitePlace_admissible_and_depth_eq_one.2.symm ▸ one_pos) _ _ _ _

theorem red_pt (hy : Admissible R τ y) (s t : Blk dep → ℝ≥0) :
    d.T.Red (d.pt y s t) fun p => d.T.ζ p (fr dep (residues p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.K_red (fun α => ⟨_, (d.frm.config_fr y hy).hasSize α⟩) (d.frm.hat_fr y _ d.hat) _

theorem cont {x : Atom dep (ι → IntegerSeq)} (hy : Admissible R τ x.y) (hx : x.Pos) :
    Continuous fun c => AbcFoundations.val ((d.T.emb (d.pt x.y x.s x.t)).step c) := by
  refine (d.red_pt hy _ _).continuous_step (fun e => ?_) ?_
  · have := (d.frm.framePoint_eq_zero x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.frm.hat_fr x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem tight_val (x : Atom dep (ι → IntegerSeq)) (hy : Admissible R τ x.y) (hx : x.Pos) : d.val x ∈ d.Tight x.y := by
  have e : d.T.bν (d.pt x.y x.s x.t) (d.w x.y) = d.T.D (d.pt x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.D_pt hy _ _).trans_le (d.T.data.inner_le_busemann _ _ _ infinitePlace_admissible_and_depth_eq_one.1))
  obtain ⟨V, hV, h⟩ := exists_step _ (d.cont hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem tight_small (x : Atom dep (ι → IntegerSeq)) (hy : RateZero R x.y) (hx : x.Pos) : d.val x ∈ d.Tight 0 := by
  have e : d.T.data.ν (P₀ R) (d.w x.y) = d.T.data.ν (P₀ R) (d.w 0) :=
    d.frm.ν_small d.T.scale _ infinitePlace_admissible_and_depth_eq_one.1 infinitePlace_admissible_and_depth_eq_one.2 x.y hy
  have h := d.tight_val x (d.adm_of_small hy) hx
  simpa only [Tight, tight_congr e] using h

theorem corner (t : Blk dep → ℝ≥0) (U : d.T.SubobjectUltraproduct) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.pt 0 0 0 = 0 := (d.frm.framePoint_eq_zero 0 d.adm₀ 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, emb_preservesConeInner.zero, Fil.zero_step, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.pt_add d.adm₀ 0 0 f g
    rw [add_zero] at this
    rw [this, emb_preservesConeInner.box]
    simpa using (le_inf hf hg).trans (Fil.inf_step_le_box _ _ 0 0)
  | single β ξ =>
    have := d.pt_smul d.adm₀ ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, emb_preservesConeInner.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [HCone.zero_smul', Fil.zero_step, ite_eq_left le_rfl]
      exact le_top
    · rw [Fil.smul_step hξ, zero_div]
      exact h β

theorem ix_cls_eq_len_div (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (V V' : d.T.SubobjectSeq) :
    d.ix u g (d.T.cls V) (d.T.cls V') = d.T.len u (g * d.s) V V' / d.s := by
  rw [ix, len_congr hu (mul_nonneg hg d.s_pos.le) (d.T.cls_out _) (d.T.cls_out _)]

theorem ix_le_depth_mul_rel (U U' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) :
    d.ix u g U U' ≤ (LimitPlaceIndex.fin u).depth R * g * rel U U' := by
  have := len_le hu (mul_nonneg hg d.s_pos.le) (d.T.out U) (d.T.out U')
  rw [cls_out, cls_out] at this
  rw [ix, div_le_iff₀ d.s_pos]
  linarith

theorem ix_triangle (U U' U'' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) :
    d.ix u g U U'' ≤ d.ix u g U U' + d.ix u g U' U'' := by
  rw [ix, ix, ix, ← add_div]
  exact div_le_div_of_nonneg_right (len_tri hu (mul_nonneg hg d.s_pos.le) _ _ _) d.s_pos.le

theorem ix_sup_le (U' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (hz : Admissible R τ z) :
    ∀ U₁ ∈ d.Tight z, ∀ U₂ ∈ d.Tight z, d.ix u g (U₁ ⊔ U₂) U' ≤ d.ix u g U₁ U' + d.ix u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.ultra.surj U'
  have := h₁.1.len_sup h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.sup_inf (d.top hz) h₂).2.2, add_zero] at this
  rw [← cls_sup, d.ix_cls_eq_len_div hu hg, d.ix_cls_eq_len_div hu hg, d.ix_cls_eq_len_div hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem ix_inf_le (U' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (hz : Admissible R τ z) :
    ∀ U₁ ∈ d.Tight z, ∀ U₂ ∈ d.Tight z, d.ix u g U' (U₁ ⊓ U₂) ≤ d.ix u g U' U₁ + d.ix u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.ultra.surj U'
  have := h₁.1.len_inf h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.sup_inf (d.top hz) h₂).2.2, add_zero] at this
  rw [← cls_inf, d.ix_cls_eq_len_div hu hg, d.ix_cls_eq_len_div hu hg, d.ix_cls_eq_len_div hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem con (s : Blk dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R)
    (hd : 0 < (LimitPlaceIndex.fin u).depth R) (h2 : 2 * (LimitPlaceIndex.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : Admissible R τ z)
    (e : z l = cst u) (hs : ∀ b, s b = if Blk.l b = l then 1 else 0) :
    d.ix u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (len_le_zero_of_ν (x := d.pt z s 0) (x' := d.pt 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.s_pos.le) (d.frm.nuFramePointOfDepthOne z hz u l hl hu hd h2 e s hs)
    (d.T.cls_out _).le ?_) d.s_pos.le
  rw [cls_out, ← sub_mul]
  rfl

theorem depth_mul_rel_le {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.SubobjectUltraproduct)
    (hu : ∀ f, (LimitPlaceIndex.fin (u f)).IsAdmissiblePlace R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (LimitPlaceIndex.fin (u f)).Disj R (.fin (u f')))
    (hz : Admissible R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.Tight z) (hK : K ∈ d.Tight 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (Blk.l β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (Blk.l β), γ⟩ ≤ K) :
    (∑ f, (LimitPlaceIndex.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ix (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.pt z 0 (fun β => ω (Blk.l β)) = d.pt 0 0 fun β => ω (Blk.l β) := d.pt_inv hz fun _ => .inl zero_le
  have e : (d.w z ⊞ d.pt 0 0 (fun β => ω (Blk.l β)) : d.T.X) = d.w 0 ⊞ d.pt 0 0 fun β => ω (Blk.l β) := by
    rw [w, w, ← d.pt_add d.adm₀, ← inv, ← d.pt_add hz]
    exact d.pt_inv hz fun β => (hω (Blk.l β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.ip_pt_pt_eq_zero d.adm₀ (fun β => τ (Blk.l β)) fun β => ω (Blk.l β)
  have h := Setup.depth_mul_rel_le (d.top d.adm₀) ((d.D_pt d.adm₀ _ _).trans ((BoxCone.ip_comm _ _).trans hi₀)) hi₀.ge
    (d.ray d.adm₀ _) (inv ▸ d.ray hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.s_pos.le⟩) hd
  simp only [fun f => d.ix_cls_eq_len_div (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.s_pos]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem σ_lim : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.mostP (𝓝 d.s) := by
  refine (d.T.kappa_tendsto.sqrt.comp R.tendsto_fst_mostPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem exists_cls_eq_eval_and_redS {x : LatticeWord (Atom dep (ι → IntegerSeq))} (hx : x.All fun a => Admissible R τ a.y ∧ a.Pos) :
    ∃ V, d.T.cls V = x.eval d.val ∧
      d.T.SeqReducesTo V fun p => (x.map (Atom.map (residues p.1 _))).eval (atP (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.tight_val a hx.1 hx.2
    refine ⟨V, hV, (d.red_pt hx.1 a.s a.t).seqReducesTo_step (d.cont hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.σ_lim.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [cls_sup, hV, hV']; rfl, h.sup h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [cls_inf, hV, hV']; rfl, h.inf h'⟩

theorem lam_tendsto : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.mostP atTop :=
  d.T.lam_tendsto.comp R.tendsto_fst_mostPrimes

theorem big : Tendsto d.σ R.mostP atTop := by
  refine (d.σ_lim.pos_mul_atTop d.s_pos d.lam_tendsto).congr' ?_
  filter_upwards [d.lam_tendsto.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.mostP, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have win : ∀ᶠ p in R.mostP, (p.2 : ℕ) ∈ R.win p.1 := R.eventually_mostPrimes₂.2 (R.most_mem_window.mono fun _ h _ => h)
  filter_upwards [d.σ_lim.eventually_le_const (lt_add_one _), win, d.lam_tendsto.eventually_ge_atTop 1,
    d.lam_tendsto.eventually_ge_atTop (|C| * (d.s + 1)), R.tendsto_fst_mostPrimes.eventually d.T.lam_sq_le,
    R.tendsto_fst_mostPrimes.eventually (Regime.tendsto_J.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.prime_and_bounds_of_mem_window h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.mostP, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    JetTheory.Unif fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.big.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def towerLimitOfData : TowerLimitStructure dep X R τ where
  𝔏 := d.T.SubobjectUltraproduct
  val := d.val
  Tight := d.Tight
  ix := d.ix
  val_inv _ _ _ _ hy h := by simp only [val, d.pt_inv hy fun β => .inl (h β)]
  corner := d.corner
  tight_val := d.tight_val
  tight_small := d.tight_small
  tight_sup _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.cls_sup _ _, (h.sup_inf (d.top hz) h').1⟩
  tight_inf _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.cls_inf _ _, (h.sup_inf (d.top hz) h').2.1⟩
  indexLeDepthMulRel _ _ := d.ix_le_depth_mul_rel
  indexTriangle₂ _ _ := d.ix_triangle
  indexSup₂ _ _ _ := d.ix_sup_le
  indexInf₂ _ _ _ := d.ix_inf_le
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.con s β l hl hu hd h2 hg hz e hs
  depth_mul_rel_le u g _ ω γ U K hu hd hz hω _ _ := d.depth_mul_rel_le u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  big := d.big
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.exists_cls_eq_eval_and_redS hx
    obtain ⟨V', hV', h'⟩ := d.exists_cls_eq_eval_and_redS hx'
    exact hV ▸ hV' ▸ h.tendsto_rel h'

end Data
end World

theorem towerLimitOfExactSystems_of_frameFacts (hF : FrameFacts) (X : ExactnessPredicate) : TowerLimitOfExactSystems X := by
  intro h R ι _ _ dep τ hι hdep hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (hdep l).1.trans_le (hdep l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, hZ⟩ := hF R dep τ hn hdep hτ
  have F := hZ (limitHeightInequalitiesOfSetup S.toSetup hn)
  obtain ⟨E, hE⟩ := Regime.exists_hat F.conf.1 F.conf.indepRes'
  exact ⟨Data.towerLimitOfData ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end LimitFrameConstruction

theorem frameFacts_holds : LimitFrameConstruction.FrameFacts := by
  intro R ι _ _ dep τ hn hdep hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (hdep l).2
  obtain ⟨Z, hZ⟩ := exists_config_frameSizes dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { conf := hZ
      config_fr := fun y hy => config_fr hZ hy
      hat_fr := fun y E hE => hat_fr hE
      framePointAdd := fun y hy s s' t t' => framePoint_add hn hd hτ hZ hy s s' t t'
      framePointSmul := fun y hy ξ s t => framePoint_smul hn hd hτ hZ hy ξ s t
      framePoint_eq_zero := fun y hy s t => framePoint_eq_zero hn hd hτ hZ hy
      framePointInvariant := fun y hy s t h => framePoint_eq_framePoint_zero hn hd hτ hZ hy h
      DFramePoint := fun y hy s t => height_framePoint_eq_inner hn hd hτ hZ hy s t
      innerFramePointEqZero := fun y hy s t => inner_framePoint_eq_zero hn hd hτ hZ hy s t
      top_weightPoint := fun y hy 𝔭 h𝔭 hdp => top_weightPoint hn hd hτ hZ hy h𝔭 hdp
      rayFramePoint := fun y hy 𝔭 h𝔭 hdp s s' t t' => ray_framePoint hn hd hZ hy h𝔭 hdp s s' t t'
      nuFramePointOfDepthOne := fun y hy u l hl hu hdu h2 e s hs => nu_framePoint_eq_nu_framePoint_zero hn hd hτ hZ hy hl hu hdu h2 e hs
      ν_small := fun hs u hu hdu y hy => ν_small hn hd hτ hZ hs hu hdu hy }

theorem towerLimitOfExactSystems_holds (X : ExactnessPredicate) : TowerLimitOfExactSystems X := LimitFrameConstruction.towerLimitOfExactSystems_of_frameFacts frameFacts_holds X

end AbcNumberFields.G
