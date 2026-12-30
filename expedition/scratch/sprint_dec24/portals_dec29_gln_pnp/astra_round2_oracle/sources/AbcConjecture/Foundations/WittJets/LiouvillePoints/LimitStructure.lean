module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.TightSequences
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.TightSteps
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Congruence
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Reduction
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Frame
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ExactSystems
public import AbcConjecture.Foundations.Heights.Transfer.LimitStructure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.WittJets
open Heights Heights.Setup ValLat

variable {R : Regime}

def limitHeightInequalitiesOfSetup (S : Setup R) (hn : 0 < R.n) : LimitHeightInequalities R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.world hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (Regime.exp_const _)

structure Data (X : ExactnessPredicate) (R : Regime) (τ : Fin 7 → ℝ≥0) where
  S : Plus X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : BlockName₂ R.n → IntVariableSeq
  conf : R.Config Z (siz R τ)
  E : ∀ p : ℕ × Nat.Primes, BlockName₂ R.n → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.Hat Z E

namespace Data
variable {X : ExactnessPredicate} {τ : Fin 7 → ℝ≥0} (d : Data X R τ)

abbrev T : Setup R := d.S.toSetup
def s : ℝ := √d.T.κ
def pt (y : Pt IntegerSeq) (s t : Blk R.n → ℝ≥0) : d.T.X := pnt (limitHeightInequalitiesOfSetup d.T d.hn) d.Z y s t
def w (y : Pt IntegerSeq) : d.T.X := d.pt y (fun β => τ β.l) 0
def val (x : Atom (Pt IntegerSeq) R.n) : d.T.SubobjectUltraproduct := (d.T.emb (d.pt x.y x.s x.t)).step (x.β * d.s)
def Tight (z : Pt IntegerSeq) : Set d.T.SubobjectUltraproduct := {U | ∃ V, d.T.cls V = U ∧ d.T.Tight (d.w z) V}
def ix (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubobjectUltraproduct) : ℝ := d.T.len u (g * d.s) (d.T.out U) (d.T.out U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.kp p.1)

theorem s_pos : 0 < d.s := Real.sqrt_pos.2 d.T.κ_pos
include d in
theorem adm₀ : Adm R τ 0 := adm_zero fun l => (d.hτ l).1

variable {y z : Pt IntegerSeq} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : Adm R τ y) : d.T.data.Top (P₀ R) (d.w y) :=
  top_weightPoint (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hy infinitePlace_admissible_and_depth_eq_one.1 infinitePlace_admissible_and_depth_eq_one.2

theorem pt_inv (hy : Adm R τ y) {s t : Blk R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.l = 0) : d.pt y s t = d.pt 0 s t :=
  point_eq_point_zero_frame (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hy h

theorem pt_add (hy : Adm R τ y) (s s' t t' : Blk R.n → ℝ≥0) :
    d.pt y (s + s') (t + t') = d.pt y s t ⊞ d.pt y s' t' :=
  point_add₂ (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hy s s' t t'

theorem pt_smul (hy : Adm R τ y) (ξ : ℝ≥0) (s t : Blk R.n → ℝ≥0) : d.pt y (ξ • s) (ξ • t) = ξ • d.pt y s t :=
  point_smul₂ (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hy ξ s t

theorem D_pt (hy : Adm R τ y) (s t : Blk R.n → ℝ≥0) : d.T.D (d.pt y s t) = ip (d.pt y s t) (d.w y) :=
  height_point_eq_inner (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hy s t

theorem ip_pt_eq_zero (hy : Adm R τ y) (s t : Blk R.n → ℝ≥0) : ip (d.pt y s 0) (d.pt y 0 t) = 0 :=
  inner_point_eq_zero (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hy s t

theorem ray (hy : Adm R τ y) (t : Blk R.n → ℝ≥0) : d.T.data.Ray (P₀ R) (d.w y) (d.pt y 0 t) :=
  ray_point (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.conf hy infinitePlace_admissible_and_depth_eq_one.1 (infinitePlace_admissible_and_depth_eq_one.2.symm ▸ one_pos) _ _ _ _

theorem red_pt (hy : Adm R τ y) (s t : Blk R.n → ℝ≥0) :
    d.T.Red (d.pt y s t) fun p => d.T.ζ p (fr (res p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.K_red (fun α => ⟨_, (config_fr d.conf hy).hasSize α⟩) (hat_fr d.hat) _

theorem cont {x : Atom (Pt IntegerSeq) R.n} (hy : Adm R τ x.y) (hx : x.Pos) :
    Continuous fun c => AbcFoundations.val ((d.T.emb (d.pt x.y x.s x.t)).step c) := by
  refine (d.red_pt hy _ _).continuous_step (fun e => ?_) ?_
  · have := (framePoint_eq_zero (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (hat_fr (y := x.y) d.hat).1] with p hp hu using hp _ _ hu

theorem tight_val (x : Atom (Pt IntegerSeq) R.n) (hy : Adm R τ x.y) (hx : x.Pos) : d.val x ∈ d.Tight x.y := by
  have e : d.T.bν (d.pt x.y x.s x.t) (d.w x.y) = d.T.D (d.pt x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.D_pt hy _ _).trans_le (d.T.data.inner_le_busemann _ _ _ infinitePlace_admissible_and_depth_eq_one.1))
  obtain ⟨V, hV, h⟩ := exists_step _ (d.cont hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem tight_const (y : Pt ℤ) : d.Tight (fun l => (y l : IntegerSeq)) = d.Tight 0 := by
  have e : d.T.data.ν (P₀ R) (d.w fun l => (y l : IntegerSeq)) = d.T.data.ν (P₀ R) (d.w 0) :=
    nu_frame_const_eq_zero_point (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf d.T.scale infinitePlace_admissible_and_depth_eq_one.1 infinitePlace_admissible_and_depth_eq_one.2 y
  simp only [Tight, tight_congr e]

theorem corner (t : Blk R.n → ℝ≥0) (U : d.T.SubobjectUltraproduct) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.pt 0 0 0 = 0 := (framePoint_eq_zero (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf d.adm₀).2 ⟨rfl, rfl⟩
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

theorem scaledLength_cls_eq (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (V V' : d.T.SubobjectSeq) :
    d.ix u g (d.T.cls V) (d.T.cls V') = d.T.len u (g * d.s) V V' / d.s := by
  rw [ix, len_congr hu (mul_nonneg hg d.s_pos.le) (d.T.cls_out _) (d.T.cls_out _)]

theorem scaledLength_le_depth_mul_rel (U U' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) :
    d.ix u g U U' ≤ (LimitPlaceIndex.fin u).depth R * g * rel U U' := by
  have := len_le hu (mul_nonneg hg d.s_pos.le) (d.T.out U) (d.T.out U')
  rw [cls_out, cls_out] at this
  rw [ix, div_le_iff₀ d.s_pos]
  linarith

theorem scaledLength_triangle (U U' U'' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) :
    d.ix u g U U'' ≤ d.ix u g U U' + d.ix u g U' U'' := by
  rw [ix, ix, ix, ← add_div]
  exact div_le_div_of_nonneg_right (len_tri hu (mul_nonneg hg d.s_pos.le) _ _ _) d.s_pos.le

theorem scaledLength_sup_le (U' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (hz : Adm R τ z) :
    ∀ U₁ ∈ d.Tight z, ∀ U₂ ∈ d.Tight z, d.ix u g (U₁ ⊔ U₂) U' ≤ d.ix u g U₁ U' + d.ix u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.ultra.surj U'
  have := h₁.1.len_sup h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.sup_inf (d.top hz) h₂).2.2, add_zero] at this
  rw [← cls_sup, d.scaledLength_cls_eq hu hg, d.scaledLength_cls_eq hu hg, d.scaledLength_cls_eq hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem scaledLength_inf_le (U' : d.T.SubobjectUltraproduct) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (hz : Adm R τ z) :
    ∀ U₁ ∈ d.Tight z, ∀ U₂ ∈ d.Tight z, d.ix u g U' (U₁ ⊓ U₂) ≤ d.ix u g U' U₁ + d.ix u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.ultra.surj U'
  have := h₁.1.len_inf h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.sup_inf (d.top hz) h₂).2.2, add_zero] at this
  rw [← cls_inf, d.scaledLength_cls_eq hu hg, d.scaledLength_cls_eq hu hg, d.scaledLength_cls_eq hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem con (s : Blk R.n → ℝ≥0) (β : ℝ) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hd : 0 < (LimitPlaceIndex.fin u).depth R)
    (h2 : 2 * (LimitPlaceIndex.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : Adm R τ z) (e : z 6 = cst u)
    (hs : ∀ b, s b = if Blk.l b = 6 then 1 else 0) : d.ix u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (len_le_zero_of_ν (x := d.pt z s 0) (x' := d.pt 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.s_pos.le) (nu_point_eq_nu_point_zero_frame (W := limitHeightInequalitiesOfSetup d.T d.hn) d.hn d.hτ d.conf hz hu hd h2 e hs)
    (d.T.cls_out _).le ?_) d.s_pos.le
  rw [cls_out, ← sub_mul]
  rfl

theorem depth_mul_rel_le {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.SubobjectUltraproduct)
    (hu : ∀ f, (LimitPlaceIndex.fin (u f)).IsAdmissiblePlace R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (LimitPlaceIndex.fin (u f)).Disj R (.fin (u f')))
    (hz : Adm R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.Tight z) (hK : K ∈ d.Tight 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.l, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.l, γ⟩ ≤ K) :
    (∑ f, (LimitPlaceIndex.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ix (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.pt z 0 (fun β => ω β.l) = d.pt 0 0 fun β => ω β.l := d.pt_inv hz fun _ => .inl zero_le
  have e : (d.w z ⊞ d.pt 0 0 (fun β => ω β.l) : d.T.X) = d.w 0 ⊞ d.pt 0 0 fun β => ω β.l := by
    rw [w, w, ← d.pt_add d.adm₀, ← inv, ← d.pt_add hz]
    exact d.pt_inv hz fun β => (hω β.l).imp (fun h => by simp [h]) And.right
  have hi₀ := d.ip_pt_eq_zero d.adm₀ (fun β => τ β.l) fun β => ω β.l
  have h := Setup.depth_mul_rel_le (d.top d.adm₀) ((d.D_pt d.adm₀ _ _).trans ((BoxCone.ip_comm _ _).trans hi₀)) hi₀.ge
    (d.ray d.adm₀ _) (inv ▸ d.ray hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.s_pos.le⟩) hd
  simp only [fun f => d.scaledLength_cls_eq (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.s_pos]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem σ_lim : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.mostP (𝓝 d.s) := by
  refine (d.T.kappa_tendsto.sqrt.comp R.tendsto_fst_mostPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem exists_seqReducesTo_eval {x : LatticeWord (Atom (Pt IntegerSeq) R.n)} (hx : x.All fun a => Adm R τ a.y ∧ a.Pos) :
    ∃ V, d.T.cls V = x.eval d.val ∧
      d.T.SeqReducesTo V fun p => (x.map (Atom.map (res p.1 _))).eval (atP (d.T.ζ p) (d.E p) (d.σ p)) := by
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

theorem ex : ∀ᶠ p in R.mostP, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ Unif fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.big.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def lw : LimitConfiguration X R τ where
  𝔏 := d.T.SubobjectUltraproduct
  val := d.val
  Tight := d.Tight
  ix := d.ix
  val_inv _ _ _ _ hy h := by simp only [val, d.pt_inv hy fun β => .inl (h β)]
  corner := d.corner
  tight_val := d.tight_val
  tight_sup _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.cls_sup _ _, (h.sup_inf (d.top hz) h').1⟩
  tight_inf _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.cls_inf _ _, (h.sup_inf (d.top hz) h').2.1⟩
  tight_const := d.tight_const
  indexLe _ _ := d.scaledLength_le_depth_mul_rel
  indexTriangle _ _ := d.scaledLength_triangle
  indexSup _ _ _ := d.scaledLength_sup_le
  indexInf _ _ _ := d.scaledLength_inf_le
  con _ _ _ := d.con
  depth_mul_rel_le u g _ ω γ U K hu hd hz hω _ _ := d.depth_mul_rel_le u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  big := d.big
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.exists_seqReducesTo_eval hx
    obtain ⟨V', hV', h'⟩ := d.exists_seqReducesTo_eval hx'
    exact hV ▸ hV' ▸ h.tendsto_rel h'

end Data

theorem liouvilleLimitExists_of_plus {X : ExactnessPredicate} (h : ∀ R : Regime, 0 < R.n → Nonempty (Plus X R)) : LiouvilleLimitExists X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZ⟩ := exists_config₂ R hτ'
  obtain ⟨E, hE⟩ := Regime.exists_hat hZ.1 hZ.indepRes'
  exact ⟨Data.lw ⟨S, hn, hτ', Z, hZ, E, hE⟩⟩

end AbcFoundations.WittJets
