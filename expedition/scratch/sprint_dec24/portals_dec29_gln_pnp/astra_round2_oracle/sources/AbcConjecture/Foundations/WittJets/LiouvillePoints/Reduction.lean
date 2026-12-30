module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.LocalLength
public import AbcConjecture.Foundations.Heights.Transfer.Reduction
import AbcConjecture.Foundations.Places.FiltrationHeights.Local
import AbcConjecture.Foundations.Places.BitsToNames.NormalLaws
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Preliminaries.Filtrations.SublatticeCone

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone ValLat

namespace Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubobjectSeq}
variable {V V' : S.SubobjectFamilyModPrime} {w : S.ResidueFiltrationFamily}

private theorem val_red (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.reduction_length P U

private theorem val_red_sup_sub_le (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.Word U) (h' : S.A.Word U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.supDef P U U' := by
  have fin := Arith.tauAtE_ne_top P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (Arith.word_osum_of_word h h'))
  have cast : ∀ (K : Type) [CommRing K],
      intCastMatrix₂ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.red_map P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (Arith.subDirectSum U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FiniteLengthSystem.toReal_rel_of_le le, ← Arith.tauAt_eq, ← Arith.supDef_eq] at bound
  simpa only [Arith.subDirectSum, cast, S.A.red_oplus, PP.Sub.map_fromCols, PP.Sub.map_one, FiniteLengthSystem.val_eq_length] using bound

theorem d1_red_sup (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.Word U) (h' : S.A.Word U') :
    d1 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.supDef P U U' ∧
    d1 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.supDef P U U' := by
  have bound := val_red_sup_sub_le P h h'
  rw [d1_comm, d1_of_le ((S.A.red P).mono.le_map_sup U U'), d1_of_le ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := modular U U'
  have below := modular (S.A.red P U) (S.A.red P U')
  simp only [val_red] at bound below ⊢
  linarith

private theorem Tm.sum_supDef_le_pow (h : S.Tm T) (h' : S.Tm T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.supDef P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_iota h').eventually_le_const (lt_add_one _), TameOperations.one_le_lam S, TameOperations.one_le_J R,
    R.hU S.lam_le, (R.hJ.mono_left R.hU).eventually_ge_atTop (S.iota T T' + 1)] with i hi one hJ range big s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.supDef P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.supDef P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.iota T T' + 1) * (S.lam i * R.J i) := (sum_supDef_le (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJ (by norm_num)

private theorem Tm.tendsto_supDef (h : S.Tm T) (h' : S.Tm T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.supDef p.2 (T p.1) (T' p.1)) R.mostP (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.supDef P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hJ.mono_left R.hU).comp R.tendsto_fst_mostPrimes)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.mostPrimes_le_of_sum_le _ (.of_forall nonneg) (h.sum_supDef_le_pow h')) (tendsto_const_nhds.div_atTop top)

private theorem d1_sup_sup_le {L : Type*} [Lattice L] [ValLat L] (a a' b b' : L) :
    d1 (a ⊔ a') (b ⊔ b') ≤ d1 a b + d1 a' b' := by
  have right := d1_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [d1_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), d1_sup_le a b a']

private theorem d1_inf_inf_le {L : Type*} [Lattice L] [ValLat L] (a a' b b' : L) :
    d1 (a ⊓ a') (b ⊓ b') ≤ d1 a b + d1 a' b' := by
  have right := d1_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [d1_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), d1_inf_le a b a']

theorem SeqReducesTo.sup (h : S.SeqReducesTo T V) (h' : S.SeqReducesTo T' V') : S.SeqReducesTo (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.sup h'.tm, squeeze_zero (fun _ => d1_nonneg _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_supDef h'.tm).add (h.near.add h'.near))⟩
  exact (d1_triangle _ _ _).trans
    (add_le_add (d1_red_sup p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (d1_sup_sup_le _ _ _ _))

theorem SeqReducesTo.inf (h : S.SeqReducesTo T V) (h' : S.SeqReducesTo T' V') : S.SeqReducesTo (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.inf h'.tm, squeeze_zero (fun _ => d1_nonneg _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_supDef h'.tm).add (h.near.add h'.near))⟩
  exact (d1_triangle _ _ _).trans
    (add_le_add (d1_red_sup p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (d1_inf_inf_le _ _ _ _))

private theorem tendsto_val_red (T : S.SubobjectSeq) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.mostP (𝓝 (val (S.cls T))) :=
  ((S.ultra.tendsto_val T).comp R.tendsto_fst_mostPrimes).congr fun p => (val_red p.2 _).symm

private theorem SeqReducesTo.tendsto_val (h : S.SeqReducesTo T V) : Tendsto (fun p => val (V p)) R.mostP (𝓝 (val (S.cls T))) :=
  (tendsto_val_red T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le _ _) h.near)

theorem SeqReducesTo.tendsto_rel (h : S.SeqReducesTo T V) (h' : S.SeqReducesTo T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.mostP (𝓝 (rel (S.cls T) (S.cls T'))) := by
  simp only [rel_eq_sup, ← cls_sup]
  exact (h.sup h').tendsto_val.sub h'.tendsto_val

private theorem lam_pos : ∀ᶠ p in R.mostP, (0 : ℝ) < S.lam p.1 :=
  R.tendsto_fst_mostPrimes.eventually ((TameOperations.lam_top S).eventually_gt_atTop 0)

private theorem tendsto_level (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((TameOperations.lam_top S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem Near.tendsto_rel_step {w' : S.ResidueFiltrationFamily} (e : S.Near w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.mostP (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.mostP (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.mostP (𝓝 0) := by
  have gap := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div gap (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => rel_nonneg _ _) ?_ lim
  filter_upwards [gap.eventually_const_lt (sub_pos.2 lt), lam_pos (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have cheb := Fil.rel_step_le (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at cheb
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section Squeeze
variable (h : S.Red x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.mostP (𝓝 β))
include h hb

private theorem Red.tendsto_rel_of_le (lt : β < γ) (hT : S.cls T ≤ (S.emb x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.mostP (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.ultra.cls_le_cls.1 (hT.trans (Rep.step_le_cls hy (tendsto_level c) high))).comp R.tendsto_fst_mostPrimes
  have second := Near.tendsto_rel_step e ((tendsto_level c).comp R.tendsto_fst_mostPrimes) hb low
  refine squeeze_zero (fun _ => rel_nonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle _ _ _).trans (add_le_add (rel_map_le (S.A.red p.2).mono (val_red p.2) _ _) le_rfl)

private theorem Red.tendsto_rel_of_ge (lt : γ < β) (hT : (S.emb x).step γ ≤ S.cls T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.mostP (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := Near.tendsto_rel_step (Near.symm e) hb ((tendsto_level γ).comp R.tendsto_fst_mostPrimes) lt
  have second := (S.ultra.cls_le_cls.1 ((Rep.cls_step_le hy (tendsto_level γ) le_rfl).trans hT)).comp R.tendsto_fst_mostPrimes
  refine squeeze_zero (fun _ => rel_nonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle _ _ _).trans (add_le_add le_rfl (rel_map_le (S.A.red p.2).mono (val_red p.2) _ _))

private theorem Red.val_step_le (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.mostP (𝓝 G)) : val ((S.emb x).step γ) ≤ G := by
  have lim := hG.add (h.tendsto_rel_of_le hb lt (S.cls_out _).le)
  rw [add_zero] at lim
  rw [← S.cls_out ((S.emb x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendsto_val_red _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((val_sub_val _ _).trans_le (sub_le_self _ (rel_nonneg _ _)))

private theorem Red.le_val_step (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.mostP (𝓝 G)) : G ≤ val ((S.emb x).step γ) := by
  have lim := (tendsto_val_red (S.out ((S.emb x).step γ))).add (h.tendsto_rel_of_ge hb lt (S.cls_out _).ge)
  rw [add_zero, S.cls_out] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((val_sub_val _ _).trans_le (sub_le_self _ (rel_nonneg _ _)))

end Squeeze

private theorem eventually_rel_red_lt {ε : ℝ} (h : rel (S.cls T) (S.cls T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.mostP (𝓝 0)) :
    ∀ᶠ p in R.mostP, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.ultra.tendsto_rel T T').comp R.tendsto_fst_mostPrimes).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (rel_map_le (S.A.red p.2).mono (val_red p.2) _ _) le_rfl).trans_lt hp

theorem Red.seqReducesTo_step (h : S.Red x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.emb x).step c)) β) (hT : S.Tm T)
    (e : S.cls T = (S.emb x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.mostP (𝓝 β)) :
    S.SeqReducesTo T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.emb x).step c) ((S.emb x).step a) =
      val ((S.emb x).step c) - val ((S.emb x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.emb x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [d1_eq]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, near, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.cls T) (S.cls (S.out ((S.emb x).step γ))) < ε := by
      rw [e, S.cls_out, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_rel_red_lt small (h.tendsto_rel_of_le hb lt (S.cls_out _).le)] with p hp
    exact (rel_triangle _ _ _).trans_lt hp
  ·
    obtain ⟨γ, near, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.cls (S.out ((S.emb x).step γ))) (S.cls T) < ε := by
      rw [e, S.cls_out, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_rel_red_lt small (h.tendsto_rel_of_ge hb lt (S.cls_out _).ge)] with p hp
    exact (rel_triangle _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem val_step_of_normal {L : Type*} [RkLat L] {y : Fil L} {d t : ℝ} (pos : 0 < t)
    (law : y.law = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = normalTail (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← Fil.law_Ici, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, normalTail]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem Red.continuous_step (h : S.Red x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.mostP, (w p).law = ProbabilityTheory.gaussianReal 0 (HCone.nrm (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.emb x).step c) := by
  have ne : nrm x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (normalTail (nrm x)) := continuous_iff_continuousAt.2 fun c =>
    (BitsToIndicesExtension.continuousAt_normalTail ne c).comp (f := fun c => (nrm x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.mostP (𝓝 c) :=
    fun c => (tendsto_level c).comp R.tendsto_fst_mostPrimes
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.mostP (𝓝 (normalTail (nrm x) c)) := fun c => by
    refine ((BitsToIndicesExtension.continuousAt_normalTail ne c).tendsto.comp (h.tendsto_nrm.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, lam_pos (S := S)] with p law pos
    exact (val_step_of_normal pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.le_val_step (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.val_step_le (level c) hc (lim c)

end Setup
end AbcFoundations.Heights
