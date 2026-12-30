module

public import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLattice
import AbcConjecture.Foundations.HadamardValuedLattices.LatticeUltraproduct.TwoChains

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace ValLat
variable {L : Type*} [Lattice L] [ValLat L]
theorem isModularLattice : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := modular (x ⊔ y) z
  have e₂ := modular y z
  have e₃ := modular x (y ⊓ z)
  have e₄ := modular x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) instIsModularLattice : IsModularLattice L := isModularLattice
theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem eq_of_le_of_val_le {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem rel_nonneg (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (val_mono inf_le_left)
theorem rel_eq_sup (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [modular a b]
theorem rel_of_le {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem le_of_rel {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (sub_nonpos.1 h))
theorem rel_mono_left {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_sup, rel_eq_sup]; exact sub_le_sub_right (val_mono (sup_le_sup_right h b)) _
theorem rel_anti_right (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (val_mono (inf_le_inf_left a h)) _
theorem rel_inf_le (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := rel_mono_left (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem rel_sup_le (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := rel_anti_right a (le_sup_left : b ≤ b ⊔ c)
  rwa [rel_eq_sup, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← rel_eq_sup] at this
theorem rel_triangle (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := rel_inf_le b c a
  have h₂ := val_mono (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem rel_sup_left_le (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := rel_triangle (a ⊔ a') (b ⊔ a') b
  have h₁ := rel_sup_le a b a'
  have h₂ := rel_sup_le a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem rel_inf_right_le (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := rel_triangle a (a ⊓ b') (b ⊓ b')
  have h₁ := rel_inf_le a b b'
  have h₂ := rel_inf_le a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem d1_eq (a b : L) : d1 a b = rel a b + rel b a := by
  rw [rel_eq_sup a b, rel, d1, inf_comm b a]; ring
theorem d1_nonneg (a b : L) : 0 ≤ d1 a b := sub_nonneg.2 (val_mono inf_le_sup)
theorem d1_of_le {a b : L} (h : a ≤ b) : d1 a b = val b - val a := by rw [d1, sup_eq_right.2 h, inf_eq_left.2 h]
theorem val_sub_val (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem abs_val_sub_le (a b : L) : |val a - val b| ≤ d1 a b := by
  rw [d1_eq, val_sub_val, abs_le]; constructor <;> linarith [rel_nonneg a b, rel_nonneg b a]
theorem d1_sup_le (a b c : L) : d1 (a ⊔ c) (b ⊔ c) ≤ d1 a b := by
  rw [d1_eq, d1_eq]; exact add_le_add (rel_sup_le ..) (rel_sup_le ..)
theorem d1_inf_le (a b c : L) : d1 (a ⊓ c) (b ⊓ c) ≤ d1 a b := by
  rw [d1_eq, d1_eq]; exact add_le_add (rel_inf_le ..) (rel_inf_le ..)
theorem rel_map_le {L' : Type*} [Lattice L'] [ValLat L'] {f : L → L'} (hf : Monotone f)
    (hv : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, hv, ← hv (a ⊓ b)]; exact sub_le_sub_left (val_mono (hf.map_inf_le a b)) _
theorem d1_map_le {L' : Type*} [Lattice L'] [ValLat L'] {f : L → L'} (hf : Monotone f)
    (hv : ∀ a, val (f a) = val a) (a b : L) : d1 (f a) (f b) ≤ d1 a b := by
  rw [d1_eq, d1_eq]; exact add_le_add (rel_map_le hf hv a b) (rel_map_le hf hv b a)
theorem d1_self (a : L) : d1 a a = 0 := by simp [d1]
theorem d1_comm (a b : L) : d1 a b = d1 b a := by rw [d1, d1, sup_comm, inf_comm]
theorem d1_triangle (a b c : L) : d1 a c ≤ d1 a b + d1 b c := by
  simp only [d1_eq]; linarith [rel_triangle a b c, rel_triangle c b a]
theorem eq_of_d1 {a b : L} (h : d1 a b = 0) : a = b := by
  rw [d1_eq] at h
  exact le_antisymm (le_of_rel (by linarith [rel_nonneg b a])) (le_of_rel (by linarith [rel_nonneg a b]))
@[reducible] def metric : MetricSpace L where
  dist := d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle
  eq_of_dist_eq_zero := eq_of_d1
private theorem rel_of_ge {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem rel_le_d1 (a b : L) : rel a b ≤ d1 a b := by linarith [d1_eq a b, rel_nonneg b a]
private theorem directed_isLUB {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a has hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, has 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', he', h₁, h₂⟩ := hs e he _ (has (n + 1))
      exact ⟨e', he', (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (val_mono hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have hbM : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => val_mono (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => le_of_rel (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => le_of_rel (ge_of_tendsto' h0 fun n => ?_)⟩, hbM ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (has n)
    calc rel x b ≤ rel e (a n) := (rel_anti_right x (hab n)).trans (rel_mono_left h₁ _)
      _ ≤ M - val (a n) := (rel_of_ge h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (rel_anti_right b (hy (has n))).trans (by rw [rel_of_ge (hab n), hbM])
private theorem exists_tail_join (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (rel_anti_right (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [rel_eq_sup, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have hub : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, hv⟩ := directed_isLUB (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, hub⟩
  refine ⟨b, ?_, hv.2 hub⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem exists_lim_of_fast (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → d1 (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => d1 (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    exists_tail_join _ (by positivity) fun k =>
      (rel_le_d1 ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb hv using hb
  have hub : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((abs_val_sub_le (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [val_mono (hub n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => d1_nonneg ..) (fun n => ?_) h0⟩
  have h₁ := d1_triangle (u n) (b n) x
  rw [d1_of_le (hub n), d1_comm (b n), d1_of_le (hx n)] at h₁
  linarith [hv n]
theorem complete : @CompleteSpace L (metric (L := L)).toUniformSpace := by
  let := metric (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := exists_lim_of_fast u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem exists_isLUB {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := directed_isLUB hs ne hb
@[reducible] private def dual : ValLat Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  modular a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [modular (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem exists_isGLB {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, hv⟩ := @exists_isLUB Lᵒᵈ _ dual s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => val_mono (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (hv.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem exists_lim (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, d1 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => d1 (a n) b) atTop (𝓝 0) := by
  let := metric (L := L)
  have := complete (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem le_of_tendsto_d1 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => d1 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => d1 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := rel_triangle x (a i) y
  have h₂ := (rel_mono_left hi y).trans (rel_le_d1 ..)
  linarith [rel_le_d1 x (a i), d1_comm x (a i)]
theorem exists_isLUB_of_bounded [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exists_isLUB mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => val_mono le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem exists_isGLB_of_bounded [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @exists_isLUB_of_bounded Lᵒᵈ _ dual _ s
def cl (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, d1 a b < ε}
theorem subset_cl (s : Set L) : s ⊆ cl s := fun a ha ε hε => ⟨a, ha, by rwa [d1_self]⟩
theorem cl_cl (s : Set L) : cl (cl s) = cl s := by
  refine (subset_cl _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [d1_triangle a b c]⟩
theorem cl_sup {s : Set L} (h : SupClosed s) : SupClosed (cl s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := d1_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [d1_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), d1_sup_le a a' b]
theorem cl_inf {s : Set L} (h : InfClosed s) : InfClosed (cl s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := d1_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [d1_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), d1_inf_le a a' b]
end ValLat

namespace RkLat
@[reducible] def ofValLat (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ValLat L] (h : val (⊥ : L) = 0) :
    RkLat L where
  __ := i
  __ := j
  sSup s := (ValLat.exists_isLUB_of_bounded s).choose
  sInf s := (ValLat.exists_isGLB_of_bounded s).choose
  isLUB_sSup s := (ValLat.exists_isLUB_of_bounded s).choose_spec
  isGLB_sInf s := (ValLat.exists_isGLB_of_bounded s).choose_spec
  toValLat := v
  val_bot := h
variable {L : Type*} [RkLat L]
theorem val_nonneg (a : L) : 0 ≤ val a := val_bot (L := L) ▸ ValLat.val_mono bot_le
theorem val_le_mass (a : L) : val a ≤ mass L := ValLat.val_mono le_top
theorem mass_nonneg : 0 ≤ mass L := val_nonneg ⊤
theorem eq_bot_of_val {a : L} (h : val a ≤ 0) : a = ⊥ := (ValLat.eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm
theorem eq_top_of_val {a : L} (h : mass L ≤ val a) : a = ⊤ := ValLat.eq_of_le_of_val_le le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUB_val_iSup (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hv⟩ := ValLat.exists_isLUB h.directedOn_range (Set.range_nonempty a)
    ⟨mass L, Set.forall_mem_image.2 fun x _ => val_le_mass x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at hv
theorem isGLB_val_iInf (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hv⟩ := ValLat.exists_isGLB h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => val_nonneg x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at hv
omit [Nonempty ι] in
private theorem nonpos_of_le_mul {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem map_iSup_aux {L' : Type*} [RkLat L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hv : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := isLUB_val_iSup h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (ValLat.eq_of_le_of_val_le hf.le_map_iSup (sub_nonpos.1 (nonpos_of_le_mul hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (ValLat.val_mono (le_iSup (fun i => f (a i)) i)) _).trans (hv _ _ (le_iSup a i))
private theorem map_iInf_aux {L' : Type*} [RkLat L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hv : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := isGLB_val_iInf h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine ValLat.eq_of_le_of_val_le hf.map_iInf_le (sub_nonpos.1 (nonpos_of_le_mul hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (ValLat.val_mono (iInf_le (fun i => f (a i)) i)) _).trans (hv _ _ (iInf_le a i))
theorem inf_iSup_of_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine map_iSup_aux (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ValLat.rel_inf_le x y b
  rw [ValLat.rel_of_ge (inf_le_inf_right b hxy), ValLat.rel_of_ge hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem sup_iInf_of_directed (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine map_iInf_aux (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ValLat.rel_sup_le x y b
  rw [ValLat.rel_of_ge (sup_le_sup_right hxy b), ValLat.rel_of_ge hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem map_iSup_of_directed {L' : Type*} [RkLat L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hv : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := map_iSup_aux hf hv h
theorem map_iInf_of_directed {L' : Type*} [RkLat L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hv : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := map_iInf_aux hf hv h
end Directed
theorem tendsto_val_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => ValLat.val_mono (h hij)) (isLUB_val_iSup h.directed_le)
theorem tendsto_val_iInf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => ValLat.val_mono (h hij)) (isGLB_val_iInf h.directed_ge)
theorem exists_finset_sup {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (isLUB_val_iSup mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [ValLat.val_mono hle]⟩
theorem exists_finset_inf {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (isGLB_val_iInf anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [ValLat.val_mono hle]⟩
theorem icc_up {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendsto_val_iSup (a := fun n => (c n).1) h).sub_const _⟩
theorem icc_down {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendsto_val_iInf (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def iccVal (b a : L) : ValLat (Set.Icc b a) where
  val c := val c.1 - val b
  modular c d := by
    have := ValLat.modular c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (ValLat.strict (L := L) h) _
  up c h _ := icc_up c h
  down c h _ := icc_down c h
instance instIcc (b a : L) [Fact (b ≤ a)] : RkLat (Set.Icc b a) :=
  @ofValLat (Set.Icc b a) _ _ (iccVal b a) (sub_self (val b))
theorem val_icc {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end RkLat

theorem twoChains {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := LatticeUltraproduct.sup_inf_sup hx hy s t

end AbcFoundations
