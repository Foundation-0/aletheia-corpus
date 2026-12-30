import GaussianModel.Foundations.Existence.Flags.Basic

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
open scoped symmDiff Classical
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y y' z z' w : Flag α} {a b c s t : ℝ} {f g : Op α}

instance : Monoid (Op α) where
  one := ⟨fun A => A, rfl, fun _ _ => le_rfl⟩
  mul f g := ⟨fun A => f (g A), by simp, fun _ _ => (f.exc_le ..).trans (g.exc_le ..)⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem Op.mul_apply (f g : Op α) (A) : (f * g) A = f (g A) := rfl
@[simp] theorem Op.one_apply (A) : (1 : Op α) A = A := rfl

theorem Op.rk_eq (h : f ⊤ = ⊤) (A) : rk (f A) = rk A := (f.rk_le A).antisymm (by have := f.exc_le ⊤ A; simp only [h, excess_of_ge₂ le_top] at this; linarith)

def Op.toMap (f : Op α) (h : f ⊤ = ⊤) : Map α α := .ofRk f (fun _ _ => f.mono) h (f.rk_eq h)

@[simp] theorem Op.toMap_apply (h A) : f.toMap h A = f A := rfl

theorem push_def (f : Op α) (y t) : push f y t = if t ≤ 0 ∧ f ⊤ ≠ ⊤ then ⊤ else f (y t) := rfl

@[simp] theorem push_apply (p : 0 < t) : push f y t = f (y t) := by simp [push_def, p.not_ge]

theorem push_eq_map (h : f ⊤ = ⊤) (y) : push f y = y.map (f.toMap h) := by ext1; simp [push_def, h]

theorem push_nonneg (f : Op α) (h : 0 ≤ y) : 0 ≤ push f y := const_le_iff.2 (by simp [push_def, step_eq_top h])

@[gcongr] theorem push_mono (f : Op α) (h : y ≤ z) : push f y ≤ push f z := le_def.2 fun t => by simp only [push_def]; split_ifs; exacts [le_rfl, f.mono (h t)]

theorem lawSupportedIn_push (f : Op α) (h : y.LawSupportedIn (Icc 0 b)) (p : 0 ≤ b) : (push f y).LawSupportedIn (Icc 0 b) :=
  lawSupportedIn_Icc_iff₃.2 ⟨push_nonneg f (lawSupportedIn_Icc_iff₃.1 h).1, le_const_iff.2 fun t l => by simp [p.trans_lt l, (lawSupportedIn_Icc_iff.1 h).2 t l]⟩

theorem weight_push (f : Op α) (h : IsWeight y) : IsWeight (push f y) := let ⟨b, p, h⟩ := h.exists_pos; ⟨b, lawSupportedIn_push f h p.le⟩

@[simp] theorem push_one (y : Flag α) : push 1 y = y := by ext1; simp [push_def]

theorem push_mul (f g : Op α) (y) : push (f * g) y = push f (push g y) := by
  ext1 t; by_cases k : g ⊤ = ⊤; · simp [push_def, k]
  have : f (g ⊤) ≠ ⊤ := fun e => k (eq_of_le_of_rk_le le_top (by simpa [e] using f.rk_le (g ⊤)))
  simp only [push_def, Op.mul_apply]; grind

theorem push_smul (f : Op α) (c : ℝ) (y : Flag α) : push f (c • y) = c • push f y := by
  obtain p | p := le_or_gt c 0
  · simp only [Flag.smul_def, max_eq_right p, zero_mul, Flag.comp_const]
    exact ext_pos (push_nonneg f le_rfl) le_rfl fun t p => by simp [p, Flag.zero_apply, p.not_ge]
  · ext1; simp [Flag.smul_apply _ p, push_def, div_le_iff₀ p]

@[simp] theorem push_ind (f : Op α) (A) : push f (ind A) = ind (f A) :=
  ext_pos (push_nonneg f (weight_nonneg (.ind A))) (weight_nonneg (.ind _)) fun t p => by simp [p, ind_apply, p.not_ge, apply_ite f]

theorem in_push {P : α → Prop} (top : P ⊤) (h : ∀ t, P (f (y t))) (t) : P (push f y t) := by rw [push_def]; split_ifs; exacts [top, h t]

theorem map_push {φ : Map α β} (h : φ.IsSpec) {f' : Op β} (e : ∀ A, φ (f A) = f' (φ A)) (y) : (push f y).map φ = push f' (y.map φ) := by
  have : f' ⊤ = ⊤ ↔ f ⊤ = ⊤ := by
    rw [← φ.top, ← e]; exact ⟨fun k => eq_of_le_of_rk_le le_top (by rw [← h.rk_eq, ← k, h.rk_eq]), congrArg φ⟩
  ext1; simp only [map_apply, push_def, apply_ite φ, e, φ.top, Ne, this]

theorem dist_push_le (f : Op α) (y z) : dist (push f y) (push f z) ≤ dist y z :=
  (integrates_dist ..).le (integrates_dist ..) fun t => by simp only [push_def]; split_ifs; exacts [by simp, f.dist_le ..]

@[fun_prop] theorem continuous_push (f : Op α) : Continuous (push f) := (LipschitzWith.mk_one (dist_push_le f)).continuous

theorem mean_push (f : Op α) (h : 0 ≤ y) : (push f y).mean = ∫ t in Ioi 0, rk (f (y t)) :=
  (mean_eq_layers (push_nonneg f h)).2.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun t p => by rw [push_apply p])

theorem pair_push (f : Op α) (h : 0 ≤ y) (z) : pair (push f y) z = ∫ t in Ioi 0, z.meanOn (f (y t)) :=
  (pair_eq_layers (push_nonneg f h) z).2.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun t p => by rw [push_apply p])

theorem mean_push_le (f : Op α) (h : 0 ≤ y) : (push f y).mean ≤ y.mean := (integrates_mean _).le (integrates_mean _) fun t => by
  split_ifs with l; exacts [by simp [step_eq_top h l, rk_le_top], by simpa [not_le.1 l] using f.rk_le _]

theorem dist_push_push (h : 0 ≤ y) (k : 0 ≤ w) (l : ∀ t, dist (f (y t)) (g (y t)) ≤ c * rk (w t)) : dist (push f y) (push g y) ≤ c * w.mean :=
  dist_le_mul_mean (push_nonneg f h) (push_nonneg g h) k fun t p => by simpa [p] using l t

open Nullstellensatz in
theorem push_times [CompleteSpace α] (hy : IsWeight y) (hz : IsWeight z) (hy' : IsWeight y') (hz' : IsWeight z') (sup : ∀ A B, f (A ⊔ B) = f A ⊔ f B)
    (e : ∀ a > 0, ∀ b > 0, f (y a ⊓ z b) = y' a ⊓ z' b) : push f (times y z) = times y' z' := by
  refine le_antisymm (le_of_lt_steps fun s t l => ?_) (times_le hy' hz' fun a p b q => ?_)
  · obtain p | p := le_or_gt s 0; · simp [(hy'.times hz').eq_top p]
    rw [push_apply (p.trans l)]
    exact times_induction hy hz (p := fun X => f X ≤ _) (isClosed_le f.continuous continuous_const) (by simp) (fun _ _ x y => sup .. ▸ sup_le x y) (p.trans l) l
      fun a p b q l => e a p b q ▸ inf_le_times hy' hz' p.le q.le l
  · obtain l | l := le_or_gt (a * b) 0; · simp [(weight_push f (hy.times hz)).eq_top l]
    rw [push_apply l, ← e a (pos_of_mul_pos_left l q) b (pos_of_mul_pos_right l p)]; exact f.mono (inf_le_times hy hz p q le_rfl)

section
variable {A B X Y : α}
attribute [local instance] RankLattice.isModular

theorem idem_sup_ker (h : IsCompl A B) (X) : idem A B X ⊔ B = X ⊔ B := by rw [idem, inf_sup_assoc_of_le _ le_sup_right, h.sup_eq_top, inf_top_eq]

theorem idem_of_le (h : IsCompl A B) (l : X ≤ A) : idem A B X = X := by rw [idem, sup_inf_assoc_of_le _ l, h.symm.inf_eq_bot, sup_bot_eq]

theorem idem_le_iff (h : IsCompl A B) (l : Y ≤ A) : idem A B X ≤ Y ↔ X ≤ Y ⊔ B :=
  ⟨fun k => le_sup_left.trans (idem_sup_ker h X ▸ sup_le_sup_right k B), fun k => (inf_le_inf_right A (sup_le k le_sup_right)).trans_eq (idem_of_le h l)⟩

theorem idem_sup (h : IsCompl A B) (X Y) : idem A B (X ⊔ Y) = idem A B X ⊔ idem A B Y := by
  rw [← idem_of_le h (X := idem A B X ⊔ idem A B Y) (sup_le inf_le_right inf_le_right), idem, idem, sup_sup_distrib_right, sup_sup_distrib_right (idem ..),
    idem_sup_ker h, idem_sup_ker h]

theorem rk_idem (h : IsCompl A B) (X) : rk (idem A B X) = exc X B := by
  have := rk_sup_add_inf (idem A B X) B
  rw [idem_sup_ker h, (h.disjoint.mono_left (a := idem A B X) inf_le_right).eq_bot, rk_bot] at this; unfold exc; linarith

theorem le_idem_sup (h : IsCompl A B) (X) : X ≤ idem A B X ⊔ idem B A X := by
  rw [idem.eq_def B, inf_comm _ B, ← sup_inf_assoc_of_le _ (show idem A B X ≤ _ from inf_le_right.trans le_sup_right), idem_sup_ker h]; simp

end

variable {L L' : Lin} {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {V V' : Set T} {S : Set Site}

section
variable [Ranked L] [Ranked L'] (u : Label L T) {X Y : L.Sub Unit}

theorem cut_apply (V X) : cut u V X = (X ⊔ u Vᶜ) ⊓ u V := rfl
theorem cut_le (V X) : cut u V X ≤ u V := inf_le_right
theorem inf_le_cut (V X) : X ⊓ u V ≤ cut u V X := inf_le_inf_right _ le_sup_left
@[simp] theorem cut_top (V) : cut u V ⊤ = u V := by simp [cut_apply]
@[simp] theorem cut_univ : cut u univ = 1 := Op.ext (funext fun X => by simp [cut_apply])
theorem emb_cut (φ : Emb L L') (V X) : φ (cut u V X) = cut (u.image φ) V (φ X) := by simp [cut_apply]

theorem img_cut (φ : Emb L L') (V) (y : RankOneConstantFlag L) : img φ (push (cut u V) y) = push (cut (u.image φ) V) (img φ y) :=
  map_push (Map.isEmb_ofEmb φ).toIsSpec (emb_cut u φ V) y

theorem cut_map {f : T → U} (m) {V} (h : MeasurableSet V) : cut (u.map f m) V = cut u (f ⁻¹' V) := Op.ext (funext fun X => by simp [cut_apply, h])

variable {u} in
theorem cut_mem {P : Class L} (o : u.In P) (h : P X) : P (cut u V X) := P.inf (P.sup h (o _)) (o _)

variable {u} in
theorem push_cut_mem {P : Class L} {y : RankOneConstantFlag L} (o : u.In P) (h : ∀ t, P (y t)) (t) : P (push (cut u V) y t) := in_push (P := (P ·)) P.top (fun t => cut_mem o (h t)) t

theorem cut_sup (V X Y) : cut u V (X ⊔ Y) = cut u V X ⊔ cut u V Y := by
  by_cases h : MeasurableSet V; exacts [idem_sup (u.isCompl h) .., by simp [cut_apply, u.junk h]]

variable (h : MeasurableSet V) (h' : MeasurableSet V')
include h

theorem rk_cut (X) : rk (cut u V X) = exc X (u Vᶜ) := rk_idem (u.isCompl h) X
theorem cut_of_le (l : X ≤ u V) : cut u V X = X := idem_of_le (u.isCompl h) l
theorem le_cut_sup (X) : X ≤ cut u V X ⊔ cut u Vᶜ X := by simpa [cut_apply, idem] using le_idem_sup (u.isCompl h) X

variable {u} in
theorem cut_of_inv (i : u.Inv X) : cut u V X = X ⊓ u V := by
  refine le_antisymm ((idem_le_iff (u.isCompl h) inf_le_right).2 ((Label.inv_iff.1 i V h).trans ?_)) (inf_le_cut ..)
  exact sup_le_sup (inf_le_inf_left _ fun x m => Lin.Sub.mem_pow.1 m ()) (inf_le_of_right_le fun x m => Lin.Sub.mem_pow.1 m ())

include h'

theorem cut_cut (X) : cut u V (cut u V' X) = cut u (V ∩ V') X := by
  have l : cut u V (cut u V' X) ≤ u (V ∩ V') := ((cut u V).mono (cut_le ..)).trans (by rw [cut_of_inv h (u.in_inv V'), u.inter h h', inf_comm])
  have e {V} (h : MeasurableSet V) X : cut u V X ⊔ u Vᶜ = _ := idem_sup_ker (u.isCompl h) X
  rw [← cut_of_le u (h.inter h') l, cut_apply u (V ∩ V'), cut_apply u (V ∩ V'), compl_inter, u.union h.compl h'.compl, ← sup_assoc, e h, sup_right_comm, e h',
    sup_right_comm, sup_assoc]

theorem cut_le_sup (X) : cut u V X ≤ cut u (V ∩ V') X ⊔ cut u (V \ V') X := by
  simpa [cut_cut, h, h', inter_comm, sdiff_eq] using le_cut_sup u h' (cut u V X)

theorem rk_cut_mono (l : V ⊆ V') (X) : rk (cut u V X) ≤ rk (cut u V' X) := by
  simpa [cut_cut u h h', inter_eq_left.2 l] using (cut u V).rk_le (cut u V' X)

theorem rk_cut_union (X) : rk (cut u (V ∪ V') X) ≤ rk (cut u V X) + rk (cut u V' X) :=
  (rk_mono (cut_le_sup u (h.union h') h X)).trans ((rk_sup_le ..).trans
    (add_le_add (rk_cut_mono u ((h.union h').inter h) h (by grind) X) (rk_cut_mono u ((h.union h').diff h) h' (by grind) X)))

theorem exc_cut_le_rk_cut_symmDiff (X) : exc (cut u V X) (cut u V' X) ≤ rk (cut u (V ∆ V') X) := by
  have m := (h.symmDiff h').compl
  have e : cut u V (X ⊓ u (V ∆ V')ᶜ) = cut u V' (X ⊓ u (V ∆ V')ᶜ) := by
    rw [← cut_of_le u m (inf_le_right (a := X)), cut_cut u h m, cut_cut u h' m, show V ∩ (V ∆ V')ᶜ = V' ∩ (V ∆ V')ᶜ by grind]
  refine (excess_mono₃ le_rfl (e.trans_le (Op.mono _ inf_le_left))).trans ((Op.exc_le ..).trans ?_)
  rw [rk_cut u (h.symmDiff h'), excess_of_ge₂ inf_le_left, excess_eq_rank_sub_rank_inf₂]

end

theorem rk_le_sum_cut [Ranked L] (u : Label L T) {I : Type*} {s : Finset I} {V : I → Set T} (h : ∀ i, MeasurableSet (V i)) (c : ⋃ i ∈ s, V i = univ) (X) :
    rk X ≤ ∑ i ∈ s, rk (cut u (V i) X) := by
  classical
  suffices rk (cut u (⋃ i ∈ s, V i) X) ≤ ∑ i ∈ s, rk (cut u (V i) X) by simpa [c] using this
  clear c
  induction s using Finset.induction with
  | empty => simp [cut_apply]
  | insert i s n ih => grw [Finset.set_biUnion_insert, Finset.sum_insert n, rk_cut_union u (h i) (s.measurableSet_biUnion fun i _ => h i), ih]

variable [Tensor L] {u : Label L T} {X Y : L.Sub Unit} {y z w : RankOneConstantFlag L}

theorem cut_inf_apart (o : u.In (On S)) (x : On S X) (k : On Sᶜ Y) : cut u V (X ⊓ Y) = cut u V X ⊓ Y := by
  by_cases h : MeasurableSet V; swap; · simp [cut_apply, u.junk h]
  have i : cut u V Y = _ := cut_of_inv h (Label.inv_of_indep fun V => (On.indep_compl (o V) k).symm)
  refine le_antisymm (le_inf (Op.mono _ inf_le_left) ((Op.mono _ inf_le_right).trans (i.trans_le inf_le_left))) ?_
  rw [cut_apply, cut_apply, inf_right_comm, (On.indep_compl x k).sup_inf (On.indep_compl (o _) k)]
  exact inf_le_inf_right _ (sup_le_sup_left inf_le_left _)

theorem cut_times [Complete L] (o : u.In (On S)) (hy : IsWeight y) (hz : IsWeight z) (x : ∀ t, On S (y t)) (k : ∀ t, On Sᶜ (z t)) :
    push (cut u V) (times y z) = times (push (cut u V) y) z :=
  push_times hy hz (weight_push _ hy) hz (cut_sup u V) fun a p b _ => by rw [push_apply p, cut_inf_apart o (x a) (k b)]

variable (h : MeasurableSet V) (h' : MeasurableSet V') (o : u.In (On S))
include h o

theorem rk_cut_apart (k : On Sᶜ Y) : rk (cut u V Y) = u.law.real V * rk Y := by
  have i V := (On.indep_compl (o V) k).symm
  rw [cut_of_inv h (Label.inv_of_indep i), (i V).rk_inf, u.rk_eq h, mul_comm]

theorem mean_cut_apart (p : 0 ≤ w) (k : ∀ t, On Sᶜ (w t)) : (push (cut u V) w).mean = u.law.real V * w.mean := by
  simp only [mean_push _ p, rk_cut_apart h o (k _), integral_const_mul, (mean_eq_layers p).2]

include h'

theorem dist_cut_le (l : X ≤ Y) (k : On Sᶜ Y) : dist (cut u V X) (cut u V' X) ≤ 2 * u.law.real (V ∆ V') * rk Y := by
  have := (rk_mono ((cut u _).mono l)).trans_eq (rk_cut_apart (h.symmDiff h') o k)
  linarith [dist_eq_excess_add_excess (cut u V X) (cut u V' X), exc_cut_le_rk_cut_symmDiff u h h' X, symmDiff_comm V V' ▸ exc_cut_le_rk_cut_symmDiff u h' h X]

theorem dist_push_cut_le (p : 0 ≤ y) (l : y ≤ w) (k : ∀ t, On Sᶜ (w t)) : dist (push (cut u V) y) (push (cut u V') y) ≤ 2 * u.law.real (V ∆ V') * w.mean :=
  dist_push_push p (p.trans l) fun t => dist_cut_le h h' o (l t) (k t)

end GaussianFoundations.Existence.Flags
