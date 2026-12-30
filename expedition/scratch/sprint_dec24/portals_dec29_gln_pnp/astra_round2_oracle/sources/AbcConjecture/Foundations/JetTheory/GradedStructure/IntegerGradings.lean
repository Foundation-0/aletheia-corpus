module

public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages
import AbcConjecture.Foundations.HarderNarasimhan.GradingTails.Tails

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def im (f : M.toPP.defEnd) : M.Sub Unit := PP.Sub.mapEnd f ⊤
def Stab (f : M.toPP.defEnd) (S : M.Sub Unit) : Prop := S.mapEnd f ≤ S
theorem length_mapEnd_unit (u : M.toPP.defEndˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    FiniteLengthSystem.lg (M := M) (S.mapEnd u.1) = FiniteLengthSystem.lg S := by
  obtain ⟨φ, hφ, h⟩ := FiniteLengthSystem.exists_unitHom u
  rw [← h, hφ ι S]
theorem exists_autHom (u : M.toPP.defEndˣ) : ∃ φ : M.toPP.Hom M.toPP,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.mapEnd u.1 := PP.exists_unitHom u
def autHom (u : M.toPP.defEndˣ) : M.toPP.Hom M.toPP := (exists_autHom u).choose
theorem autHom_app (u : M.toPP.defEndˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (autHom u).app ι S = S.mapEnd u.1 :=
  (exists_autHom u).choose_spec ι S
theorem length_autHom (u : M.toPP.defEndˣ) (S : M.Sub Unit) : FiniteLengthSystem.lg (M := M) ((autHom u).app Unit S) = FiniteLengthSystem.lg S := by
  rw [autHom_app, length_mapEnd_unit]
def autFiltration (u : M.toPP.defEndˣ) (x : M.F) : M.F := FiniteLengthSystem.mapFiltration₂ (autHom u) (length_autHom u) x
theorem autFiltration_step (u : M.toPP.defEndˣ) (x : M.F) (a : ℝ) : (autFiltration u x).step a = (x.step a).mapEnd u.1 :=
  autHom_app u Unit _
theorem autFiltration_mul (u u' : M.toPP.defEndˣ) (x : M.F) : autFiltration (u * u') x = autFiltration u (autFiltration u' x) :=
  Fil.ext (funext fun a => by simp only [autFiltration_step, Units.val_mul, PP.Sub.mapEnd_mul])
theorem autFiltration_box (u : M.toPP.defEndˣ) (x y : M.F) : autFiltration u (x ⊞₂ y) = autFiltration u x ⊞₂ autFiltration u y := FiniteLengthSystem.mapFiltration_box _ _ x y
theorem autFiltration_smul (u : M.toPP.defEndˣ) (c : ℝ≥0) (x : M.F) : autFiltration u (c • x) = c • autFiltration u x := FiniteLengthSystem.mapFiltration_smul₂ _ _ c x
theorem inner_autF_autF (u : M.toPP.defEndˣ) (x y : M.F) : ip (autFiltration u x) (autFiltration u y) = ip x y := FiniteLengthSystem.product_mapF _ _ x y
theorem autFiltration_eq_of_stable {u : M.toPP.defEndˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : autFiltration u x = x :=
  Fil.ext (funext fun a => (autFiltration_step u x a).trans (FiniteLengthSystem.eq_of_le_of_length_le₂ (h a) (length_mapEnd_unit u _).ge))

section Calculus
variable {e f g : M.toPP.defEnd} {S : M.Sub Unit}
theorem im_mul (f g : M.toPP.defEnd) : im (f * g) = (im g).mapEnd f := PP.Sub.mapEnd_mul f g ⊤
theorem im_mul_le (f g : M.toPP.defEnd) : im (f * g) ≤ im f := PP.Sub.mapEnd_mul_top_le f g
theorem im_add_le (f g : M.toPP.defEnd) : im (f + g) ≤ im f ⊔ im g := PP.Sub.mapEnd_add_le f g ⊤
theorem im_eq_bot : im f = ⊥ ↔ f = 0 := PP.Sub.mapEnd_top_eq_bot
theorem im_le_iff (he : e * e = e) : im f ≤ im e ↔ e * f = f := PP.Sub.mapEnd_top_le_iff he
theorem mapEnd_le_im (f : M.toPP.defEnd) (S : M.Sub Unit) : S.mapEnd f ≤ im f := PP.Sub.mapEnd_mono f le_top
theorem length_im_eq_rank (f : M.toPP.defEnd) : FiniteLengthSystem.lg (im f) = FiniteLengthSystem.rk f := rfl

theorem Stab.zero (S : M.Sub Unit) : Stab 0 S := (PP.Sub.mapEnd_zero S).trans_le bot_le
theorem Stab.one (S : M.Sub Unit) : Stab 1 S := (PP.Sub.mapEnd_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (PP.Sub.mapEnd_mul f g S).trans_le ((PP.Sub.mapEnd_mono f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (PP.Sub.mapEnd_add_le f g S).trans (sup_le hf hg)
theorem Stab.sub (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (PP.Sub.mapEnd_sub_le f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (PP.Sub.mapEnd_smul_le c f S).trans hf
theorem Stab.sum {J : Type*} {s : Finset J} {a : J → M.toPP.defEnd} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := PP.Sub.mapEnd_sum_le h

theorem eq_zero_of_rk_le {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, FiniteLengthSystem.rk f ≤ r n) : f = 0 :=
  FiniteLengthSystem.rk_eq_zero.1 (le_antisymm (ge_of_tendsto hr h) (FiniteLengthSystem.rk_nonneg f))
end Calculus

structure IntGrading (M : FiniteLengthSystem.{0} K) where
  π : ℤ → M.toPP.defEnd
  idem : ∀ i, π i * π i = π i
  orth : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, im (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteLengthSystem.lg (im (π i))
namespace IntGrading
variable (G : IntGrading M)
def ge (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, im (G.π l)
def lt (i : ℤ) : M.Sub Unit := ⨆ l < i, im (G.π l)
def Bdd (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem π_mul_π (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.orth i j h]

theorem sum_mul_π (a : ℤ → M.toPP.defEnd) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.orth j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_π_mul_π {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mul_π 1 hi

theorem sum_π_mul_sum_π {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_π_mul_π (h hi)

theorem tendsto_rk_one_sub : Tendsto (fun s : Finset ℤ => FiniteLengthSystem.rk (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.sum_π_mul_sum_π subset_rfl
  have mono : Monotone fun s : Finset ℤ => im (∑ i ∈ s, G.π i) := fun s t h =>
    (im_le_iff (idem t)).2 (G.sum_π_mul_sum_π h)
  have top : ⨆ s : Finset ℤ, im (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (RkLat.tendsto_val_iSup mono).const_sub M.mass
  rw [top, FiniteLengthSystem.val_eq_length, ← FiniteLengthSystem.mass, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (FiniteLengthSystem.length_add_of_isCompl (PP.Sub.isCompl_of_idem (idem s))).symm

theorem summable_length_piece : Summable fun i : ℤ => FiniteLengthSystem.lg (im (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (FiniteLengthSystem.length_nonneg₃ _)]
  exact le_mul_of_one_le_left (FiniteLengthSystem.length_nonneg₃ _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem summable_sq (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * FiniteLengthSystem.lg (im (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summable_length_piece.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (FiniteLengthSystem.length_nonneg₃ _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (FiniteLengthSystem.length_nonneg₃ _)

theorem im_eq_iSup (f : M.toPP.defEnd) : im f = ⨆ i, im (f * G.π i) := by
  simp only [im_mul, ← FiniteLengthSystem.mapEnd_iSup, G.total]
  rfl

theorem ext_right {f g : M.toPP.defEnd} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← im_eq_bot, G.im_eq_iSup]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, im_eq_bot]

theorem ext_left {f g : M.toPP.defEnd} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (eq_zero_of_rk_le G.tendsto_rk_one_sub (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (FiniteLengthSystem.rk_mul_le _ _).1

theorem exists_sum (a : ℤ → M.toPP.defEnd) : ∃ u : M.toPP.defEnd, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := FiniteLengthSystem.exists_tsum (fun i => a i * G.π i)
    (G.summable_length_piece.of_nonneg_of_le (fun _ => FiniteLengthSystem.rk_nonneg _) fun i => (FiniteLengthSystem.rk_mul_le _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (eq_zero_of_rk_le hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sum_mul_π a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (FiniteLengthSystem.rk_mul_le _ _).1

def fn (f : ℤ → K) : M.toPP.defEnd := (G.exists_sum fun i => f i • 1).choose
theorem fn_mul_π (f : ℤ → K) (i : ℤ) : G.fn f * G.π i = f i • G.π i := by
  rw [fn, (G.exists_sum fun i => f i • 1).choose_spec i, smul_one_mul]
theorem π_mul_fn (f : ℤ → K) (i : ℤ) : G.π i * G.fn f = f i • G.π i := G.ext_right fun j => by
  rw [mul_assoc, fn_mul_π, mul_smul_comm, smul_mul_assoc, π_mul_π]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem fn_mul (f g : ℤ → K) : G.fn (f * g) = G.fn f * G.fn g := G.ext_right fun i => by
  rw [mul_assoc, fn_mul_π, fn_mul_π, mul_smul_comm, fn_mul_π, smul_smul, Pi.mul_apply, mul_comm]
theorem fn_add (f g : ℤ → K) : G.fn (f + g) = G.fn f + G.fn g := G.ext_right fun i => by
  rw [add_mul, fn_mul_π, fn_mul_π, fn_mul_π, Pi.add_apply, add_smul]
theorem fn_smul (c : K) (f : ℤ → K) : G.fn (c • f) = c • G.fn f := G.ext_right fun i => by
  rw [smul_mul_assoc, fn_mul_π, fn_mul_π, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem fn_one : G.fn 1 = 1 := G.ext_right fun i => by rw [fn_mul_π, Pi.one_apply, one_smul, one_mul]

theorem stab_of_blocks' {f : M.toPP.defEnd} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine FiniteLengthSystem.le_of_le_sup_small (l := atTop) (T := fun s => im ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => FiniteLengthSystem.length_nonneg₃ _) (fun s => ?_)
      (by simpa using G.tendsto_rk_one_sub.add G.tendsto_rk_one_sub)
    exact (FiniteLengthSystem.rk_add_le _ _).trans (add_le_add (FiniteLengthSystem.rk_mul_le _ _).1 (FiniteLengthSystem.rk_mul_le _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.sum fun j _ => Stab.sum fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (PP.Sub.mapEnd_add_le _ _ S).trans (sup_le_sup block (mapEnd_le_im _ S))

theorem stab_of_blocks {f : M.toPP.defEnd} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (_hS : ∀ i, Stab (G.π i) S) : Stab f S := G.stab_of_blocks' h

theorem stab_fn {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.fn f) S :=
  G.stab_of_blocks' fun i j => by rw [π_mul_fn]; exact ((hS i).smul _).mul (hS j)

def pr (s : Set ℤ) : M.toPP.defEnd := G.fn (s.indicator 1)

open Classical in
theorem proj_mul_piece (s : Set ℤ) (i : ℤ) : G.pr s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [pr, fn_mul_π, Set.indicator_apply]
  split_ifs <;> simp

theorem proj_mul_proj_eq_inter (s t : Set ℤ) : G.pr s * G.pr t = G.pr (s ∩ t) := by rw [pr, pr, pr, ← fn_mul, Set.inter_indicator_one]
theorem proj_mul_self₂ (s : Set ℤ) : G.pr s * G.pr s = G.pr s := by rw [proj_mul_proj_eq_inter, Set.inter_self]
theorem one_sub_proj_eq_compl (s : Set ℤ) : 1 - G.pr s = G.pr sᶜ := by
  rw [sub_eq_iff_eq_add, pr, pr, ← fn_add, Set.indicator_compl_add_self, fn_one]
theorem proj_singleton (i : ℤ) : G.pr {i} = G.π i := G.ext_right fun j => by
  rw [proj_mul_piece, π_mul_π]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem proj_Ici_sub_proj_Ici_succ (i : ℤ) : G.pr (Set.Ici i) - G.pr (Set.Ici (i + 1)) = G.π i := by
  rw [← G.proj_singleton, sub_eq_iff_eq_add, pr, pr, pr, ← fn_add, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem mapEnd_im_proj (f : M.toPP.defEnd) (s : Set ℤ) : (im (G.pr s)).mapEnd f = ⨆ l ∈ s, im (f * G.π l) := by
  rw [← im_mul, G.im_eq_iSup]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, proj_mul_piece]
  split_ifs with h <;> simp [h, im_eq_bot]

theorem im_proj₂ (s : Set ℤ) : im (G.pr s) = ⨆ l ∈ s, im (G.π l) := by
  simpa only [PP.Sub.mapEnd_one, one_mul] using G.mapEnd_im_proj 1 s
theorem ge_eq (i : ℤ) : G.ge i = im (G.pr (Set.Ici i)) := (G.im_proj₂ _).symm
theorem lt_eq (i : ℤ) : G.lt i = im (G.pr (Set.Iio i)) := (G.im_proj₂ _).symm
theorem antitone_ge : Antitone G.ge := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem monotone_lt : Monotone G.lt := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem im_π_le_ge {i l : ℤ} (h : i ≤ l) : im (G.π l) ≤ G.ge i := le_iSup₂_of_le l h le_rfl
theorem im_π_le_lt {i l : ℤ} (h : l < i) : im (G.π l) ≤ G.lt i := le_iSup₂_of_le l h le_rfl

theorem isCompl (i : ℤ) : IsCompl (G.ge i) (G.lt i) := by
  rw [ge_eq, lt_eq, ← Set.compl_Ici, ← one_sub_proj_eq_compl]
  exact PP.Sub.isCompl_of_idem (G.proj_mul_self₂ _)

theorem mapEnd_ge (f : M.toPP.defEnd) (i : ℤ) : (G.ge i).mapEnd f = ⨆ l ≥ i, im (f * G.π l) := by
  rw [ge_eq, mapEnd_im_proj]
  rfl
theorem mapEnd_lt (f : M.toPP.defEnd) (i : ℤ) : (G.lt i).mapEnd f = ⨆ l < i, im (f * G.π l) := by
  rw [lt_eq, mapEnd_im_proj]
  rfl

theorem stab_iff_split (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.ge i ⊔ S ⊓ G.lt i := by
  have cut : ∀ i, Stab (G.pr (Set.Ici i)) S ↔ S = S ⊓ G.ge i ⊔ S ⊓ G.lt i := fun i => by
    rw [ge_eq, lt_eq, ← Set.compl_Ici, ← one_sub_proj_eq_compl]
    exact PP.mapEnd_le_iff (G.proj_mul_self₂ _) S
  simp only [← cut]
  exact ⟨fun h i => G.stab_fn h _, fun h i => G.proj_Ici_sub_proj_Ici_succ i ▸ (h i).sub (h (i + 1))⟩

def rev : IntGrading M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  orth i j h := G.orth _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_sq 1).comp_injective inj

theorem rev_ge (i : ℤ) : G.rev.ge i = G.lt (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.im_π_le_lt (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [rev]))

theorem length_im_proj_le_tsum (s : Set ℤ) : FiniteLengthSystem.lg (im (G.pr s)) ≤ ∑' l, s.indicator (fun l => FiniteLengthSystem.lg (im (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, im (G.π l)) = s.indicator (fun l => FiniteLengthSystem.lg (im (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.length_bot₂]
  rw [im_proj₂, ← FiniteLengthSystem.val_eq_length, ← tsum_congr val]
  exact RkLat.val_iSup_le_tsum ((G.summable_length_piece.indicator s).congr fun l => (val l).symm)

theorem tendsto_ge : Tendsto (fun n : ℕ => (n : ℝ) * FiniteLengthSystem.lg (G.ge n)) atTop (𝓝 0) := by
  let c := fun l => FiniteLengthSystem.lg (im (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (FiniteLengthSystem.length_nonneg₃ _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (FiniteLengthSystem.length_nonneg₃ _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (FiniteLengthSystem.length_nonneg₃ _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (FiniteLengthSystem.length_nonneg₃ _)) (fun n => ?_) lim
  rw [tsum_mul_left, ge_eq]
  exact mul_le_mul_of_nonneg_left (G.length_im_proj_le_tsum _) n.cast_nonneg

theorem iSup_ge : ⨆ i, G.ge i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.im_π_le_ge le_rfl))

theorem iInf_ge : ⨅ i, G.ge i = ⊥ := by
  refine RkLat.eq_bot_of_val (ge_of_tendsto G.tendsto_ge ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (FiniteLengthSystem.length_mono₂ (iInf_le _ _)).trans (le_mul_of_one_le_left (FiniteLengthSystem.length_nonneg₃ _) (by exact_mod_cast hn))

private theorem integrableOn_ge : IntegrableOn (fun a : ℝ => a * FiniteLengthSystem.lg (G.ge ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrableOn_mul_of_tail (fun l => FiniteLengthSystem.length_nonneg₃ (im (G.π l))) (G.summable_sq (1 / 2))
    (fun a b h => FiniteLengthSystem.length_mono₂ (G.antitone_ge (Int.ceil_mono (by linarith)))) (fun _ => FiniteLengthSystem.length_nonneg₃ _) fun a _ => ?_
  rw [ge_eq]
  refine (ENNReal.ofReal_le_ofReal (G.length_im_proj_le_tsum _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => FiniteLengthSystem.length_nonneg₃ _) _)
    (G.summable_length_piece.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem isFil_w : IsFil fun a : ℝ => G.ge ⌈a - 1 / 2⌉ where
  anti a b h := G.antitone_ge (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.antitone_ge (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.antitone_ge (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.iSup_ge.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.iInf_ge.le)
  sqPos := G.integrableOn_ge
  sqNeg := by
    have rev : IntegrableOn (fun a : ℝ => -a * FiniteLengthSystem.lg (G.rev.ge ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * FiniteLengthSystem.lg (G.rev.ge ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.rev.integrableOn_ge)
    have anti : Antitone fun a : ℝ => val (G.ge ⌈a - 1 / 2⌉) := fun a b h =>
      FiniteLengthSystem.length_mono₂ (G.antitone_ge (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [FiniteLengthSystem.mass_eq, FiniteLengthSystem.val_eq_length, sub_eq_of_eq_add' (FiniteLengthSystem.length_add_of_isCompl (G.isCompl _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (FiniteLengthSystem.length_nonneg₃ _), rev_ge]
    refine mul_le_mul_of_nonneg_left (FiniteLengthSystem.length_mono₂ (G.monotone_lt ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem isFil_w' : IsFil fun a : ℝ => G.lt (-⌈a - 1 / 2⌉) := by simpa only [rev_ge] using G.rev.isFil_w
def w : M.F := G.isFil_w.fil
def w' : M.F := G.isFil_w'.fil
theorem w_step (a : ℝ) : G.w.step a = G.ge ⌈a - 1 / 2⌉ := rfl
theorem w'_step (a : ℝ) : G.w'.step a = G.lt (-⌈a - 1 / 2⌉) := rfl

theorem opp_w : Fil.Opp G.w G.w' := by
  refine Fil.opp_of_isCompl ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [w_step, w'_step, this, neg_neg]
  exact G.isCompl _

theorem keepsSub_iff (S : M.Sub Unit) : Fil.KeepsSub G.w G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stab_iff_split]
  constructor
  · intro h i
    refine le_antisymm ((G.opp_w.keepsSub_split h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [w_step, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.monotone_lt ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.opp_w.keepsSub_iff S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.monotone_lt ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem Bdd.ge_eq_bot {G : IntGrading M} {n : ℕ} (h : G.Bdd n) {i : ℤ} (hi : n ≤ i) : G.ge i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (im_eq_bot.2 (h l (.inr (hi.trans hl)))).le)
theorem Bdd.lt_eq_bot {G : IntGrading M} {n : ℕ} (h : G.Bdd n) {i : ℤ} (hi : i ≤ -n) : G.lt i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (im_eq_bot.2 (h l (.inl (hl.trans_le hi)))).le)
theorem Bdd.ge_eq_top {G : IntGrading M} {n : ℕ} (h : G.Bdd n) {i : ℤ} (hi : i ≤ -n) : G.ge i = ⊤ := by
  rw [← (G.isCompl i).sup_eq_top, h.lt_eq_bot hi, sup_bot_eq]

theorem Bdd.intLab {G : IntGrading M} {n : ℕ} (h : G.Bdd n) (m : ℕ) : IsIntegerLabel (((2 * m : ℕ) : ℝ≥0) • G.w) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using IsIntegerLabel.zero
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.w).step a = G.ge ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [Fil.smul_step (by positivity), w_step]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [IsIntegerLabel, step]
  refine ⟨fun a => congrArg G.ge (eq_of_forall_ge_iff fun k => ?_), h.ge_eq_top ?_, h.ge_eq_bot ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem chain_mul_diff (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem diff_mul_diff (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, chain_mul_diff mul, chain_mul_diff mul]
  split_ifs <;> first | omega | simp

private theorem diff_mul_next (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem exists_chain {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toPP.defEnd, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, im (e i) = A i) ∧ ∀ i, im (1 - e i) = C i := by
  choose e idem imA imC using fun i => PP.exists_idem_of_isCompl (h i)
  refine ⟨e, fun i j => ?_, imA, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (im_le_iff (idem i)).1 ((imA j).trans_le ((hA hij).trans (imA i).ge))
  · have := (im_le_iff (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem im_le_iSup_diff {e : ℤ → M.toPP.defEnd} (small : Tendsto (fun k => FiniteLengthSystem.lg (im (e k))) atTop (𝓝 0))
    (i : ℤ) : im (e i) ≤ ⨆ l ≥ i, im (e l - e (l + 1)) := by
  refine FiniteLengthSystem.le_of_le_sup_small small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := im_add_le (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => im (e l - e (l + 1))) k hk) _)

theorem exists_of_flags {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (FiniteLengthSystem.lg (A i) - FiniteLengthSystem.lg (A (i + 1)))) :
    ∃ G : IntGrading M, (∀ i, G.ge i = A i) ∧ ∀ i, G.lt i = C i := by
  obtain ⟨e, mul, imA, imC⟩ := exists_chain hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have πidem := fun i => (diff_mul_diff mul i i).trans (ite_eq_left rfl)
  have lgπ : ∀ i, FiniteLengthSystem.lg (im (e i - e (i + 1))) = FiniteLengthSystem.lg (A i) - FiniteLengthSystem.lg (A (i + 1)) := fun i => by
    have := FiniteLengthSystem.rk_add_of_orth (πidem i) (idem (i + 1)) (diff_mul_next mul i)
      ((chain_mul_diff mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← imA i, ← imA (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, im (e l - e (l + 1)) := fun i => (imA i).ge.trans <| im_le_iSup_diff
    (by simpa only [bot, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.length_bot₂, imA] using RkLat.tendsto_val_iInf hA) i
  let G : IntGrading M := ⟨fun i => e i - e (i + 1), πidem, fun i j hij => (diff_mul_diff mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [lgπ] using sq⟩
  have ge : ∀ i, G.ge i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((im_le_iff (idem i)).2 ((chain_mul_diff mul i l).trans (ite_eq_left hl))).trans (imA i).le) (le i)
  refine ⟨G, ge, fun i => FiniteLengthSystem.eq_of_le_of_length_le₂ (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((im_le_iff (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (chain_mul_diff mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [FiniteLengthSystem.length_add_of_isCompl (h i), FiniteLengthSystem.length_add_of_isCompl (ge i ▸ G.isCompl i)]
end IntGrading

theorem exists_intGrading_mesh {n n' : M.F} (h : Fil.Opp n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : IntGrading M,
    (∀ i : ℤ, G.ge i = n.step (i * δ)) ∧ (∀ i : ℤ, n.law {i * δ} = 0 → G.lt i = n'.step (-(i * δ))) ∧
      ∀ S, Fil.KeepsSub n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := IntGrading.exists_of_flags (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.isCompl' _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summable_cells hδ)
  refine ⟨G, ge, fun i hi => FiniteLengthSystem.eq_of_le_of_length_le₂ ?_ ?_, fun S hS => (G.stab_iff_split S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [FiniteLengthSystem.length_add_of_isCompl (h.isCompl hi), FiniteLengthSystem.length_add_of_isCompl (ge i ▸ G.isCompl i)]
  · rw [ge, lt]
    exact h.keepsSub_split hS _
end AbcFoundations.JetTheory
