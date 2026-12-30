module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.UpperBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def shear (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : FinitaryGLZModPow p j :=
  let t : AA p j →ₗ[ZMod (p ^ (j + 1))] AA p j :=
    (Finsupp.lapply a).smulRight (eA b) + (Finsupp.lapply c).smulRight (eA d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem shear_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : AA p j) :
    (shear p j h).1 x = x + (x a • eA b + x c • eA d) := rfl
def swp (p j a b : ℕ) : FinitaryGLZModPow p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem swap_basisVec (a b l : ℕ) : (swp p j a b).1 (eA l) = eA (Equiv.swap a b l) := by simp [swp]

def frA (p j i : ℕ) : FinitaryGLZModPow p j := shear p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def frB (p j i : ℕ) : FinitaryGLZModPow p j := shear p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def frC (p j i : ℕ) : FinitaryGLZModPow p j := swp p j 0 (2 * i + 2) * swp p j 1 (2 * i + 3)

theorem fr_mul (g h : FinitaryGLZModPow p j) (l : ℕ) : fr (g * h) l = g.1 (fr h l) := rfl
theorem frame_frA (i : ℕ) : fr (frA p j i) (2 * i + 2) = eA 0 + eA (2 * i + 2) ∧
    fr (frA p j i) (2 * i + 3) = eA 1 + eA (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → fr (frA p j i) l = eA l :=
  ⟨by rw [add_comm (eA 0)]; simp [frA, shear_apply], by rw [add_comm (eA 1)]; simp [frA, shear_apply], fun l h h' => by
    simp [frA, shear_apply, h.symm, h'.symm]⟩
theorem frame_frB (i : ℕ) : fr (frB p j i) 0 = eA 0 + eA (2 * i + 2) ∧ fr (frB p j i) 1 = eA 1 + eA (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → fr (frB p j i) l = eA l :=
  ⟨by simp [frB, shear_apply], by simp [frB, shear_apply], fun l h h' => by
    simp [frB, shear_apply, h.symm, h'.symm]⟩
theorem frame_frC (i : ℕ) : fr (frC p j i) 0 = eA (2 * i + 2) ∧ fr (frC p j i) 1 = eA (2 * i + 3) ∧
    fr (frC p j i) (2 * i + 2) = eA 0 ∧ fr (frC p j i) (2 * i + 3) = eA 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → fr (frC p j i) l = eA l := by
  simp +contextual [frC, fr_mul, swap_basisVec, Equiv.swap_apply_def]
end Frames

theorem renameVar_rho_fE (g : FinitaryGLZModPow p j) (a : AA p j) : variableMap₂ (rho _ ιE g) (fE a) = fE (g.1 a) := rho_form ιE (two_le_q p j) g a
def planeBlock (g : FinitaryGLZModPow p j) (a b : ℕ) : Blk := ⟨rho _ ιE g, namePair p j a b⟩
theorem is_planeBlock (g : FinitaryGLZModPow p j) {a b : ℕ} (h : a ≠ b) : (planeBlock g a b).GeneratesBlock (pair (fE (fr g a)) (fE (fr g b))) := by
  rw [Blk.GeneratesBlock, ← renameVar_rho_fE, ← renameVar_rho_fE]
  exact (ker_varMove (rho _ ιE g) (vP p j a b)).trans (congrArg _ (gen_two h).is)
theorem neg_planeBlock (g : FinitaryGLZModPow p j) {a b : ℕ} (h : a ≠ b) :
    (planeBlock g a b).neg W = (frBlk ιE g a).neg W ⊞₂ (frBlk ιE g b).neg W :=
  (split_union (rho _ ιE g) (by simpa [nE_inj] using h)).ends.2.1
theorem unif_plane (g : FinitaryGLZModPow p j) {a b : ℕ} (h : a ≠ b) : Unif (pair (fE (fr g a)) (fE (fr g b))) := by
  rw [← renameVar_rho_fE, ← renameVar_rho_fE]
  exact (gen_two h).unif.variableMap₃ _

theorem neg_planeBlock_frA (i : ℕ) : (planeBlock (frA p j i) 0 1).neg W = negAt W j (2 * i + 2) (2 * i + 3) := by
  have ren : Renaming (rho _ ιE (frA p j i)).1 (namePair p j 0 1 ∪ namePair p j (2 * i + 2) (2 * i + 3)) := by
    refine (rho_renaming' ιE (two_le_q p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (frame_frA i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (eA 0 : AA p j)) (g₂ := eA (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (eA 1 : AA p j)) (g₂ := eA (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (frame_frA i).1] at s₁
    rw [← (frame_frA i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [namePair]
    · simp [namePair]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [namePair, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [namePair, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (split_union (rho _ ιE (frA p j i))
    (disjoint_namePair (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).ends (W := W)
  rw [planeBlock, s.2.2, ← planeBlock, (is_planeBlock _ (by omega)).top,
    Blk.neg_congr (B := ⟨_, _⟩) (B' := Blk.names _) ren.move_fine.2,
    block_names_neg_eq_negT, (frame_frA i).1, (frame_frA i).2.1, fE, fE, form_add, form_add]
  rfl
theorem planeBlock_frA_is (i : ℕ) : (planeBlock (frA p j i) 0 1).GeneratesBlock (vP p j 0 1) := by
  have := is_planeBlock (frA p j i) zero_ne_one
  rwa [(frame_frA i).2.2 0 (by omega) (by omega), (frame_frA i).2.2 1 (by omega) (by omega)] at this

theorem coord_eq_iff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : NameSampleSpace) : coord q l x = coord q l y ↔ x (nm q l) = y (nm q l) := by
  have : Setoid.ker (coord q l) x y ↔ fine {nm q l} x y := by rw [is_coord hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem cov_planeBlock {g : FinitaryGLZModPow p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : fr g m = eA 0) (h₁ : fr g m' = eA 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → fr g l = eA l) : (planeBlock g 0 1).cov = off (namePair p j m m') := by
  obtain ⟨d, hd⟩ := (FinitaryGLRing.eventually_in g).exists
  have ren := (rho_renaming ιE (two_le_q p j) hd).inv
  ext x y
  have named : ∀ l l', fr g l = eA l' → ((rho _ ιE g).1.symm x (nE p j l) = (rho _ ιE g).1.symm y (nE p j l) ↔
      x (nE p j l') = y (nE p j l')) := fun l l' e => by
    rw [← coord_eq_iff (two_le_q p j), ← coord_eq_iff (two_le_q p j), ← vE_eq_coord, ← vE_eq_coord]
    have := renameVar_rho_fE g (eA l)
    rw [show g.1 (eA l) = eA l' from e] at this
    rw [vE, vE, ← this]
    rfl
  have other : ∀ n, (∀ l, nE p j l ≠ n) → ∀ z, (rho _ ιE g).1.symm z n = z n := fun n hn z =>
    congrFun (ren.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have far : ∀ a b n, (∀ l, nE p j l ≠ n) → n ∉ namePair p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, nE p j l ∉ namePair p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [namePair, nE_inj]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, nE p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, far 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, nE p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1 (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, far m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, nE p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2 (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem exists_far (I : Finset Name) : ∃ m, ∀ i ≥ m, Disjoint (namePair p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → nE p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [namePair, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem theta_neg (g : FinitaryGLZModPow p j) (a : ℕ) (θ : ℝ≥0) :
    Theta W ιE g (Finsupp.single a (-(θ : ℝ))) = θ • (frBlk ιE g a).neg W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [Theta, finsetBoxSum]
  · rw [Theta, Finsupp.support_single _ (by simpa using h), finsetBox_single (Finset.mem_singleton_self a) (by simp)]
    simp [lev, Real.toNNReal_of_nonpos]

def indicatorWeight (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem indicatorWeight_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : indicatorWeight s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [indicatorWeight, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem indicatorWeight_pair {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : indicatorWeight {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev Sp (g : FinitaryGLZModPow p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (fr g '' s)
omit [Fact p.Prime] in
theorem frameSpan_pair {g g' : FinitaryGLZModPow p j} {a b a' b' : ℕ} (h : fr g a = fr g' a') (h' : fr g b = fr g' b') :
    Sp g {a, b} = Sp g' {a', b'} := by simp only [Sp, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem mem_frameSpan (g : FinitaryGLZModPow p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : fr g l ∈ Sp g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem sp_eq {g g' : FinitaryGLZModPow p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, fr g l ∈ Sp g' s') (h' : ∀ l ∈ s', fr g' l ∈ Sp g s) :
    Sp g s = Sp g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def BlockConeClosure (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | InFrameCone G g (indicatorWeight s ϱ) x}

theorem BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure {G : UniformVariablePoint W j} {g : FinitaryGLZModPow p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ BlockConeClosure G g s ϱ) : x ∈ FrameConeClosure G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem mem_frameConeClosure_of_inU {G : UniformVariablePoint W j} {g : FinitaryGLZModPow p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : InFrameCone G g β x) : x ∈ FrameConeClosure G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
  {g g' : FinitaryGLZModPow p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem inFrameCone_of_frameSpan_eq (e : Sp g s = Sp g' s') (hx : InFrameCone G g (indicatorWeight s ϱ) x) : InFrameCone G g' (indicatorWeight s' ϱ) x :=
  hx.congr h hG (theta_span h hG g g' s s' e ϱ _ _ (indicatorWeight_apply s ϱ) (indicatorWeight_apply s' ϱ))
theorem BlockConeClosure.sp (e : Sp g s = Sp g' s') (hx : x ∈ BlockConeClosure G g s ϱ) : x ∈ BlockConeClosure G g' s' ϱ :=
  closure_mono (fun _ hx => inFrameCone_of_frameSpan_eq h hG e hx) hx
theorem BlockConeClosure.move (hx : x ∈ BlockConeClosure G g s ϱ) (g' : FinitaryGLZModPow p j) : rho _ ιE g' • x ∈ BlockConeClosure G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (rho _ ιE g')).continuous hx fun _ hx => hx.move h hG g'
theorem BlockConeClosure.box (hd : Disjoint s s') (hx : x ∈ BlockConeClosure G g s ϱ) (hy : y ∈ BlockConeClosure G g s' ϱ) : x ⊞₂ y ∈ BlockConeClosure G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) continuous_box hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, indicatorWeight, Finset.sum_union hd]
    exact hx.box h hG hy

end AbcFoundations.JetTheory.CutLift
