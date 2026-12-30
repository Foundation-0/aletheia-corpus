import PCurvature.Hull.Lucas.Formula
import PCurvature.Hull.Lucas.Height
import GaussianModel.Arakelov.Places.PascalTripodHeight

noncomputable section
namespace PCurvatureTheory.Hull.Lucas
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub GaussianVarieties.Pascal Arakelov.Places Filter Topology RankTwoForms.Planes Function
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Sheaf (box)

variable {τ : Scale} {L : Lin} {μ ν σ : Type} {h ε : ℝ} {m c : ℕ}

def coding (X : Option Qbar → ℕ → L.Sub Unit) (m c : ℕ) : L.Sub (Unit ⊕ Fin m) :=
  (((X (some 1) c).pow (Fin m)).comap (.fst - .snd) ⊓ ((X none c).pow _).comap .snd).relComp
    ((relOfMat total).relSymm ⊓ (box fun l : Fin m => X none ((l + 1) * c) ⊓ X (some 0) (l * c)).comap .snd)

def crossing (X Y : Option Qbar → ℕ → L.Sub Unit) (m c : ℕ) : L.Sub (Unit ⊕ Unit) :=
  ((coding Y m c).relProd (coding X m c)).relPreimage (((diagonal X Y (m * c) c).pow (Fin m)).comap (.fst - .snd))

section
variable {X Y : (μ → L.Sub Unit) → Option Qbar → ℕ → L.Sub Unit}

theorem Formula.coding (x : ∀ o k, Formula (X · o k)) : Formula fun P => coding (X P) m c :=
  (((x ..).pow.comap _).inf ((x ..).pow.comap _)).relComp ((((finsetSup (Θ := fun (_ : Unit) _ => ⊤) ∅ fun _ => top).comap _).comap _).inf
    ((finsetInf _ fun _ => ((x ..).inf (x ..)).comap _).comap _))

theorem Formula.crossing (x : ∀ o k, Formula (X · o k)) (y : ∀ o k, Formula (Y · o k)) : Formula fun P => crossing (X P) (Y P) m c :=
  have s o k : Formula fun P => RankTwoForms.Integers.Pascal.Intrinsic.stair (X P) (Y P) o o k := finsetSup _ fun _ => (x ..).inf (y ..)
  ((((finsetSup _ fun _ => ((s ..).inf (s ..)).inf (s ..)).pow.comap _).comap _).inf (((coding y).comap _).inf ((coding x).comap _))).map _
end

variable [World L] {W : AllFields τ L} {M : Width τ} [M.Linear] (F G : Frame W M)

theorem exists_coding (m0 : 0 < m) (c0 : 0 < c) (j : IsNearBoundedHeight 0 h (grid (step F.toActs) (m * c) (some 1) c)) : ∃ w : L.Map Unit (Fin m),
    w.graph = coding (grid (step F.toActs) (m * c)) m c ∧ Injective w ∧ IsNearBoundedHeight 0 (m * h) w.graph ∧
      ∀ X, On F.sitesᶜ X → w.image X = (X ⊓ grid (step F.toActs) (m * c) none c).pow _ := by
  have e A : (coding (grid (step F.toActs) (m * c)) m c).relImage A = coded (grid (step F.toActs) (m * c)) m c A := by
    ext g; rw [coding, relImage_relComp, coded, mem_code]
    simp only [mem_relImage, rel_inf, rel_relSymm, rel_relOfMat, rel_comap_snd]
    simp [Lin.Sub.Rel, -mem_pow, -total_app]; grind
  have r A := (congrArg rk (e A)).trans (rk_coded F m0 c0 A)
  have lies : On F.sites (coding (grid (step F.toActs) (m * c)) m c) :=
    (Formula.coding (X := (grid · (m * c))) fun _ _ => .var _).mem (on_step F)
  have cheap : IsNearBoundedHeight 0 (m * h) (coding (grid (step F.toActs) (m * c)) m c) :=
    ((((j.pow _).comap _).inf (.neutral (Class.comap _ (Class.pow _ (neutral_step F rfl _))))).relComp (.neutral (Class.inf _ (Class.relSymm _ (Class.relOfMat _))
      (Class.comap _ (box_mem fun _ => Class.inf _ (neutral_step F rfl _) (neutral_step F rfl _)))))).mono (by simp) (by simp)
  generalize coding (grid (step F.toActs) (m * c)) m c = R at *
  have a := r ⊥; have b := r ⊤
  simp only [relImage_bot, relImage_top, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at a b
  have p := rk_map_fst_add R; have q := rk_map_snd_add R; have := rk_le_one (R.map .fst); have := rk_nonneg (R.comap .inl)
  obtain ⟨w, rfl⟩ : ∃ w : L.Map Unit (Fin m), w.graph = R := ⟨.ofGraph R (rk_eq_card.1 (by simp only [Nat.card_unique, Nat.cast_one]; linarith)) (rk_eq_zero.1 a), by simp⟩
  have i : Injective w := w.injective_iff.2 (rk_eq_zero.1 (by simpa [show rk w.range = _ from r ⊤] using w.rk_ker_add_range))
  refine ⟨w, rfl, i, cheap, fun X o => image_packing i (eq_of_le_of_rk_le ((e ⊤).trans_le inf_le_right) ((r ⊤).ge.trans_eq' ?_)) (On.indep_compl lies o)⟩
  simp [rk_grid F (Nat.le_mul_of_pos_left c m0)]; field

variable [HasCopies L]

theorem exists_crossing (d : Disjoint F.sites G.sites) (m0 : 0 < m) (c0 : 0 < c) (j : ∀ F : Frame W M, IsNearBoundedHeight 0 h (grid (step F.toActs) (m * c) (some 1) c)) :
    let X := grid (step F.toActs) (m * c); let Y := grid (step G.toActs) (m * c)
    IsNearBoundedHeight 0 h (diagonal X Y (m * c) c) → ∃ u : L.Map Unit Unit, Bijective u ∧ IsNearBoundedHeight 0 (3 * m * h) u.graph ∧ crossing X Y m c ≤ u.graph ∧
      ∀ A B, On F.sites A → On G.sites B → rk A ≤ rk (crossing X Y m c ⊓ prod A B) + m * exc (A ⊓ Y none c) (B ⊓ X none c ⊔ diagonal X Y (m * c) c) := by
  dsimp only; intro cheap
  have n0 : (0 : ℝ) < (m * c : ℕ) := by positivity
  have x := bot_unique (diagonal_step F G d n0 c).1; have y := bot_unique (diagonal_step G F d.symm n0 c).1
  obtain ⟨w, g, i, k, image⟩ := exists_coding G m0 c0 (j G)
  obtain ⟨w', g', i', k', image'⟩ := exists_coding F m0 c0 (j F)
  generalize grid (step F.toActs) (m * c) = X, grid (step G.toActs) (m * c) = Y at *
  rw [diagonal_comm] at y
  rw [crossing, ← g, ← g']; generalize diagonal X Y (m * c) c = D at *
  obtain ⟨u, bij, low, le⟩ := exists_unit (R := (w.graph.relProd w'.graph).relPreimage ((D.pow _).comap (.fst - .snd))) (h := 3 * m * h)
    ((((((cheap.pow _).comap _).comap _).inf (k.relProd k')).map _).mono (by simp) (by simp; linarith))
  have inj : Injective (w.prod w') := by
    rw [Lin.Map.injective_iff] at i i' ⊢
    have e {ι : Type} [Finite ι] : (⊥ : L.Sub (ι ⊕ ι)) = prod ⊥ ⊥ := by ext; simp [funext_iff]
    rw [Lin.Map.ker, e, Lin.Map.preimage_prod, e]; exact congrArg₂ _ i i'
  have e A B : rk ((w.graph.relProd w'.graph).relPreimage ((D.pow _).comap (.fst - .snd)) ⊓ prod A B) =
      rk (w.image A) + rk (w'.image B) - exc (w.image A ⊔ w'.image B) (D.pow _) := by
    rw [← Lin.Map.graph_prod, ← Lin.Map.preimage, ← Lin.Map.rk_image_eq _ _ inj, inf_comm, Lin.Map.image_inf_preimage, Lin.Map.image_prod, inf_comm, rk_link]
  refine ⟨u, bij, low, excess_eq_zero₂.1 (le_antisymm (le.trans_eq ?_) (exc_nonneg ..)), fun A B a b => ?_⟩
  · simp only [e, Lin.Map.image_bot, image ⊤ (Class.top _), image' ⊤ (Class.top _), sup_bot_eq, bot_sup_eq, excess_pow]
    simp [excess_eq_rank_sub_rank_inf₂, x, y]
  rw [e, w.rk_image_eq _ i, image A (On.compl a d.symm), image' B (On.compl b d), rk_pow]
  generalize A ⊓ Y none c = P, B ⊓ X none c = Q
  have : exc (P ⊔ Q) D ≤ exc P (Q ⊔ D) + rk Q := by simp only [exc, sup_assoc]; linarith [rk_sup_le Q D]
  grw [excess_mono₃ (a := P.pow _ ⊔ _) (c := (P ⊔ Q).pow (Fin m)) (sup_le (by gcongr; simp) (by gcongr; simp)) le_rfl, excess_pow, this]
  simp only [Nat.card_fin]; linarith

variable (W) in
theorem exists_flip (pos : 0 < ε) : ∃ m c, ∀ {M : Width τ} [M.Linear] (F G : Frame W M), Disjoint F.sites G.sites →
    letI R := crossing (grid (step F.toActs) (m * c)) (grid (step G.toActs) (m * c)) m c
    ∃ u : L.Map Unit Unit, Bijective u ∧ IsNearBoundedHeight 0 (ε * M.scale) u.graph ∧ R ≤ u.graph ∧ ∀ a, rk (step F.toActs a) ≤ rk (R ⊓ prod (step F.toActs a) (step G.toActs a)) + ε := by
  have third : 0 < ε / 3 := by positivity
  have small (r : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat r).eventually_le_const third
  obtain ⟨c, c0, wide⟩ := ((eventually_gt_atTop 0).and (small 6)).exists
  obtain ⟨m, m0, many, thin, cheap⟩ := ((eventually_gt_atTop 0).and ((small ((2 * c + 12) / c)).and
    (((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (eventually_thin W third)).and (eventually_cheap W c0 third)))).exists
  refine ⟨m, c, fun {M} _ F G d => ?_⟩
  obtain ⟨u, i, low, le, h⟩ := exists_crossing F G d m0 c0 (fun F => by rw [grid, show (c / (m * c : ℕ) : ℝ) = (m : ℝ)⁻¹ by push_cast; field]; exact thin F) (cheap F G d)
  refine ⟨u, i, low.mono le_rfl (le_of_eq (by field)), le, fun ⟨o, t⟩ => ?_⟩
  generalize crossing (grid (step F.toActs) (m * c)) _ m c = R at h ⊢
  have n0 : (0 : ℝ) < (m * c : ℕ) := by positivity
  replace wide : m * (6 / (m * c : ℕ) : ℝ) ≤ ε / 3 := wide.trans_eq' (by push_cast; field)
  replace many : ((2 * c + 12) / (m * c : ℕ) : ℝ) ≤ ε / 3 := many.trans_eq' (by push_cast; field)
  clear thin cheap le small; generalize m * c = n at *
  simp only [← step_clamp_eq_step _ o t]; have z := (clamp_mem t).1; generalize clamp t = t at *
  have near (F : Frame W M) o {k : ℕ} {t r : ℝ} (h : |k - t * n| ≤ r) : dist (grid (step F.toActs) n o k) (step F.toActs (o, t)) ≤ r / n :=
    (dist_step F o).trans (by rwa [le_div_iff₀ n0, ← abs_of_pos n0, ← abs_mul, abs_of_pos n0, sub_mul, div_mul_cancel₀ _ n0.ne'])
  have sub (a b : ℕ) : (a - b : ℕ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (a - b : ℕ) + b := by norm_cast; omega
  obtain ⟨a, lo, hi⟩ : ∃ a : ℕ, a ≤ t * n ∧ t * n < a + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have h₁ := (dist_inf_inf ..).trans (add_le_add (near F o (k := a) (t := t) (r := 1) (abs_le.2 ⟨by linarith, by linarith⟩))
    (near F none (k := n - (c + 4)) (t := 1) (r := c + 4) (by have := sub n (c + 4); push_cast at this; exact abs_le.2 ⟨by linarith, by linarith⟩)))
  have h₂ := near G o (k := o.elim (a + (c + 6)) fun _ => a - (c + 6)) (t := t) (r := c + 7) <| by
    have := sub a (c + 6); cases o <;> push_cast [Option.elim] at this ⊢ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have h₃ := near F none (k := c + 6) (t := c / n) (r := 6) (by simp [n0.ne'])
  have key := (diagonal_step F G d n0 c).2 o a
  rw [step_one, inf_top_eq] at h₁; rw [← inf_assoc] at key
  specialize h (grid (step F.toActs) n o a ⊓ grid (step F.toActs) n none (n - (c + 4))) (grid (step G.toActs) n o (o.elim (a + (c + 6)) fun _ => a - (c + 6)))
    (Class.inf _ (on_step ..) (on_step ..)) (on_step ..)
  generalize grid (step F.toActs) n o a ⊓ _ = A, grid (step G.toActs) n o _ = B at h h₁ h₂ key
  replace h₃ : dist _ (grid (step F.toActs) n none c) ≤ _ := h₃
  grw [excess_mono₃ key le_rfl, excess_sup_right_le, excess_inf_inf, excess_self₃, excess_le_dist₂, h₃] at h
  have : dist (R ⊓ prod A B) (R ⊓ prod (step F.toActs (o, t)) (step G.toActs (o, t))) ≤ (2 * c + 12) / n := by
    unfold Lin.Sub.prod; grw [dist_inf_inf, dist_inf_inf, dist_comap_le, dist_comap_le, h₁, h₂, dist_self]; exact le_of_eq (by ring)
  have p := abs_le.1 ((abs_rk_sub_le ..).trans this); have q := abs_le.1 ((abs_rk_sub_le ..).trans h₁)
  linear_combination h + p.2 + q.1 + wide + 2 * many + dist_nonneg.trans h₂

variable (W) in
def Moves (f g : σ → ν) : Prop := ∀ ε > 0, ∃ Φ : (ν × Option ℕ × ℝ → L.Sub Unit) → _, Formula Φ ∧ ∀ {M : Width τ} [M.Linear] (F : ν → Frame W M),
  (Pairwise fun i j => Disjoint (F i).sites (F j).sites) → ∃ u : L.Map Unit Unit, Bijective u ∧ IsNearBoundedHeight 0 (ε * M.scale) u.graph ∧
    dist u.graph (Φ fun a => step (F a.1).toActs (a.2.1.map Nat.cast, a.2.2)) ≤ ε ∧ ∀ s a, dist (u.image (step (F (f s)).toActs a)) (step (F (g s)).toActs a) ≤ ε

omit [HasCopies L] in
theorem Moves.trans {f g k : σ → ν} (a : Moves W f g) (b : Moves W g k) : Moves W f k := fun ε pos => by
  obtain ⟨Φ, φ, a⟩ := a _ (half_pos pos); obtain ⟨Ψ, ψ, b⟩ := b _ (half_pos pos)
  refine ⟨_, ψ.relComp φ, fun F d => ?_⟩
  obtain ⟨u, i, c, p, a⟩ := a F d; obtain ⟨v, j, e, q, b⟩ := b F d
  refine ⟨v.comp u, j.comp i, ?_, ?_, fun s m => ?_⟩
  · rw [Lin.Map.graph_comp]; exact (e.relComp c).mono (by simp) (by linarith)
  · simp only [Lin.Map.graph_comp, relComp, relSymm]; grw [dist_map_le, dist_inf_inf, dist_comap_le, dist_comap_le, dist_comap_le, p, q, add_halves]
  grw [Lin.Map.image_comp, dist_triangle _ (v.image (step (F (g s)).toActs m)), v.dist_image_le, a, b, add_halves]

theorem moves_one {f g : σ → ν} {i j} (n : i ≠ j) (h : ∀ s, f s = i ∧ g s = j ∨ f s ≠ i ∧ f s ≠ j ∧ g s = f s) : Moves W f g := fun ε pos => by
  obtain ⟨m, c, flip⟩ := exists_flip W (half_pos pos)
  have φ {μ : Type} (a b : Mark → μ) : Formula (L := L) fun P => crossing (grid (P <| a ·) (m * c)) (grid (P <| b ·) (m * c)) m c :=
    .crossing (fun _ _ => .var _) fun _ _ => .var _
  classical
  let r (a : Mark) : Option ℕ × ℝ := (a.1.map fun x => if x = 0 then 0 else 1, a.2)
  have same (X Y : Mark → L.Sub Unit) : crossing (grid (fun a => X ((r a).1.map Nat.cast, (r a).2)) (m * c)) (grid (fun a => Y ((r a).1.map Nat.cast, (r a).2)) (m * c)) m c =
      crossing (grid X (m * c)) (grid Y (m * c)) m c := by
    simp only [crossing, coding, diagonal, RankTwoForms.Integers.Pascal.Intrinsic.stair, grid, r, Option.map_none, Option.map_some, ite_true, one_ne_zero, ite_false, Nat.cast_zero, Nat.cast_one]
  refine ⟨_, φ (i, r ·) (j, r ·), fun {M} _ F d => ?_⟩
  obtain ⟨u, bij, low, le, size⟩ := flip (F i) (F j) (d n)
  have lies := (φ Sum.inl Sum.inr).mem (C := On ((F i).sites ∪ (F j).sites)) (P := Sum.elim (step (F i).toActs) (step (F j).toActs))
    (Sum.forall.2 ⟨fun _ => On.inl (on_step ..), fun _ => On.inr (on_step ..)⟩)
  dsimp only [Sum.elim_inl, Sum.elim_inr] at lies ⊢; rw [same]
  generalize crossing (grid (step (F i).toActs) (m * c)) _ m c = R at lies le size ⊢
  have full : 1 ≤ rk R + ε / 2 := by simpa [step_one, Lin.Sub.prod] using size (none, 1)
  refine ⟨u, bij, low.mono le_rfl (by nlinarith [Width.ratio_nonneg _ M.ratio_scale]), by rw [dist_comm, dist_of_le le]; simp; linarith, fun s a => ?_⟩
  suffices rk (step (F (f s)).toActs a) ≤ rk (R ⊓ prod (step (F (f s)).toActs a) (step (F (g s)).toActs a)) + ε / 2 by
    grw [le] at this; rw [dist_image_eq_rk bij.1, rk_step (F (g s)), ← rk_step (F (f s))]; linarith
  obtain ⟨p, q⟩ | ⟨p, q, e⟩ := h s
  · rw [p, q]; exact size a
  have square (X : L.Sub Unit) : X.prod X = X.pow _ := by ext; simp [Unique.forall_iff]
  rw [e, square, rk_inf_pow (On.indep lies (GaussianVarieties.Pascal.on_step ..) (Set.disjoint_union_left.2 ⟨d p.symm, d q.symm⟩))]
  nlinarith [rk_le_one (step (F (f s)).toActs a), rk_nonneg (step (F (f s)).toActs a)]

variable (W σ) in
theorem moves_all [Finite σ] : Moves W (Sum.inl : σ → σ ⊕ σ) .inr := by
  classical
  have := Fintype.ofFinite σ
  suffices ∀ S : Finset σ, Moves W Sum.inl fun s => if s ∈ S then .inr s else .inl s by simpa using this .univ
  refine Finset.induction (fun ε pos => ⟨fun _ => relOfMat 1, (Formula.finsetSup (Θ := fun (_ : Unit) _ => ⊤) ∅ fun _ => .top).comap _, fun {M} _ F _ =>
    ⟨1, bijective_id, (IsNearBoundedHeight.neutral (Class.HasMap.one)).mono le_rfl (mul_nonneg pos.le (Width.ratio_nonneg _ M.ratio_scale)),
      (dist_le_zero.2 (rel_ext (by simp))).trans pos.le, by simp [pos.le]⟩⟩) fun s S n h => h.trans (moves_one (i := .inl s) (j := .inr s) (by simp) (by grind))

end PCurvatureTheory.Hull.Lucas
