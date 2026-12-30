import PCurvature.Hull.Descent.Field
import PCurvature.Hull.Descent.Board
import PCurvature.Hull.Descent.Closure

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (translate)
open Arakelov.Places (Conj)
open GaussianVarieties.Pascal (conj)
open Real Set

variable [Ground] {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {σ α : Type} [Fintype σ] [DecidableEq σ] {ε h : ℝ}

namespace Descent

def Stands (ε : ℝ) (m : α → GaussianVarieties.Pascal.Mark) (A : α → L.Sub Unit) : Prop := ∀ {M : Width τ} [M.Linear] (𝔉 : Frame matrices M), 0 < M.scale →
  Conj ε (ε * M.scale) (fun a : GalQ × α => GaussianVarieties.Pascal.step 𝔉.toActs (conj a.1 (m a.2))) fun a => translate matrices (log M.scale) a.1 (A a.2)

theorem exists_stands [Finite α] (m : α → Option F × ℝ) (pos : 0 < ε) :
    ∃ A, (∀ a, KF F (A a)) ∧ Stands ε (fun a => ((m a).1.map (algebraMap F Qbar), (m a).2)) A := by
  obtain ⟨A, num, h⟩ := Arakelov.Places.exists_translates (fun a => ((m a).1.map (algebraMap F Qbar), (m a).2)) one_pos (show 0 < ε / 5 by positivity)
  obtain ⟨u, -, -, -, d⟩ := h 0 ((GaussianVarieties.Pascal.levels matrices).frame 1) (by simp [Levels.scale_width _ one_pos])
  choose X mem near using fun a => exists_near (F := F) (ε := ε / 5 + ε / 5) (num a).field fun g (k : ∀ _, _) =>
    (dist_triangle_left ..).trans (add_le_add (by simpa only [GaussianVarieties.Pascal.translate_zero (num a).field] using d (1, a))
      (by simpa [conj, Function.comp_def, k] using d (g, a)))
  exact ⟨X, mem, fun {M} _ 𝔉 p => ((h (log M.scale) 𝔉 (by simp [exp_log p])).trans
    (.of_dist fun a => ((translate matrices _ a.1).dist_eq (num _).field (mem _).1).trans_le (near a.2))).mono (by linarith) (by rw [exp_log p]; nlinarith)⟩

theorem conj_legs {X Y : σ → α → L.Sub Unit} {S T : σ → Set Site} (c : ∀ s, Conj ε h (X s) (Y s)) (pos : 0 ≤ ε) (count : ∀ s, (S s ∪ T s).Countable)
    (x : ∀ s a, On (S s) (X s a)) (y : ∀ s a, On (T s) (Y s a)) (dS : Pairwise fun s l => Disjoint (S s) (S l))
    (dT : Pairwise fun s l => Disjoint (T s) (T l)) (d : ∀ s l, Disjoint (S s) (T l)) :
    Conj (Fintype.card σ * ε) (Fintype.card σ * h) (Function.uncurry X) (Function.uncurry Y) := by
  suffices ∀ I : Finset σ, Conj (I.card * ε) (I.card * h) (Function.uncurry X) fun p => if p.1 ∈ I then Y p.1 p.2 else X p.1 p.2 by simpa using! this .univ
  intro I
  induction I using Finset.cons_induction with
  | empty => simpa using .of_dist (by simp)
  | cons s I n ih =>
    simp only [Finset.card_cons, Nat.cast_succ, add_one_mul]
    obtain ⟨u, o, bij, bdl, height, near⟩ := (c s).exists_on' (Arakelov.Places.uncountable_compl (countable_iUnion fun l : {l // l ≠ s} => count l))
      ⟨_, subset_compl_iff_disjoint_left.2 (disjoint_iUnion_left.2 fun l => by simp [dS l.2, dT l.2, d, (d _ _).symm]), count s,
        Sum.forall.2 ⟨fun _ => On.inl (x ..), fun _ => On.inr (y ..)⟩⟩
    refine ih.trans ⟨u, bij, bdl, height, fun ⟨l, a⟩ => ?_⟩
    obtain rfl | ne := eq_or_ne l s
    · simpa [n] using near a
    rw [Arakelov.Places.image_eq_self bij.1 (On.indep_compl (On.mono (S := S l ∪ T l) ?_ (subset_iUnion_of_subset ⟨l, ne⟩ le_rfl)) o).symm]
    · simpa [ne]
    dsimp only; split_ifs; exacts [On.inr (y ..), On.inl (x ..)]

end Descent

theorem exists_model (s : Finset (σ × Option F × ℝ)) {δ : ℝ} (pos : 0 < δ) : ∃ A : Model F σ, A.leaves = s ∧ A.δ = δ ∧ ∀ B, ∃ u, ∀ g, A.Carries B g u := by
  classical
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt pos (Fintype.card σ)
  obtain ⟨A, mem, h⟩ := Descent.exists_stands (fun l : s => l.1.2) p
  obtain ⟨T, count, o⟩ := exists_on_family A
  obtain ⟨f, copies, -⟩ := GaussianFoundations.exists_copies σ countable_empty count count (by simp)
  refine ⟨⟨s, δ, pos, fun l => if m : l ∈ s then perm (f l.1) (A ⟨l, m⟩) else ⊤, fun l => ?_⟩, rfl, rfl, fun B => ?_⟩
  · split_ifs; exacts [SubField.perm_mem _ _ (mem _), Class.top _]
  obtain ⟨leg, d, off⟩ := Board.exists_legs σ B.M (countable_iUnion fun k => (B.leg k).finite.countable.union (count.image (f k)))
  simp only [disjoint_iUnion_left, disjoint_union_left] at off
  have first := Descent.conj_legs (fun k => (Arakelov.Places.conj_frames (B.leg k) (leg k) B.pos rfl).comp
    fun a : GalQ × s => conj a.1 (a.2.1.2.1.map (algebraMap F Qbar), a.2.1.2.2)) le_rfl (fun k => ((B.leg k).finite.union (leg k).finite).countable)
    (fun _ _ => GaussianVarieties.Pascal.on_step ..) (fun _ _ => GaussianVarieties.Pascal.on_step ..) B.disjoint d fun _ _ => (off ..).1
  have one k := (h ((leg k).move (f k)⁻¹) B.pos).move (f k)
  simp only [GaussianVarieties.Pascal.step_move, perm_perm_inv] at one
  have second := Descent.conj_legs one p.le (fun k => (leg k).finite.countable.union (count.image (f k))) (fun _ _ => GaussianVarieties.Pascal.on_step ..)
    (fun k a => On.image ((B.shift a.1).on (mem _).1 (o _)) _) d copies.pairwise fun _ _ => (off ..).2.symm
  obtain ⟨u, bij, bdl, height, near⟩ := (first.trans second).mono (ε' := δ) (h' := δ * B.M.scale) (by linarith) (by nlinarith [B.pos])
  exact ⟨u, fun g => ⟨bij, Arakelov.Places.smallHeight_zero_iff.2 ⟨bdl, height⟩, fun l (m : l ∈ s) => by
    simpa only [m, dite_true, PartialFieldEmb.map_perm _ _ (mem _).1] using! near (l.1, g, ⟨l, m⟩)⟩⟩

variable (F σ) in
theorem frequently_carries {δ : ℝ} (pos : 0 < δ) : ∃ᶠ A in fine F σ, A.δ ≤ δ ∧ ∀ B, ∃ u, ∀ g, A.Carries B g u :=
  (eventually_precise pos).and_frequently fun h =>
    have ⟨s, _, p, h⟩ := eventually_fine.1 h
    have ⟨A, a, b, c⟩ := exists_model s p
    h A a.ge b.le c

end PCurvatureTheory.Hull
