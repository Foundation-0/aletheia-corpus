import GaussianModel.Foundations.CodesAndCurves.Divisors.TwistedDegree

noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {J J₁ : ι → L.Place → ℝ} {J' : κ → L.Place → ℝ}
  {U U' : L.Place → ℝ} {X X' : L.Sub ι} {Y : L.Sub κ}

theorem twistDeg_zero (x : Bdl X) : twistDeg (fun _ => 0) X = -ht X :=
  Frame.eq (I := fun _ _ => ⊤) ⟨⟨_, .top⟩, fun _ => Near.top.of_eq (by simp)⟩ x tendsto_const_nhds (by simp [boxDeg, x])

theorem twistDeg_order {V : ι → L.Div} (p : ∀ i, 0 ≤ V i) (x : Bdl X) : twistDeg (fun i => -order (V i)) X = deg (fun i => -V i) X :=
  Frame.eq (I := fun _ i => ideal (V i)) ⟨⟨_, .top⟩, fun i => (Near.ideal (p i)).of_eq (by simp)⟩ x tendsto_const_nhds
    (by simp [boxDeg, Core.height_sheaf_inf_box p x])

theorem twistDeg_diagonal (u : Good U) (u' : Good U') :
    twistDeg (Sum.elim (fun _ => U) fun _ => U') (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = ∫ v, (U ⊓ U') v := by
  obtain ⟨K, I, F, -⟩ := exists_frame (J := Sum.elim (fun _ : Unit => U) fun _ : Unit => U') (by simp [u, u'])
  have N := ((F.2 (.inl ())).sup_inf (F.2 (.inr ()))).2.of_eq (K' := fun n => K n - U ⊓ U') (by simp; grind)
  have e {L : Lin} (I : Unit ⊕ Unit → L.Sub Unit) : Lin.Sub.ker (.fst - .snd) ⊓ box I = (I (.inl ()) ⊓ I (.inr ())).map (.pair 1 1) := by
    refine le_antisymm (fun x h => ⟨fun _ => x (.inl ()), ?_⟩) (map_le_iff.2 fun x h => ?_) <;>
      simp_all [funext_iff, sub_eq_zero, Unique.forall_iff] <;> grind
  have r : rk (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = 1 := by
    simpa using (congrArg rk (e fun _ => (⊤ : L.Sub Unit))).trans (rk_map_eq fun x _ h => by simpa [funext_iff] using h)
  obtain ⟨_, b⟩ := F.1
  refine (F.eq (by in_class) (N.4.const_sub _) fun n => ?_).trans (sub_zero _)
  rw [boxDeg, sheaf_ker, e, r, height_map_eq fun x _ h => by simpa [funext_iff] using h, integral_sub' (b.1 n) (u.inf u').integrable]; ring

variable (h : ∀ i, Good (J i))
include h

theorem twistDeg_congr (e : ∀ i, ∀ᵐ v, J i v = J₁ i v) (x : Bdl X) : twistDeg J X = twistDeg J₁ X :=
  have ⟨_, _, F, _⟩ := exists_frame h
  F.eq x (Frame.tendsto ⟨F.1, fun i => (F.2 i).congr fun _ => (e i).mono (by simp)⟩ x) fun _ => rfl

theorem twistDeg_bot : twistDeg J ⊥ = 0 := have ⟨_, _, F, _⟩ := exists_frame h; F.eq Bdl.bot tendsto_const_nhds (by simp [boxDeg])

theorem twistDeg_perm (g) (x : Bdl X) : twistDeg J (perm g X) = twistDeg J X :=
  have ⟨_, I, F, _⟩ := exists_frame h
  Frame.eq (I := fun n i => move g (I n i)) ⟨F.1, fun i => (F.2 i).move _⟩ (Invariant.bdl_perm g x) (F.tendsto x) fun n => by
    rw [boxDeg, boxDeg, ← move_sheaf, ← Hom.map_box, ← Hom.map_inf, height_move, Emb.rk_eq]

theorem twistDeg_add (u : Good U) (x : Bdl X) : twistDeg (fun i => J i + U) X = twistDeg J X + rk X * ∫ v, U v := by
  obtain ⟨K, I, F, -⟩ := exists_frame (J := Sum.elim J fun _ : Unit => -U) (by simp [h, u.neg])
  obtain ⟨_, b⟩ := F.1
  refine Frame.eq (I := fun n i => I n (.inl i)) ⟨⟨_, F.2 (.inr ())⟩, fun i => (F.2 _).of_eq (by simp)⟩ x
    (((F.pull .inl).tendsto x).add_const _) fun n => ?_
  simp [boxDeg, integral_add (b.1 n) u.integrable]; ring

theorem twistDeg_prod (h' : ∀ k, Good (J' k)) (x : Bdl X) (y : Bdl Y) : twistDeg (Sum.elim J J') (X.prod Y) = twistDeg J X + twistDeg J' Y := by
  obtain ⟨K, I, F, -⟩ := exists_frame (J := Sum.elim J J') (by simp [h, h'])
  refine F.eq (Bdl.prod x y) (((F.pull .inl).tendsto x).add ((F.pull .inr).tendsto y)) fun n => ?_
  have : sheaf (X.prod Y) ⊓ box (I n) = (sheaf X ⊓ box fun i => I n (.inl i)).prod (sheaf Y ⊓ box fun k => I n (.inr k)) := by
    ext; simp [sheaf_prod x y]; tauto
  simp [boxDeg, this]; ring

theorem twistDeg_exact (h' : ∀ k, Good (J' k)) {f : Mat ι κ} (l : ∀ i k, f.row k i ≠ 0 → J i ≤ᵐ[volume] J' k) (x : Bdl X) :
    twistDeg J X ≤ twistDeg J (X ⊓ ker f) + twistDeg J' (X.map f) := by
  obtain ⟨K, I, F, o⟩ := exists_frame (J := Sum.elim J J') (by simp [h, h'])
  have A := F.pull .inl
  have B := F.pull .inr
  refine le_of_tendsto_of_tendsto' (A.tendsto x) ((A.tendsto (by in_class)).add (B.tendsto (Bdl.map x))) fun n => ?_
  have m : (box fun i => I n (.inl i)) ≤ (box fun k => I n (.inr k)).comap f := fun x hx => by
    have := Fintype.ofFinite ι
    simp only [Lin.Sub.mem_comap, mem_box, Mat.app_eq_sum] at hx ⊢
    refine fun k => fun_sum_mem (x := fun i _ => f.row k i • x i) fun i _ => ?_
    by_cases z : f.row k i = 0
    · simp [z]
    · exact zsmul_mem (o n (.inl i) (.inr k) (l i k z) (hx i)) (f.row k i)
  have a := height_anti (F := (sheaf X ⊓ box fun i => I n (.inl i)).map f) (le_inf
    (le_sheaf (Bdl.map x) (by rw [Hom.map_map, A.sat_inf x])) (map_le_iff.2 (inf_le_right.trans m)))
    (by rw [Hom.map_map, A.sat_inf x, B.sat_inf (Bdl.map x)])
  simp only [boxDeg, ← rk_exact f X]
  rw [sheaf_inf x (by in_class), sheaf_ker, inf_right_comm (sheaf X)]
  linarith [height_exact f (sheaf X ⊓ box fun i => I n (.inl i))]

theorem twistDeg_sub_mono (h' : ∀ i, Good (J₁ i)) (l : J ≤ J₁) (x' : Bdl X') (x : Bdl X) (k : X' ≤ X) :
    twistDeg J₁ X' - twistDeg J X' ≤ twistDeg J₁ X - twistDeg J X := by
  obtain ⟨K, I, F, o⟩ := exists_frame (J := Sum.elim J J₁) (by simp [h, h'])
  have A := F.pull .inl
  have B := F.pull .inr
  refine le_of_tendsto_of_tendsto' ((B.tendsto x').sub (A.tendsto x')) ((B.tendsto x).sub (A.tendsto x)) fun n => ?_
  have := len_mono_left (G := box fun i => I n (.inl i)) (inf_le_inf_right (box fun i => I n (.inr i)) (sheaf_mono x k)) (by rw [A.sat]; simp)
  simp only [len_eq, inf_assoc, inf_eq_right.2 (box_mono fun i => o n (.inl i) (.inr i) (.of_forall (l i)))] at this
  unfold boxDeg; linarith

theorem exists_continuous : ∃ f : L.Sub ι → ℝ, Continuous f ∧ ∀ X, Bdl X → f X = twistDeg J X + ht X := by
  have := Fintype.ofFinite ι
  obtain ⟨U, u, l⟩ : ∃ U, Good U ∧ ∀ i, |J i| ≤ U := ⟨∑ i, |J i|, Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => (h i).sup (h i).neg,
    fun i => Finset.single_le_sum (fun i _ => abs_nonneg (J i)) (Finset.mem_univ i)⟩
  have c {U} (u : Good U) {X : L.Sub ι} (x : Bdl X) : twistDeg (fun _ => U) X = -ht X + rk X * ∫ v, U v := by
    simpa [twistDeg_zero x] using twistDeg_add (fun _ => .zero) u x
  obtain ⟨f, k, e⟩ := LipschitzOnWith.extend_real (f := fun X => twistDeg J X + ht X) (s := {X | Bdl X}) <|
      .of_le_add_mul' (∫ v, U v) fun X (x : Bdl X) Y (y : Bdl Y) => by
    have a := twistDeg_sub_mono h (fun _ => u) (fun i => (le_abs_self _).trans (l i)) (Bdl.inf x y) x inf_le_left
    have b := twistDeg_sub_mono (fun _ => u.neg) h (fun i => neg_le.1 ((neg_le_abs _).trans (l i))) (Bdl.inf x y) y inf_le_right
    rw [c u x, c u (Bdl.inf x y)] at a
    rw [c u.neg y, c u.neg (Bdl.inf x y), integral_neg'] at b
    rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y]; linarith
  exact ⟨f, k.continuous, fun X x => (e x).symm⟩

end GaussianFoundations.Parts
