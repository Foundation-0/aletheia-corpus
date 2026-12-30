module

public import AbcConjecture.Foundations.JetTheory.SubspacePoints.Gradings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

namespace SubspacePoints
private def hyperplanePointOn (D : Digits W) (η l : ℝ) (G : UniformVariablePoint W j) (g : FinitaryGLZModPow p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (finsetBoxSum t (fun a => pt G (a ≠ i) (fE (fr g a))) ⊞₂ finsetBoxSum t fun a => LiftedLevelPoint D η l j (fE (fr 1 a))) ⊞₂
    negCoordinateFiltration W (nmS (p ^ (j + 1)) ιE t)

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G) {g : FinitaryGLZModPow p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem fix_parts (hg : ∀ a, (fr g a).support ⊆ {a, i}) (hi : i ∈ t) :
    Fix (CoordinateRestriction₂ (nmS (p ^ (j + 1)) ιE t)) (finsetBoxSum t fun a => pt G (a ≠ i) (fE (fr g a))) ∧
      Fix (CoordinateRestriction₂ (nmS (p ^ (j + 1)) ιE t)) (finsetBoxSum t fun a => LiftedLevelPoint D η l j (fE (fr 1 a))) :=
  ⟨(polarCone_and_fix_finsetBoxSum_point h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (polarCone_and_fix_finsetBoxSum_Cp h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem yOn_livesOn (hg : ∀ a, (fr g a).support ⊆ {a, i}) (hi : i ∈ t) :
    LivesOn (nmS (p ^ (j + 1)) ιE t) (hyperplanePointOn D η l G g i t) :=
  have cone := (cone_livesOn (X := W.M.F) (nmS (p ^ (j + 1)) ιE t)).1
  cone.box _ (cone.box _ ((fix_parts h hG hg hi).1.livesOn (dependsOn_coordinateRestriction₅ _)) _
    ((fix_parts h hG hg hi).2.livesOn (dependsOn_coordinateRestriction₅ _))) _ (block_names_neg_eq_negT₂ (W := W) _ ▸ block_names_on_iff_livesOn₂.1 (Blk.on_top _).2)
private theorem yOn_insert (hg : ∀ a, (fr g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : fr g a = eA a) : hyperplanePointOn D η l G g i (insert a t) = hyperplanePointOn D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := fix_parts h hG hg hi
  have u : Unif (fE (eA a : AA p j)) := unif_frameVector 1 a
  have duo := duo_fOf_Cp_of_unif h hG u
  have flat : FlatOn (insert a t) fun a => LiftedLevelPoint D η l j (fE (fr 1 a)) :=
    flatOn_of_indep (Z := fun a => fE (fr 1 a)) (indep_fr 1 _) fun a _ => inInvariantPolarCone_and_fix_Cp h hG (unif_frameVector 1 a)
  have top : FZ W (fE (eA a : AA p j)) = FZ W (CoordinateRestriction₂ (nmS (p ^ (j + 1)) ιE {a})) := by
    rw [varFiltration_nameSet, finsetBoxSum_singleton, fE, form_single, ← (is_coord (two_le p j) _).top, block_names_top_eq_FZ]
  have names : nmS (p ^ (j + 1)) ιE (insert a t) = nmS (p ^ (j + 1)) ιE t ∪ nmS (p ^ (j + 1)) ιE {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have on₁ := (((cone_fix _).1.box _ f₁ _ f₂).livesOn (dependsOn_coordinateRestriction₅ _)).mono (names.ge.trans' Finset.subset_union_left)
  have on₂ := ((fix_varFiltration (W := W) ⟨_, dependsOn_coordinateRestriction₅ _⟩).livesOn (dependsOn_coordinateRestriction₅ _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [hyperplanePointOn, hyperplanePointOn, (flatOn_pt h hG g _ (· ≠ i)).insert ha, flat.insert ha,
    pt_pos G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show fr (1 : FinitaryGLZModPow p j) a = eA a from rfl,
    (N_prod_var (indep_name ha) duo.inN duo.inN' duo.box duo.fix duo.fix' f₁ f₂).2.2, hG.f_compl h u, top,
    box_comm (FZ W _), ← assoc_neg on₁ on₂, names, ← negCoordinateFiltration_eq_box_union (disjoint_nameSet (by simpa using ha))]
private theorem yOn_mono (hg : ∀ a, (fr g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, fr g a = eA a)
    {t' : Finset ℕ} (ht : t ⊆ t') : hyperplanePointOn D η l G g i t' = hyperplanePointOn D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [yOn_insert h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem exists_yOn {φ : Form p} (hφ : FinForm p φ) : ∃ (g : FinitaryGLZModPow p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ fr g i = eA i ∧ (∀ a, (fr g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → hyperplaneDigitPoint D η l G 1 φ d = hyperplanePointOn D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := exists_hyp_frame (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : zB G (LinearMap.ker φ ⊓ SubspaceAtIndex p d) d = finsetBoxSum (Finset.range d) fun a => pt G (a ≠ i) (fE (fr g a)) :=
    (subspacePoint_eq_of_adapted h hG (ad d sub)).trans (finsetBoxSum_congr₂ fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := fix_parts h hG supp (sub hi)
  rw [← yOn_mono h hG supp hi off sub, hyperplaneDigitPoint, z, OppositeSubspacePoint, hyperplanePointOn]
  exact assoc_neg (f₁.livesOn (dependsOn_coordinateRestriction₅ _)) (f₂.livesOn (dependsOn_coordinateRestriction₅ _))
end SubspacePoints
open SubspacePoints

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G) {d : ℕ}
include h hG
variable {φ : Form p} (hφ : FinForm p φ)
include hφ
theorem hyperplanePoint_eq_stage (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : yH D η l G φ = hyperplaneDigitPoint D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := exists_yOn h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [yH, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem hyperplanePoint_inN_and_livesOn : InInvariantPolarCone (yH D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    LivesOn (s.image fun i => nm (p ^ (j + 1)) (ιE i)) (yH D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [hyperplanePoint_eq_stage h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨opp, inN, on, keeps, -⟩ := Vf_keeps_oppositeSubspacePoint h hG (in_one d)
    simpa [hyperplaneDigitPoint] using (N'_shift opp ⟨(subspacePoint_inN_fix_inner_nonneg h hG le_rfl).1, _, livesOn_subspacePoint h hG le_rfl⟩ ⟨inN, _, on⟩
      (subspacePoint_inN_fix_inner_nonneg h hG inf_le_right).1 (keeps (LinearMap.ker φ ⊓ SubspaceAtIndex p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := exists_yOn h hG hφ
    rw [e d hd]
    exact (yOn_livesOn h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem eventually_inner_Vd_hyperplanePoint : ∀ᶠ d in atTop, ip (StandardFrameSum G d) (yH D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨opp, -, -, keeps, -⟩ := Vf_keeps_oppositeSubspacePoint h hG (in_one d)
  have par : ∀ Bs ≤ SubspaceAtIndex p d, HCone.Par (OppositeSubspacePoint D η l 1 d) (SubspacePointAtIndex G d) (zB G Bs d) := fun Bs hB =>
    HCone.Par.symm ((opp.keeps_iff _).1 (keeps Bs d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [hyperplanePoint_eq_stage h hG hφ fun i hi => hd₀ i (hd.trans hi), hyperplaneDigitPoint, ← subspacePoint_bot h hG,
    HCone.Par.inner_box_of_parallel ((box_comm _ _).trans opp) (par _ inf_le_right) bot, (inner_subspacePoint_and_box_sup_inf h hG bot_le inf_le_right).1]
  rw [HCone.Par, SubspacePointAtIndex, (inner_subspacePoint_and_box_sup_inf h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem hyperplanePoint_lapply (i : ℕ) : yH D η l G (Finsupp.lapply i) =
    G.up (j + 1) (fE (eA i)) ⊞₂ (LiftedLevelPoint D η l j (fE (eA i)) ⊞₂ (frBlk ιE (1 : FinitaryGLZModPow p j) i).neg W) := by
  have val : ∀ a, (Finsupp.lapply i : Form p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have far : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : Form p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : FinForm p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, far⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := exists_yOn h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := fix_parts h hG supp hi
  rw [hyperplanePoint_eq_stage h hG hφ far, e _ far, hyperplanePointOn, ← assoc_neg (f₁.livesOn (dependsOn_coordinateRestriction₅ _)) (f₂.livesOn (dependsOn_coordinateRestriction₅ _)),
    finsetBoxSum_singleton, finsetBoxSum_singleton, pt_neg G (by simp), self, nmS, Finset.image_singleton, Blk.neg, frBlk, map_one,
    one_smul]
  rfl

end AbcFoundations.JetTheory
