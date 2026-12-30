module

public import AbcConjecture.Foundations.JetTheory.Order

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

variable {Γ Δ : Type}

theorem conj_unif [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : ∃ g : Ren, variableMap₂ g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem conj_over [Fintype Γ] {E E' : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (h : Unif E) (h' : Unif E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : Ren, variableMap₂ g E = E' ∧ variableMap₂ g Z = Z := by
  have law : SameLaw (pair E Z) (pair E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.pair i.2.1) (h'.1.pair i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem variable_fixed_of_funOf {g : Ren} {Z : NameSampleSpace → Γ} {E : NameSampleSpace → Δ} (h : FunOf E Z) (hg : variableMap₂ g Z = Z) : variableMap₂ g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem dependsOn_coordinateRestriction₄ (I : Finset Name) : DependsOn (CoordinateRestriction₂ I) (I : Set Name) :=
  fun _ _ h => funext fun n => h n n.2

theorem exists_fresh_dep (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset Name) :
    ∃ (E : NameSampleSpace → Γ) (J : Finset Name), Disjoint I J ∧ Unif E ∧ DependsOn E (J : Set Name) := by
  obtain ⟨E, J, hd, hE, hB⟩ := exists_fresh Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (CoordinateRestriction₂ J) := hB.trans (ker_varMove 1 (CoordinateRestriction₂ J)).symm
  have : Setoid.ker E ω ω' := ker ▸ dependsOn_coordinateRestriction₄ J h
  exact this

theorem exists_iid [Fintype Γ] {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (hi : Indep E Z) :
    ∃ (Wv : ℕ → NameSampleSpace → Γ) (g : ℕ → Ren), Wv 0 = E ∧ IsIidOver Z Wv g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.pair hi.2.1
  obtain ⟨f, hf, disj⟩ := exists_seq_of_forall_finset_exists
    (fun x : (NameSampleSpace → Γ) × Finset Name => Unif x.1 ∧ DependsOn x.1 (x.2 : Set Name) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, hE', dep⟩ := exists_fresh_dep Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨hE', dep, hd.1⟩, hd.2⟩
  let Wv : ℕ → NameSampleSpace → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have unif : ∀ l, Unif (Wv l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (Wv i) (pair Z fun ω (l : Fin i) => Wv l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine indep_of_disjoint (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (disj l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => conj_over hE (unif l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨Wv, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem leUpToDist_of_unif_pair {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : NameSampleSpace → Γ} (h : Unif (pair E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : LeUpToDist δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := conj_unif h hF
  obtain rfl : variableMap₂ g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : variableMap₂ g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hE', hi⟩ := unif_pair_iff.1 h
  have sum : Unif fun ω => E ω + E' ω := (hi.shear hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, g_box, g_box, hx g _ sum, hx g _ hE, hy g _ hE'] at hd
  exact hd

theorem leShift_all [Fintype Δ] {x : (NameSampleSpace → Γ) → W.M.F} {y : (NameSampleSpace → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : NameSampleSpace → Γ} {X : NameSampleSpace → Δ} (h : Unif (pair E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : NameSampleSpace → Δ) (hX' : Unif X') :
    LeShift δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := conj_unif h (unif_pair_iff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : variableMap₂ g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : variableMap₂ g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := unif_pair_iff.1 h
  have sum : Unif fun ω => E ω + f (X ω) := (hi.shear hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, g_box, g_box, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem dist_smul_proj_le {g : Ren} {Z : NameSampleSpace → Δ} (h : FunOf Z (variableMap₂ g Z)) (h' : FunOf (variableMap₂ g Z) Z) (v : W.M.F) :
    dist (g • prZ Z v) (prZ Z v) ≤ dist (g • v) v := by
  rw [renaming_smul_proj, ← proj_congr_of_funOf h h']
  simpa [prZ] using (Hadamard.proj_lip ((cone_fix Z).1.cconv (cone_fix Z).2)).dist_le_mul (g • v) v

theorem fix_proj (Z : NameSampleSpace → Δ) (v : W.M.F) : Fix Z (prZ Z v) := (proj_cone (cone_fix Z).1 (cone_fix Z).2 v).1

theorem proj_eq_self_of_fix {Z : NameSampleSpace → Δ} {v : W.M.F} (h : Fix Z v) : prZ Z v = v :=
  Hadamard.proj_eq_self ((cone_fix Z).1.cconv (cone_fix Z).2) h

theorem fix_box {Z : NameSampleSpace → Δ} {x y : W.M.F} (hx : Fix Z x) (hy : Fix Z y) : Fix Z (x ⊞₂ y) :=
  (cone_fix Z).1.box x hx y hy

theorem fix_smul {Z : NameSampleSpace → Δ} {x : W.M.F} (hx : Fix Z x) (c : ℝ≥0) : Fix Z (c • x) := (cone_fix Z).1.smul c x hx

end AbcFoundations.JetTheory.MinimizerSplitting
