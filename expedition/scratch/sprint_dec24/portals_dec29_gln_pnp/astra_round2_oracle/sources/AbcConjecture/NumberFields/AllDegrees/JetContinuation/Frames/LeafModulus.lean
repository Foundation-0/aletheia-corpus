import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.ModulusStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TeichmullerScaling

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace LeafModulusOf

variable {p : ℕ} [Fact p.Prime]

theorem dist_lAut_smul {L : Type*} [RkLat L] (e : AbcFoundations.WittJets.ValuePreservingAut L) (x y : Fil L) :
    dist (e • x) (e • y) = dist x y :=
  Fil.dist_mapVal_of_inner _ _ _ (AbcFoundations.WittJets.ValuePreservingAut.inner_smul_smul₂ e x y)

def intRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem sum_intRow {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((intRow b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [intRow, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem unif_intRow {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → NameSampleSpace → ZMod q} (hY : Unif fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    Unif fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (JetTheory.balanced_hom f hf)

theorem unif_const {q : ℕ} [NeZero q] {E : NameSampleSpace → ZMod q} (hE : Unif E) : Unif fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (JetTheory.balanced_hom f hf)

theorem isFrame_row {C : Type} (w : Matrix Unit C (Witt p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : IsFrame w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem point_intRow {W : JetTheory.ResData p} [NeZero p] {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}
    (rule : IsFrameRule ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → NameSampleSpace → ZMod (p ^ n)} (hY : Unif fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((intRow b l d).map (Int.cast : ℤ → Witt p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := unif_const (unif_intRow hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((intRow b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => sum_intRow b l d (fun x => Y x ω) u
  have pull := rule.pull Y (intRow b l d) (1 : Matrix Unit Unit (Witt p)) a hY
    (by simpa only [sum_intRow] using hU)
    (isFrame_row _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem H_sub_le {q : ℕ} {U X X' : NameSampleSpace → ZMod q} (hX : JetTheory.Loc X) (hX' : JetTheory.Loc X') (d : ℤ) :
    JetTheory.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ JetTheory.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact JetTheory.H_mono ((hX.pair hX').funOf fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem dist_intRow_le {W : JetTheory.ResData p} [NeZero p] {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : IsFrameRule ζ ξ κ) (hz : IsZeta ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → NameSampleSpace → ZMod (p ^ n)} {V : B → NameSampleSpace → ZMod (p ^ n)}
    (hY : Unif fun ω α => Sum.elim Z V α ω) (hY' : Unif fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((intRow b k d).map (Int.cast : ℤ → Witt p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((intRow b k d).map (Int.cast : ℤ → Witt p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(JetTheory.H fun ω => Z k ω - Z' k ω) := by
  rw [point_intRow rule hY, point_intRow rule hY']
  refine (hz.mod _ _ _ (unif_intRow hY b k d) (unif_intRow hY' b k d)).trans ?_
  have hZ : JetTheory.Loc fun ω => Z k ω := hY.1.funOf fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : JetTheory.Loc fun ω => Z' k ω := hY'.1.funOf fun ω ω' e => congrFun e (Sum.inl k)
  have hH := H_sub_le (U := V b) hZ hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem leafRow_zero {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    leafRow b k c (0 : JetTheory.Kb p) = (intRow b k 0).map (Int.cast : ℤ → Witt p) := by
  ext u x
  rcases x with x | x <;> simp [leafRow, intRow, Pi.single_apply]

theorem scaleColumn_leafRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (JetTheory.Kb p)ˣ) :
    scaleColumn (Sum.inr b) t (leafRow b k c (t : JetTheory.Kb p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : JetTheory.Kb p) * (intRow b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → Witt p) u x := by
  ext u x
  rcases x with x | x <;> simp [leafRow, intRow, scaleColumn, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end LeafModulusOf

open LeafModulusOf MovesScalingOf in
theorem leafModulusOf : LeafModulusOf := by
  intro hNL p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' htor b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [leafRow_zero]
    exact dist_intRow_le rule hz hY hY' b k 0 j
  set tu : (JetTheory.Kb p)ˣ := Units.mk0 t ht
  set r := (intRow b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → Witt p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := htor b
  have hleaf : IsFrame (leafRow b k c t) := isFrame_row _ (Sum.inr b) (by simp [leafRow])
  have hrow : IsFrame r := isFrame_row _ (Sum.inr b) (by simp [r, intRow])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => tu.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → NameSampleSpace → ZMod (p ^ n)}, (Unif fun ω α => Y α ω) →
      ξ Y (scaleColumn (Sum.inr b) tu (leafRow b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (tu : JetTheory.Kb p) from rfl, scaleColumn_leafRow]
    exact rule.unit _ _ _ _ hY hrow hu
  set T := fun D => AbcFoundations.WittJets.ofUnit (N.tor p D (rootUnit D tu))
  have tends : ∀ {Y : A ⊕ B → NameSampleSpace → ZMod (p ^ n)}, (Unif fun ω α => Y α ω) →
      IsTorusLevel ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, Near (T D • ξ Y (leafRow b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (leafRow b k c t) a tu hleaf
  obtain ⟨c₁, h₁⟩ := tends hY hN
  obtain ⟨c₂, h₂⟩ := tends hY' hN'
  have near_dist : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → Near y y' e → dist y y' ≤ e :=
    fun y y' e he h => (hNL p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hD₁, hD₂, hD₃, hD₄⟩ := (h₁.and (h₂.and ((eventually_div_pow_le (p := p) c₁ (half_pos hε)).and
    (eventually_div_pow_le (p := p) c₂ (half_pos hε))))).exists
  have d₁ := near_dist _ _ _ (half_pos hε).le (hD₁.mono hD₃)
  have d₂ := near_dist _ _ _ (half_pos hε).le (hD₂.mono hD₄)
  have bound := dist_intRow_le rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← dist_lAut_smul (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (leafRow b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (leafRow b k c t) a)]

end AbcNumberFields.DegreeFree.Continued.Frames
