import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.AgreementStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace FreshMeanBound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ}

def diagWt {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 := fun q => if q.2 = j then c q.1 else 0

theorem diagWt_smul {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : diagWt j (t • c) = t • diagWt j c := by
  funext q
  simp only [diagWt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem gram_diagWt {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (diagWt j c x : ℝ) * Heights.gram ρ n κ x y * diagWt j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [diagWt, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [Heights.gram, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [diagWt, h]) (by simp)]
  simp [diagWt, Heights.gram]
  ring

omit [Fact p.Prime] in
theorem unif_left {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z : A → NameSampleSpace → ZMod (p ^ n)) (V : B → NameSampleSpace → ZMod (p ^ n))
    (hU : Unif fun ω α => Sum.elim Z V α ω) : Unif fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (JetTheory.balanced_hom f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem isFrame_updateRow {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (Witt p)} {α γ : σ}
    (hαγ : α ≠ γ) (s : Witt p) (hw : IsFrame w) : IsFrame (w.updateRow α (w α + s • w γ)) := by
  rw [IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}

theorem point_zero (hξ : IsFrameRule ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (hU : Unif fun ω α => Z α ω) (hw : IsFrame w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem point_boxSum (hξ : IsFrameRule ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (hU : Unif fun ω α => Z α ω) (hw : IsFrame w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    JetTheory.finsetBoxSum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (point_zero hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons, hξ.add Z w _ _ hU hw]
  rw [JetTheory.finsetBoxSum, key, Finset.sum_map_toList]

theorem point_row (hξ : IsFrameRule ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ] [DecidableEq ρ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (M : Matrix ρ A (Witt p)) (hU : Unif fun ω α => Z α ω) (hM : IsFrame M) (j : Fin n)
    (r : ρ) {v : A → Witt p} (hv : M r = v) :
    ξ Z M (diagWt j (Pi.single r 1)) = ξ Z (singleRow v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst hv
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show diagWt j (Pi.single r 1) (r, j') = (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [diagWt, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [diagWt, this]

theorem point_pull (hξ : IsFrameRule ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (V : B → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p))
    (a : σ × Fin n → ℝ≥0) (hU : Unif fun ω α => Sum.elim Z V α ω) (hw : IsFrame w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact unif_left Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem point_shearSum (hξ : IsFrameRule ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (a : σ × Fin n → ℝ≥0) (α : σ) (χ : σ → Witt p)
    (hU : Unif fun ω α => Z α ω) (hw : IsFrame w)
    (hlev : ∀ γ m, lev (fun j => a (α, j)) m ≤ lev (fun j => a (γ, j)) m) (s : Finset σ) (hs : α ∉ s) :
    IsFrame (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have hne : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : Witt p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne hne.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.shear Z _ a α γ 0 (χ γ) hne hU hf fun m => by simpa using hlev γ m).trans he⟩
    simpa using isFrame_updateRow hne (χ γ) hf


def setRow {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → Witt p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def leaf {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ) (t : L → Kb p)
    (i : N) (l : L) : A ⊕ N × L → Witt p :=
  Sum.elim (Pi.single (k l) ((p : Witt p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ) (t : Fin (L + 1) → Kb p)

def bigFrame (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (Witt p) :=
  Matrix.of fun r => r.elim (Sum.elim (leafSum k c t) 0) fun q =>
    if q.2 = Fin.last L then setRow q.1 else leaf k c t q.1 q.2

def pick {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) : Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem pick_injective {N : ℕ} (i : Fin (N + 1)) : Function.Injective (pick (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [pick, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [pick, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [pick, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def setFrame {N : ℕ} (i : Fin (N + 1)) : Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (Witt p) :=
  Matrix.of fun r => r.elim (setRow i) fun l => if l = Fin.last L then Sum.elim (leafSum k c t) 0 else leaf k c t i l

def leafFrame {N : ℕ} (i : Fin (N + 1)) : Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (Witt p) :=
  Matrix.of fun r => r.elim (setRow i) (leaf k c t i)

def shearCoeff (r : Option (Fin (L + 1))) : Witt p := r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem setFrame_eq {N : ℕ} (i : Fin (N + 1)) : setFrame k c t i = (bigFrame k c t N).submatrix (pick i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [setFrame, bigFrame, pick]
  · by_cases hl : l = Fin.last L <;> simp [setFrame, bigFrame, pick, hl]

omit [NeZero p] in
theorem leafFrame_eq {N : ℕ} (i : Fin (N + 1)) : leafFrame k c t i = (setFrame k c t i).updateRow (some (Fin.last L))
    (setFrame k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)), (shearCoeff γ : Witt p) • setFrame k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [shearCoeff])]
  have hne : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [leafFrame, setFrame, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [leafFrame, setFrame, shearCoeff, leaf, setRow, leafSum, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [leafFrame, setFrame, shearCoeff, leaf, setRow, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [hne]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [leafFrame, setFrame, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem isFrame_bigFrame (N : ℕ) (hw : IsFrame (singleRow (leafSum k c t))) : IsFrame (bigFrame k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold IsFrame
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (bigFrame k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have hset : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [bigFrame, setRow] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [bigFrame]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [bigFrame, setRow, Ne.symm hi]
        · simp [bigFrame, leaf, hl]
  have hleaf : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [bigFrame, leaf, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [bigFrame]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [hset]
          · simp [bigFrame, setRow, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [bigFrame, leaf, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact hset i
    | cast m => exact hleaf i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, bigFrame, singleRow, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def setWt (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def meanWt (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 := fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem sum_setWt (N : ℕ) (j : Fin n) :
    ∑ i, diagWt j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • setWt (L := L) N i) = diagWt j (meanWt N) := by
  funext ⟨r, j'⟩
  simp only [diagWt, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, setWt, meanWt]
    · simp [h, setWt, meanWt]
  · simp [h]

variable {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}

theorem freshTerm_eq (hξ : IsFrameRule ζ ξ κ) [Fintype A] (Z : A → NameSampleSpace → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → NameSampleSpace → ZMod (p ^ n)) (j : Fin n) (hU : Unif fun ω α => Sum.elim Z V α ω)
    (hw : IsFrame (singleRow (leafSum k c t))) (i : Fin (N + 1)) :
    freshTerm ξ Z V k c t j i = ξ (Sum.elim Z V) (bigFrame k c t N) (diagWt j (setWt N i)) := by
  have hB := isFrame_bigFrame k c t N hw
  have hF : IsFrame (setFrame k c t i) := by
    rw [setFrame_eq]
    exact hB.comp _ (pick_injective i)
  obtain ⟨hG, hGe⟩ := point_shearSum hξ (Sum.elim Z V) (setFrame k c t i) (diagWt j 1) (some (Fin.last L)) shearCoeff
    hU hF (fun _ _ => by simp [diagWt]) (Finset.univ.erase (some (Fin.last L))) (Finset.notMem_erase _ _)
  rw [← leafFrame_eq] at hG hGe
  have hrow : (fun l => ξ (Sum.elim Z V) (singleRow (leaf k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (leafFrame k c t i) (diagWt j (Pi.single (some l) 1)) :=
    funext fun l => (point_row hξ _ _ hU hG j (some l) (v := leaf k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (singleRow (setRow i)) (Pi.single ((), j) 1) ⊞₂
    JetTheory.finsetBoxSum Finset.univ (fun l => ξ (Sum.elim Z V) (singleRow (leaf k c t i l)) (Pi.single ((), j) 1)) = _
  rw [hrow, ← point_row hξ _ _ hU hG j none (v := setRow i) rfl, point_boxSum hξ _ _ hU hG, ← hξ.add _ _ _ _ hU hG]
  have hsum : diagWt j (Pi.single none 1) + ∑ l, diagWt j (Pi.single (some l) 1) =
      diagWt j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [diagWt, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, hGe, hξ.sub _ (bigFrame k c t N) ⟨pick i, pick_injective i⟩ _ hU hB ?_]
  · congr 1
    · exact setFrame_eq k c t i
    funext ⟨r, j'⟩
    show diagWt j 1 (r, j') = diagWt j (setWt N i) (pick i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [diagWt, setWt, pick, h]
      · by_cases hl : l = Fin.last L <;> simp [diagWt, setWt, pick, h, hl]
    · simp [diagWt, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [pick]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [pick, hl]⟩ hr
        · exact absurd ⟨some l, by simp [pick, hl]⟩ hr
      · simp [diagWt, setWt, hi]

end Frames

end FreshMeanBound

open FreshMeanBound in
theorem freshMeanBound : FreshMeanBound := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [singleRow, leafSum]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := isFrame_bigFrame k c t N hw
  have hfun : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • freshTerm ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (bigFrame k c t N) (diagWt j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • setWt N i)) :=
    funext fun i => by rw [freshTerm_eq k c t hξ Z V j hU hw i, diagWt_smul, hξ.smul _ _ _ _ hU hB]
  rw [hfun, point_boxSum hξ _ _ hU hB, sum_setWt,
    (point_pull hξ Z V _ _ hU hw).trans (point_row hξ _ _ hU hB j none (v := Sum.elim (leafSum k c t) 0) rfl).symm,
    dist_sq_eq, ← coneInner_self, ← coneInner_self, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
    gram_diagWt, gram_diagWt, gram_diagWt]
  apply le_of_eq
  simp [Fintype.sum_option, meanWt, Pi.single_apply]
  field_simp
  ring

end AbcNumberFields.DegreeFree.Continued
