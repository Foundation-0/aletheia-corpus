import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb)

variable {p : ℕ} [Fact p.Prime]

private theorem isFrame_of_triangular {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (Witt p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : IsFrame w := by
  unfold IsFrame
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero]) (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem isFrame_row {A : Type} (v : A → Witt p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of fun (_ : Unit) => v) :=
  isFrame_of_triangular _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem p_dvd_of_coeff_zero (x : Witt p) (h : x.coeff 0 = 0) : (p : Witt p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : Witt p) ^ k * b, by ring⟩

private theorem exists_digits (n : ℕ) (x : Witt p) : ∃ t : ℕ → Kb p,
    (p : Witt p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : Witt p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := p_dvd_of_coeff_zero (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := Kb p)).map_sub y (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : Witt p) ^ c * WittVector.teichmuller p (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : Witt p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : Witt p) ^ c * WittVector.teichmuller p (t c) +
          (p : Witt p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : Witt p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by rw [← sub_sub, hy]; ring
      _ = (p : Witt p) ^ (n + 1) * z := by rw [hz]; ring

section Rows
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def mainRow (a : A) (k : J → A) (s : J → Witt p) (l : A) : Witt p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def leafRow (k : J → A) (s : J → Witt p) (b : Fin N × J) : A ⊕ (Fin N × J) → Witt p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def bigFrame (a : A) (k : J → A) (s : J → Witt p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (Witt p) :=
  Matrix.of fun α => α.elim (Sum.elim (mainRow a k s) 0) (leafRow k s)

private def copyFrame (a : A) (k : J → A) (s : J → Witt p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (Witt p) :=
  Matrix.of fun α => α.elim (Sum.elim (mainRow a k s) 0 - ∑ j ∈ t, leafRow k s (i, j)) fun j => leafRow k s (i, j)

private def intRow (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → Witt p}

omit [Fintype J] in
private theorem coeff_leafRow_inl (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (leafRow k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [leafRow, h, hka _ h]
  · simp [leafRow, h]

omit [DecidableEq J] in
private theorem mainRow_self (hka : ∀ j, k j = a → s j = 0) : mainRow a k s a = 1 := by
  simp only [mainRow, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem isFrame_bigFrame (hka : ∀ j, k j = a → s j = 0) : IsFrame (bigFrame (N := N) a k s) := by
  refine isFrame_of_triangular _ (fun α => α.elim (.inl a) .inr) none (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [bigFrame, mainRow_self hka]
    | some b => simp [bigFrame, leafRow]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [bigFrame] using coeff_leafRow_inl hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [bigFrame, leafRow, hb]

private theorem isFrame_copyFrame (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    IsFrame (copyFrame a k s i t) := by
  refine isFrame_of_triangular _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, leafRow k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [leafRow, h, hka _ h]
        · simp [leafRow, h]
      simp [copyFrame, mainRow_self hka, Finset.sum_apply, this]
    | some j => simp [copyFrame, leafRow]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [copyFrame] using coeff_leafRow_inl hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [copyFrame, leafRow, hj]

private theorem copyFrame_insert (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (copyFrame a k s i t).updateRow none (copyFrame a k s i t none + ((p : Witt p) ^ 0 * -1) • copyFrame a k s i t (some j)) =
      copyFrame a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, copyFrame, Matrix.of_apply, Option.elim, Finset.sum_insert hj, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [copyFrame, Matrix.updateRow_ne]

private theorem copyFrame_univ (i : Fin N) :
    copyFrame a k s i Finset.univ none = fun β => ((intRow (J := J) a i β : ℤ) : Witt p) := by
  funext β
  cases β with
  | inl l =>
    simp only [copyFrame, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl, Finset.sum_apply, leafRow,
      mainRow, intRow]
    split_ifs <;> simp
  | inr b =>
    simp only [copyFrame, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr, Finset.sum_apply, leafRow,
      intRow, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2 (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end Rows

section Rule
variable [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ρ : CombOver W n} {κ : ℝ}

private def rowWeight {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem rowWeight_sum {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    rowWeight j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, rowWeight j₀ (e i) := by
  funext q
  simp only [rowWeight, Finset.sum_apply]
  split_ifs <;> simp

private theorem rowWeight_smul {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    rowWeight j₀ (c • e) = c • rowWeight j₀ e := by
  funext q
  simp only [rowWeight, Pi.smul_apply]
  split_ifs <;> simp

private theorem rowWeight_one {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    rowWeight j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, rowWeight j₀ (Pi.single α 1) := by
  rw [← rowWeight_sum]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem gram_rowWeight {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (rowWeight j₀ e x : ℝ) * Heights.gram σ n κ x y * (rowWeight j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [rowWeight, Heights.gram, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem rule_zero (hρ : IsFrameRule ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (E : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (hE : Unif fun ω α => E α ω) (hw : IsFrame w) :
    ρ E w 0 = 0 := by
  simpa [HCone.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem agree_sum {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b) (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem rule_row (hρ : IsFrameRule ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (E : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (hE : Unif fun ω α => E α ω) (hw : IsFrame w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (rowWeight j₀ (Pi.single α 1)) = ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [rowWeight, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [rowWeight, this]

private theorem dist_rowWeight (hρ : IsFrameRule ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] (E : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (hE : Unif fun ω α => E α ω)
    (hw : IsFrame w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (rowWeight j₀ e)) (ρ E w (rowWeight j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [hc_dist_sq, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, gram_rowWeight,
    gram_rowWeight, gram_rowWeight]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem rule_extend (hρ : IsFrameRule ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (Z : A → NameSampleSpace → ZMod (p ^ n)) (E : A ⊕ B → NameSampleSpace → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l)
    (hZ : Unif fun ω α => Z α ω) (hE : Unif fun ω α => E α ω) (v : A → Witt p)
    (hv : IsFrame (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have fam : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, hEZ]
  have hZ' : Unif fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [fam] using hZ
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' hv
  simp only [fam] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem rule_intRow (hρ : IsFrameRule ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → NameSampleSpace → ZMod (p ^ n)) (hE : Unif fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (Unif fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : Witt p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : Unif fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (JetTheory.balanced_hom f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : IsFrame (1 : Matrix Unit Unit (Witt p)) :=
    isFrame_of_triangular _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β) (1 : Matrix Unit Unit (Witt p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section Mean
variable [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ρ : CombOver W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A} {s : J → Witt p}

private def copyWeight (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def meanWeight (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem copy_shear (hρ : IsFrameRule ζ ρ κ) (E : A ⊕ (Fin N × J) → NameSampleSpace → ZMod (p ^ n))
    (hE : Unif fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) (t : Finset J) :
    ρ E (copyFrame a k s i t) (rowWeight j₀ fun _ => 1) = ρ E (copyFrame a k s i ∅) (rowWeight j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← copyFrame_insert i hj]
    exact hρ.shear E _ _ none (some j) 0 (-1) (by simp) hE (isFrame_copyFrame hka i t) fun _ => le_rfl

private theorem big_copy (hρ : IsFrameRule ζ ρ κ) (E : A ⊕ (Fin N × J) → NameSampleSpace → ZMod (p ^ n))
    (hE : Unif fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (bigFrame a k s) (rowWeight j₀ (copyWeight i)) =
      ρ E (copyFrame a k s i Finset.univ) (rowWeight j₀ fun _ => 1) := by
  rw [copy_shear hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (isFrame_bigFrame hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, bigFrame, copyFrame]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, rowWeight, copyWeight]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [rowWeight, copyWeight, this]

private theorem mean_smul (hρ : IsFrameRule ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → NameSampleSpace → ZMod (p ^ n))
    (hE : Unif fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (bigFrame a k s) (rowWeight j₀ (meanWeight (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (bigFrame a k s) (∑ i, rowWeight j₀ (copyWeight i)) := by
  rw [← hρ.smul _ _ _ _ hE (isFrame_bigFrame hka), ← rowWeight_sum, ← rowWeight_smul]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [meanWeight, copyWeight, Option.elim, Pi.smul_apply, Finset.sum_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [meanWeight, copyWeight, Finset.sum_apply]

private theorem mean_dist (hρ : IsFrameRule ζ ρ κ) (Z : A → NameSampleSpace → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → NameSampleSpace → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l) (hZ : Unif fun ω α => Z α ω)
    (hE : Unif fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => mainRow a k s) (Pi.single ((), j₀) 1))
        (ρ E (bigFrame a k s) (rowWeight j₀ (meanWeight (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have hv : IsFrame (Matrix.of fun _ : Unit => mainRow a k s) := isFrame_row _ a (by simp [mainRow_self hka])
  rw [rule_extend hρ Z E hEZ hZ hE _ hv,
    show (Matrix.of fun _ : Unit => Sum.elim (mainRow a k s) (0 : Fin (N + 1) × J → Witt p)) =
      Matrix.of fun _ : Unit => bigFrame a k s none from rfl,
    ← rule_row hρ E _ hE (isFrame_bigFrame hka) none j₀, dist_rowWeight hρ E _ hE (isFrame_bigFrame hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [meanWeight]
  field_simp
end Mean

theorem ordersAgreeOf : OrdersAgreeOf := by
  intro p _ _ W _ D S U lam m hU hI ok hleaf o ho ξ ξ' hξ hξ' A _ _ Z w hZ hw _
  have hZ' : Unif fun ω α => JetTheory.red p (o + 1) (Z α ω) := unif_red_pi hZ fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → Witt p := fun l => ((u⁻¹ : (Witt p)ˣ) : Witt p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have frame₀ : IsFrame (Matrix.of fun (α : Unit) l => ((u⁻¹ : (Witt p)ˣ) : Witt p) * w α l) :=
    isFrame_row w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => exists_digits (m + 1) (w₀ l)
  let t' : A → ℕ → Kb p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → Witt p := fun j => (p : Witt p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have cong : ∀ l, (p : Witt p) ^ (m + 1) ∣ w₀ l - mainRow a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, mainRow_self hka, sub_self]
      exact dvd_zero _
    · have e : mainRow a k s l = ∑ c ∈ Finset.range (m + 1), (p : Witt p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c => (p : Witt p) ^ c * WittVector.teichmuller p (t l c))]
        simp [mainRow, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have red₁ : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) = ξ Z (Matrix.of fun _ : Unit => mainRow a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (Witt p)ˣ) : Witt p)) hZ hw fun _ => Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ hZ frame₀ fun _ l => cong l)
  have red₂ : ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => mainRow a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (hξ'.2.unit _ w _ (fun _ => ((u⁻¹ : (Witt p)ˣ) : Witt p)) hZ' hw fun _ => Units.isUnit _).symm.trans
      (hξ'.1.1.congr _ _ _ _ hZ' frame₀ fun _ l => (pow_dvd_pow _ (by omega)).trans (cong l))
  rw [red₁, red₂]

  have key : ∀ N : ℕ, dist (ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => mainRow a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => mainRow a k s) (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * profileInnerProduct p (gam U) (gam U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) := fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.fresh (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z hZ hZ
    have hY' : Unif fun ω α => JetTheory.red p (o + 1) (Sum.elim Z V α ω) := unif_red_pi hY fun _ => by omega
    have big := isFrame_bigFrame (N := N + 1) hka
    have d₁ := mean_dist hξ.2 Z (Sum.elim Z V) (fun _ => rfl) hZ hY hka ⟨o, ho⟩
    have d₂ := mean_dist hξ'.2 (fun α ω => JetTheory.red p (o + 1) (Z α ω))
      (fun α ω => JetTheory.red p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := mean_smul hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := mean_smul hξ'.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have same : ξ (Sum.elim Z V) (bigFrame a k s) (rowWeight ⟨o, ho⟩ (meanWeight (N + 1))) =
        ξ' (fun α ω => JetTheory.red p (o + 1) (Sum.elim Z V α ω)) (bigFrame a k s)
          (rowWeight (Fin.last o) (meanWeight (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := rule_zero hξ.2 _ _ hY big
      have z₂ := rule_zero hξ'.2 _ _ hY' big
      beta_reduce at z₁ z₂
      refine agree_sum (fun b => ξ (Sum.elim Z V) (bigFrame a k s) b)
        (fun b => ξ' (fun α ω => JetTheory.red p (o + 1) (Sum.elim Z V α ω)) (bigFrame a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY big) (fun b b' => hξ'.2.add _ _ b b' hY' big) (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := big_copy hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := big_copy hξ'.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, rowWeight_one, rowWeight_one]
      have cf := isFrame_copyFrame hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := rule_zero hξ.2 _ _ hY cf
      have y₂ := rule_zero hξ'.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine agree_sum (fun b => ξ (Sum.elim Z V) (copyFrame a k s i Finset.univ) b)
        (fun b => ξ' (fun α ω => JetTheory.red p (o + 1) (Sum.elim Z V α ω)) (copyFrame a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => hξ'.2.add _ _ b b' hY' cf) (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := rule_row hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := rule_row hξ'.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [copyFrame_univ]
        have i₁ := rule_intRow hξ.2 (Sum.elim Z V) hY (intRow a i) (.inl a) (by simp [intRow])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := rule_intRow hξ'.2 _ hY' (intRow a i) (.inl a) (by simp [intRow]) (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.comb_single ok.pf i₁.1 () ⟨o, ho⟩, S.comb_single ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.G_up (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (gam U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, JetTheory.red_eq_cast (by omega : o + 1 ≤ m + 1), map_sum, map_mul,
            map_intCast])
      | some j =>
        have leaf : IsLeaf (leafRow k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2, Sum.inr_ne_inl, by simp [leafRow], by simp [leafRow, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [leafRow, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [leafRow, this]
        exact (hleaf o ho ξ ξ' hξ hξ' (Sum.elim Z V) (Matrix.of fun _ : Unit => leafRow k s (i, j)) hY
          (isFrame_row _ (.inr (i, j)) (by simp [leafRow])) leaf).symm
    rw [same] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => mainRow a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => mainRow a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := ξ' (fun α ω => JetTheory.red p (o + 1) (Sum.elim Z V α ω)) (bigFrame a k s)
      (rowWeight (Fin.last o) (meanWeight (N + 1)))
    have tri : dist x' x ≤ dist x' M + dist x M := (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C → d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg tri d₂ d₁
  by_contra hne
  have hd : 0 < dist (ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => mainRow a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => mainRow a k s) (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 hne) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * profileInnerProduct p (gam U) (gam U) * Fintype.card (A × Fin (m + 1))) /
      dist (ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => mainRow a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => mainRow a k s) (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * profileInnerProduct p (gam U) (gam U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * profileInnerProduct p (gam U) (gam U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end AbcNumberFields.DegreeFree
