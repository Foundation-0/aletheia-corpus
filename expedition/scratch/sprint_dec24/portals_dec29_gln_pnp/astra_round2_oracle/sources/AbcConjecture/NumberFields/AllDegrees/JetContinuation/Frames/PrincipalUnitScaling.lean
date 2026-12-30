import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.UnitStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.UnitLaw

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace OneUnitBaseFrom

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_of_isUnit_det {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (Witt p)}
    (hM : IsUnit M.det) : IsFrame M := by
  have hdet : IsUnit ((WittVector.constantCoeff : Witt p →+* JetTheory.Kb p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdet)
  unfold IsFrame
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem isFrame_diagonal {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → Witt p} (hd : ∀ r, IsUnit (d r)) :
    IsFrame (Matrix.diagonal d) :=
  isFrame_of_isUnit_det (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem isUnit_of_dvd_sub_one {v : Witt p} (hv : (p : Witt p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hv
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem lev_add_le {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : lev f (m + c) ≤ lev f m := by
  unfold lev
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem transvection_eq_updateRow {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : Witt p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (Witt p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → Witt p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hly : l = y
      · subst hly; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hly, Ne.symm hl, Ne.symm hly]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def pairFun {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (Witt p)ˣ) : ρ → Witt p :=
  fun r => if r = x then (v : Witt p) else if r = y then ((v⁻¹ : (Witt p)ˣ) : Witt p) else 1

theorem diagonal_pairFun {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (Witt p)ˣ) :
    Matrix.diagonal (pairFun x y v) = Matrix.transvection x y (v : Witt p) *
      (Matrix.transvection y x (-((v⁻¹ : (Witt p)ˣ) : Witt p)) * (Matrix.transvection x y (v : Witt p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : Witt p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hv : (v : Witt p) * ((v⁻¹ : (Witt p)ˣ) : Witt p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, pairFun, Matrix.diagonal_apply]
    by_cases hlx : l = x
    · rw [hlx]; simp [hxy.symm]
    · by_cases hly : l = y
      · rw [hly]; simp [hxy, hv]
      · simp [Ne.symm hlx, Ne.symm hly]
  · by_cases hry : r = y
    · rw [hry]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, pairFun, Matrix.diagonal_apply]
      by_cases hlx : l = x
      · rw [hlx]; simp [hxy.symm]
      · by_cases hly : l = y
        · rw [hly]; simp [hxy, hxy.symm]
        · simp [Ne.symm hlx, Ne.symm hly]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ hry,
        pairFun, Matrix.diagonal_apply, Matrix.one_apply, hrx, hry, ite_false]

section Keeps

variable [NeZero p] {W : JetTheory.ResData p} {n : ℕ} (ζ : Comb W n) (ξ : CombOver W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def Keeps (M : Matrix ρ ρ (Witt p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → NameSampleSpace → ZMod (p ^ n), Unif (fun ω α => E α ω) → ξ E M b = ζ E b

def MovesRows : Prop :=
  ∀ M : Matrix ρ ρ (Witt p), Keeps ζ ξ b M → ∀ (Z : ρ → NameSampleSpace → ZMod (p ^ n)) (w : Matrix ρ ρ (Witt p)),
    Unif (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) b = ξ Z w b

def ShearsRows : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : JetTheory.Kb p), x ≠ y →
    (∀ m, lev (fun j => b (x, j)) (m + c) ≤ lev (fun j => b (y, j)) m) →
    ∀ E : ρ → NameSampleSpace → ZMod (p ^ n), Unif (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (Witt p)).updateRow x (Pi.single x (1 : Witt p) +
        ((p : Witt p) ^ c * WittVector.teichmuller p t) • (Pi.single y (1 : Witt p) : ρ → Witt p))) b = ζ E b

variable {ζ ξ b}

theorem keeps_one (h : IsTorusRule ζ ξ) : Keeps ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem Keeps.mul (hR : MovesRows ζ ξ b) {M M' : Matrix ρ ρ (Witt p)} (hM : Keeps ζ ξ b M)
    (hM' : Keeps ζ ξ b M') : Keeps ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (isFrame_of_isUnit_det hM'.1)]; exact hM'.2 E hE⟩

theorem Keeps.of_congr (h : IsTorusRule ζ ξ) {M M' : Matrix ρ ρ (Witt p)} (hM : Keeps ζ ξ b M) (hdet : IsUnit M'.det)
    (hc : ∀ x y, (p : Witt p) ^ n ∣ M x y - M' x y) : Keeps ζ ξ b M' :=
  ⟨hdet, fun E hE => (h.congr E M M' b hE (isFrame_of_isUnit_det hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem keeps_teich (hS : ShearsRows ζ ξ b) {x y : ρ} (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : JetTheory.Kb p) : Keeps ζ ξ b (Matrix.transvection x y ((p : Witt p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [transvection_eq_updateRow hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact lev_add_le _ m c) E hE

theorem keeps_transvection (h : IsTorusRule ζ ξ) (hR : MovesRows ζ ξ b) (hS : ShearsRows ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : Witt p) : Keeps ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : Witt p, Keeps ζ ξ b (Matrix.transvection x y ((p : Witt p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (keeps_one h).of_congr h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one) fun r l => ?_
    have hdvd : (p : Witt p) ^ n ∣ (p : Witt p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := UnitOf.p_dvd_of_coeff_zero (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : Witt p) ^ j * s =
        (p : Witt p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : Witt p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (keeps_teich hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem keeps_pairFun (h : IsTorusRule ζ ξ) (hR : MovesRows ζ ξ b) (hS : ShearsRows ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (Witt p)ˣ) : Keeps ζ ξ b (Matrix.diagonal (pairFun x y v)) := by
  have T := keeps_transvection h hR hS hxy hb
  have T' := keeps_transvection h hR hS hxy.symm fun j => (hb j).symm
  rw [diagonal_pairFun hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem keeps_prod (h : IsTorusRule ζ ξ) (hR : MovesRows ζ ξ b) {ι : Type} (s : Finset ι) (f : ι → ρ → Witt p)
    (hf : ∀ k ∈ s, Keeps ζ ξ b (Matrix.diagonal (f k))) :
    Keeps ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using keeps_one h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end Keeps

section Points

variable [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}

def gramConst {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * Heights.gram σ n κ (β, j) (β, j') * a (β, j')

def baseWeight {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def freshWeight {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def copyWeight {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem zero_weight (hsmul : SmulLaw ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix ρ A (Witt p)) (hZ : Unif (fun ω α => Z α ω)) (hw : IsFrame w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := hsmul Z w 0 0 hZ hw
    _ = 0 := zero_smul' _

theorem eq_of_rows (hsub : SubLaw ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ] [Fintype τ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) {w w' : Matrix ρ A (Witt p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (hZ : Unif (fun ω α => Z α ω)) (hw : IsFrame w) (hw' : IsFrame w') (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hrow : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have hsm : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (hrow t) l
  exact (hsub Z w e b hZ hw hb).trans ((congrArg (fun M => ξ Z M _) hsm).trans (hsub Z w' e b hZ hw' hb).symm)

theorem weight_inl (h : IsTorusRule ζ ξ) (hsub : SubLaw ξ) {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B]
    [DecidableEq B] (E : σ → NameSampleSpace → ZMod (p ^ n)) (V : B → NameSampleSpace → ZMod (p ^ n)) (hE : Unif (fun ω α => E α ω))
    (hEV : Unif (fun ω α => Sum.elim E V α ω)) {d : σ → Witt p} {g : B → Witt p} (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (baseWeight a) = ξ E (Matrix.diagonal d) a := by
  have hdg : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ hEV (isFrame_diagonal hdg) (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : Unif (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have hpull := h.pull (Sum.elim E V) L (Matrix.diagonal d) a hEV hLU (isFrame_diagonal hd)
  simp only [hLE] at hpull
  refine (Eq.trans ?_ hpull.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem sum_gram {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * Heights.gram ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * Heights.gram ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [Heights.gram, Ne.symm hr']]

theorem gram_freshWeight {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (freshWeight (B := Fin N) a t x : ℝ) * Heights.gram (σ ⊕ σ × Fin N) n κ x y *
      freshWeight (B := Fin N) a t y = (t : ℝ) ^ 2 * N * gramConst κ a := by
  rw [sum_gram, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [freshWeight, gramConst, Heights.gram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem diagonal_row_eq {ρ : Type} [DecidableEq ρ] {f f' : ρ → Witt p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem sq_add_le_two_mul (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem dist_sq_le {κ : ℝ} (h : IsTorusRule ζ ξ) (hadd : AddLaw ξ) (hsmul : SmulLaw ξ) (hsub : SubLaw ξ)
    (hgram : GramLaw ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), MovesRows ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), ShearsRows ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) {u : σ → Witt p}
    (hE : Unif (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * gramConst κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.fresh (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → Witt p := fun r => (((hu r.1).unit⁻¹ : (Witt p)ˣ) : Witt p) with hg_def
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : IsFrame (Matrix.diagonal (Sum.elim u g)) :=
    isFrame_diagonal fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : IsFrame (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (Witt p)) := isFrame_of_isUnit_det (by simp)
  have hcopy : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (copyWeight a i) =
      ξ (Sum.elim E V) 1 (copyWeight a i) := by
    intro i
    have hk := keeps_prod (b := copyWeight a i) h (hR _) Finset.univ
      (fun β => pairFun (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => keeps_pairFun h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [copyWeight]) _)
    refine (eq_of_rows hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (isFrame_of_isUnit_det hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [copyWeight, hi]
    · rintro (β | β) <;> refine diagonal_row_eq ?_ <;>
        simp [pairFun, Finset.prod_ite_eq, hg_def, Function.Embedding.sumMap]
  have hall : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (∑ i ∈ s, copyWeight a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, copyWeight a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (zero_weight hsmul _ _ hV hUf).trans (zero_weight hsmul _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hadd _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (hcopy i) ih).trans (hadd _ _ _ _ hV h1f).symm)
  have hmean : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, copyWeight a i = baseWeight a + freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [copyWeight, baseWeight, freshWeight, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [copyWeight, baseWeight, freshWeight, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (baseWeight a + freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (baseWeight a + freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← hmean]
    exact (hsmul _ _ _ _ hV hUf).trans ((congrArg _ (hall Finset.univ)).trans (hsmul _ _ _ _ hV h1f).symm)
  have hbox : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (baseWeight a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (baseWeight a) ⊞₂ ξ (Sum.elim E V) 1 (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (hadd _ _ _ _ hV hUf).symm.trans (heq.trans (hadd _ _ _ _ hV h1f))
  have hX := weight_inl h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (Witt p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : Witt p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (baseWeight a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (baseWeight a)) h1).trans
      ((weight_inl h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (Witt p), IsFrame w →
      nrm (ξ (Sum.elim E V) w (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 = 1 / N * gramConst κ a := by
    intro w hw
    rw [← ConeCalculus.cone_inner_self_eq_norm_sq]
    refine (hgram _ _ _ _ hV hw).trans ((gram_freshWeight κ a N _).trans ?_)
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      nrm (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        nrm (ξ (Sum.elim E V) 1 (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (baseWeight a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [dist_box_self, hbox, dist_comm, dist_box_self]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (nrm (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          nrm (ξ (Sum.elim E V) 1 (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (nrm (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          nrm (ξ (Sum.elim E V) 1 (freshWeight (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) := sq_add_le_two_mul _ _
    _ = 4 * gramConst κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end OneUnitBaseFrom

open OneUnitBaseFrom in
theorem oneUnitBaseFrom : OneUnitBaseFrom := by
  intro hNL hAS hSub hGram hRow hTU hTS p _ _ W n ζ ξ κ hn hp2 hex htor hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, hSmul⟩ := hAS hNL p W n ζ ξ κ hn hp2 hex htor hT
  have key := fun (N : ℕ) (hN : 0 < N) => dist_sq_le htor hAdd hSmul (hSub hNL p W n ζ ξ κ hn hp2 hex htor hT)
    (hGram hNL p W n ζ ξ κ hn hp2 hex htor hT) 
    (fun b M hM Z w hZ hw => hRow hNL p W n ζ ξ κ hn hp2 hex htor hT M b hM.1 hM.2 Z w hZ hw)
    (fun b x y c t hxy hl E' hE' => hTS hNL hRow hTU p W n ζ ξ κ hn hp2 hex htor hT E' b x y c t hxy hE' hl)
    E a hE (fun β => isUnit_of_dvd_sub_one (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * gramConst κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have hd2 : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ hd2] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end AbcNumberFields.DegreeFree.Continued.Frames
