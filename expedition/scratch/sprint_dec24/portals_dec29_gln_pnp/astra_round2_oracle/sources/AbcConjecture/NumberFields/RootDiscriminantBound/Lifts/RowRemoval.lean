import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

namespace LiftRemove

theorem linearIndependent_translates {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have hv : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM hv) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def bigRows (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then form w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem form_shift (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    form u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * form u α (k β) := by
  simp only [form, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring


theorem pulls_shift [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, form w α (k β) = 0) (i : ι) :
    Pulls (shift k i) (Sum.elim w w') fun α => bigRows w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, form (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [form_shift]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [form, Fintype.sum_sum_type, bigRows]
    · rw [form_shift]
      simp [form, Fintype.sum_sum_type, Fintype.sum_prod_type, bigRows, mul_comm]

theorem frameAt_bigRows {A : Host} (P : A.FieldPair) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.O) (w' : σ' → 𝒜 → A.O) (k : σ' → 𝒜 → ℤ) (hw : FrameAt P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => form w' β (k β')).det)) :
    FrameAt P (bigRows (ι := ι) w w' k) := by
  set f : A.O →+* JetTheory.Kb P.1 := WittVector.constantCoeff.comp P.2 with hf
  have hdet : (Matrix.of fun β β' => f (form w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => form w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => form w' β (k β')) =
        Matrix.of fun β β' => f (form w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linearIndependent_translates (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw hdet
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [bigRows]
  · simp only [Matrix.of_apply, bigRows, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def transWeights (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def meanWeights (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem gramDist_sum_transWeights_le {A : Host} (S : Window A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : GramBounds) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    gd S (∑ i : Fin N, transWeights a i) (meanWeights (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.κ_nonneg))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, transWeights a i) (.inl α, j) : ℝ) -
      meanWeights (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, transWeights, meanWeights]
  have h2 : ∀ i β j, |((∑ i' : Fin N, transWeights a i') (.inr (i, β), j) : ℝ) -
      meanWeights (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, transWeights, meanWeights]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem pulls_inl [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    Pulls (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (bigRows (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [form, Fintype.sum_sum_type, bigRows]⟩

theorem repAt_mono (hatMono : AbcNumberFields.E.HatMono) {A : Host} {n : ℕ} {S : Window A n} {P : A.FieldPair}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → IVar} {w : σ → 𝒜 → A.O}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.RepAt P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.RepAt P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (hatMono _ _ _ _ _ hE hp)).trans he⟩

theorem nums {A : Host} {n : ℕ} {L : LiftScale A n} (hL : L.Units) :
    100 ≤ L.ε ∧ L.S.mg ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.lost ≤ L.μ₁ := by
  obtain ⟨⟨hU, hn0, hnU⟩, ⟨hlam, -, hkap⟩, -, hmargin, ⟨hlost, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have U1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have U0 : (0 : ℝ) < L.U := by linarith
  have nU : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast hnU
  have lam1 : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hlam
  have U6 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos U0 5]
  have J0 : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.laws.nonneg
  have Rm1 : (1 : ℝ) ≤ L.S.Rm := by exact_mod_cast L.S.one_le
  have U5 := pow_pos U0 5
  have U3 := pow_pos U0 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LiftScale.ε, le_div_iff₀ U5]
    linarith
  · have hmg : L.S.mg * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.mg ≤ 2 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3) := by
        rw [Window.mg]
        have : (L.S.Rm : ℝ) ^ 2 ≤ (L.S.Rm : ℝ) ^ 3 := pow_le_pow_right₀ Rm1 (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have lam2 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans lam1
      have e3 : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have e4 : 0 ≤ L.S.c₀ * (L.S.Rm : ℝ) ^ 3 := by positivity
      have e5 : 0 ≤ L.S.mg := by rw [Window.mg]; positivity
      calc L.S.mg * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 U3.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right e3 J0
    rw [LiftScale.h, le_div_iff₀ U3]
    exact hmg
  · rw [LiftScale.top, LiftScale.h]
    field_simp
  · rw [LiftScale.h]
    positivity
  · rw [LiftScale.ε]
    field_simp
  · nlinarith
  · have U15 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have U14 := pow_pos U0 14
    have J2 := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right U15 J2).trans hJ2
    rcases le_or_gt L.S.lost 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos U14.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.lost) ≤ (L.U : ℝ) ^ 15 * L.S.lost := by
        rw [e]
        nlinarith [mul_pos U14 h]
      nlinarith

theorem exp_error_terms_le_tolerance {A : Host} {n : ℕ} {L : LiftScale A n} (hL : L.Units) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.lP - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, hlP, hN, -⟩, -⟩ := hL
  have U1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have N1 : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have U15 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have U5 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have U20 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.lP - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.lP - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.lP - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hlP])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem exists_shift_moves {A : Host} {n : ℕ} {L : LiftScale A n} (hL : L.Units) (hBox : BoxFacts)
    (offMap : AbcNumberFields.E.OffMap) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → IVar) (V : Fin N × σ' → IVar)
    (hconf : IsConfiguration₂ (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : GG, Off (mvF g Z) (app (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have hcardx : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, offMap _ _ _ hg fun l v => v (.inl l)⟩)
    ((hBox (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x hconf).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v hv α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := hv _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have e3 : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, e3]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right hcardx (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem repAt_translate (hPoint : ExactPointLaws) (hMove : RepresentativeMoveLaws) {A : Host} {n : ℕ} {S : Window A n}
    {P : A.FieldPair} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → IVar} (hZ : ∀ l, JetTheory.Loc (Z l))
    (V : Fin N × σ' → IVar) (w : σ → 𝒜 → A.O) (w' : σ' → 𝒜 → A.O) (k : σ' → 𝒜 → ℤ)
    (hker : ∀ α β, form w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : GG) (hrep : S.RepAt P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => form w' β (k β')).det))
    (hoff : Off (mvF g Z) (app (shift k i) (Sum.elim Z V)) p') :
    S.RepAt P (Sum.elim Z V) (bigRows w w' k) (transWeights a i) (g • y) e (p - p') := by
  classical
  have hfr : FrameAt P (bigRows (ι := Fin N) w w' k) := frameAt_bigRows P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (hMove S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' hZ hoff (pulls_shift w w' k hker i)
  have hs := ((hPoint S P (bigRows w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (transWeights a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [transWeights]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [transWeights, this]

theorem repAt_mean (hPoint : ExactPointLaws) (hatMono : AbcNumberFields.E.HatMono) {A : Host} {n : ℕ}
    {S : Window A n} {P : A.FieldPair} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → IVar) (w : σ → 𝒜 → A.O) (w' : σ' → 𝒜 → A.O) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.RepAt P Z (bigRows w w' k) (∑ i : Fin N, transWeights a i) x e p)
    (hgd : gd S (∑ i : Fin N, transWeights a i) (meanWeights (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.RepAt P Z (bigRows (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hE' := hatMono _ _ _ _ _ hE hp
  have laws := hPoint S P (bigRows (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.pt (bigRows (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.pt (bigRows w w' k) (meanWeights (N : ℝ≥0) a) P E :=
    (laws.sub (τ := σ) Sum.inl (meanWeights (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [meanWeights]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.reduceFiltration₂ P x) (S.pt (bigRows w w' k) (meanWeights (N : ℝ≥0) a) P E)
        ≤ dist (A.reduceFiltration₂ P x) (S.pt (bigRows w w' k) (∑ i, transWeights a i) P E) +
          dist (S.pt (bigRows w w' k) (∑ i, transWeights a i) P E)
            (S.pt (bigRows w w' k) (meanWeights (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hE') (by rw [(laws.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end LiftRemove

open LiftRemove in
theorem liftRemoveOf : LiftRemoveOf := by
  intro hMostTorsionFarFromZeros hGram hPoint hMove hBox hSum hFin A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c hOk hσ'
    hker hdet hdetN hk hLift Z hZ
  obtain ⟨y, hyObj, hyRep⟩ := hLift Z hZ
  obtain ⟨-, -, -, -, offMap, -, -, freshEx, freshConf, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hatMono, -, confMono, -, -⟩ := AbcNumberFields.E.varTop
  obtain ⟨hε, hmg, htop, hh, hNε, hκ, hμ⟩ := nums hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_ge.1
  have htr : L.S.tr ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ pow_pos (by have := hL.U_ge.1; omega) _
  have hNR : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose Iα hIα using hZ.1
  have hZI : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion Iα : Finset Name) : Set Name) := fun l =>
    (hIα l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Iα (Finset.mem_univ l)))
  obtain ⟨V, I', hII', hV⟩ := freshEx (τ := Fin N × σ') (Finset.univ.biUnion Iα) fun _ => L.x
  have hconf : IsConfiguration₂ (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := freshConf Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV hII' (fun _ _ _ _ => rfl) hZI hZ
      (fun _ => le_rfl) (JetTheory.FiniteVariables.prob_eq_zero_of_forall_not fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → IVar) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact confMono _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add hOk.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨hπfam, hπB⟩ := exp_error_terms_le_tolerance hL hcard
  have hfam := (hBox (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x hconf).1 L.S
    (by rintro (l | m); exacts [hOk.big l, le_rfl])
  choose g hoff using exists_shift_moves hL hBox offMap z k Z V hconf hσ' hk
  have hunit := (hMostTorsionFarFromZeros L.S).unit _ (L.J ^ 2) hdet hdetN
  have hgood : L.S.Most (c * L.μ₁ + 2 * L.J ^ 2) fun P => FrameAt P (bigRows (ι := Fin N) w w' k) ∧
      ∀ i, L.S.RepAt P (Sum.elim Z V) (bigRows w w' k) (transWeights a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (hMostTorsionFarFromZeros L.S).mono ((hMostTorsionFarFromZeros L.S).and hyRep hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨frameAt_bigRows P w w' k hrep.1 hu, fun i => ?_⟩
    exact repAt_translate hPoint hMove hP hZ.1 V w w' k hker a y _ _ _ i (g i) hrep hu (hoff i)
  have hObj : ∀ i, A.Obj L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨hyObj.1.mv _, TameOperations.intLab_mv hyObj.2.1 _, (A.D_mv _ hyObj.1).trans_le hyObj.2.2⟩
  have hcardR : Fintype.card (Fin N) * L.ρ ≤ L.S.Rm := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.U_ge.1; omega)
      (by norm_num))) hL.low.1
  have hstep : D + c * L.h + L.S.mg ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast hOk.cnt
    have hU2 : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have hU24 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := hOk.ht
    rw [htop] at this ⊢
    nlinarith
  have htop0 : 0 ≤ L.top := by rw [htop]; positivity
  have hDsum : ∑ _i : Fin N, (D + c * L.h + L.S.mg) ≤ L.S.Dm := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNR]
    have hU14 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.mg) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right hU14 htop0
      _ ≤ L.S.Dm := hL.low.2.1
  obtain ⟨x, hxObj, hxRep⟩ := hSum L.S (Sum.elim Z V) (bigRows w w' k) (transWeights a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ hObj hcardR hDsum hgood
  have hgd : gd L.S (∑ i : Fin N, transWeights a i) (meanWeights (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := gramDist_sum_transWeights_le L.S hGram N a L.U (by exact_mod_cast hOk.sum)
    have h0 : 0 ≤ gd L.S (∑ i : Fin N, transWeights a i) (meanWeights (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [hNR, mul_div_assoc', hNε]
        ring
      rw [e, hNR]
      have U16 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have U1 : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ U16, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast hN0)
      (show 0 < L.ε / 5 by linarith)]
  have hmean : L.S.IsRep (Sum.elim Z V) (bigRows (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.tr + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lost) := by
    refine (hMostTorsionFarFromZeros L.S).mono hxRep (by simp) fun P hP hrep => ?_
    have h := repAt_mean hPoint hatMono hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [hπB, hL.prob.1])
    refine repAt_mono hatMono h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.mg) := hxObj.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have hfamπ : L.S.Fam (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := hfam P hP
    exact ⟨E, hatMono _ _ _ _ _ hE hπfam⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := hOk.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', hy'Obj, hy'Rep⟩ := hFin L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (bigRows (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.tr + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lost) (by exact_mod_cast hN0) hxObj.1 hD hmean hfamπ hconf.1
    ((JetTheory.FiniteVariables.prob_eq_zero_of_forall_not fun ω ⟨α, h⟩ => h rfl).le.trans hL.prob.1.le)
    (pulls_inl w w' k) hOk.card hsum
  have herr : c * L.ε + L.S.tr + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lost ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [hNR]
    push_cast
    linarith
  exact ⟨y', hy'Obj, (hMostTorsionFarFromZeros L.S).mono hy'Rep hm fun P _ h => repAt_mono hatMono h herr le_rfl⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
