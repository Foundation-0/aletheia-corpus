module
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
public import AbcConjecture.NumberFields.Vojta.GaussMap.HeightOfBlocks
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.ChainRule

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open GaussHyp NumberField Height MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Gauss System
open Fintype (card)

namespace NormalBoundWith

variable {S : System} (lead : S.B → S.σ)

def embed : S.Free lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def dehom : S.σ ⊕ S.ν → MvPolynomial (S.Free lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem pderiv_dehom (m : S.Free lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (dehom lead o) = if o = embed lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [dehom, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [embed, eq_comm, Subtype.ext_iff]
    · simp only [dehom, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [embed, this]
      · simp [embed]
  · simp only [dehom, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [embed, eq_comm]

variable {lead}

theorem aeval_dehom {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.NormalAt lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ embed lead) (dehom lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [dehom, h, embed]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [dehom, h, h1]
  · simp [dehom, embed]

theorem aeval_aeval_dehom {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.NormalAt lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ embed lead) (aeval (dehom lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ embed lead) (dehom lead o)) = x from funext (aeval_dehom hn)]

theorem aeval_pderiv_dehom {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.NormalAt lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.Free lead ⊕ S.ν) :
    aeval (x ∘ embed lead) (pderiv m (aeval (dehom lead) P)) = aeval x (pderiv (embed lead m) P) := by
  have h : pderiv m (aeval (dehom lead) P) =
      ∑ o, aeval (dehom lead) (pderiv o P) * pderiv m (dehom lead o) := by
    convert AbcNumberFields.SharpDiscriminant.StateDescentLemmas.chainRule _ _ (pderiv m) (dehom lead) P <;> congr
  rw [h]
  simp only [pderiv_dehom, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (embed lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact aeval_aeval_dehom hn _

theorem tangent_lead {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.Hyp x v)
    (s : S.Free lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem sum_embed {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (embed lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, embed, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem sum_pderiv_dehom {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.Hyp x v)
    (s : S.Free lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (embed lead m) * aeval (x ∘ embed lead) (pderiv m (dehom lead o)) = v s.1 o := by
  simp only [pderiv_dehom, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [sum_embed lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [tangent_lead hyp s ht]]
  simp

variable (lead) in
def sliceEq (i : S.ν) : MvPolynomial (S.Free lead ⊕ S.ν) ℤ := aeval (dehom lead) (S.ρ i)

theorem tangent_slice {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.Hyp x v)
    (hn : S.NormalAt lead x) :
    Tangent (sliceEq lead) (x ∘ embed lead) fun s m => v s.1 (embed lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [sliceEq, aeval_aeval_dehom hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ embed lead) (pderiv (.inr j) (sliceEq lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, sliceEq, aeval_pderiv_dehom hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [embed, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [sliceEq, aeval_pderiv_dehom hn]
    rw [sum_embed lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [tangent_lead hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev Entry : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def entryValue {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : Entry S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def entryNum {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : Entry S) : MvPolynomial (S.Free lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else dehom lead k.1 + C ((k.2.2 : ℕ) : ℤ) * dehom lead k.2.1

variable (lead) in
open Classical in
def entryDen {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : Entry S) : MvPolynomial (S.Free lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else dehom lead k.2.1

def entryDeriv {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.Free lead)
    (k : Entry S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem entry_quot {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.NormalAt lead x) (k : Entry S) :
    aeval (x ∘ embed lead) (entryDen lead x k) ≠ 0 ∧
      aeval (x ∘ embed lead) (entryDen lead x k) * entryValue x k = aeval (x ∘ embed lead) (entryNum lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [entryDen, entryNum, entryValue, h]
  · simp only [entryDen, entryNum, entryValue, h, ↓reduceIte, map_add, map_mul, aeval_C, aeval_dehom hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem entry_deriv {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.Hyp x v)
    (hn : S.NormalAt lead x) (s : S.Free lead) (k : Entry S) :
    aeval (x ∘ embed lead) (entryDen lead x k) * entryDeriv x v s k =
      ∑ m, v s.1 (embed lead m) * (aeval (x ∘ embed lead) (pderiv m (entryNum lead x k)) -
        aeval (x ∘ embed lead) (pderiv m (entryDen lead x k)) * entryValue x k) := by
  by_cases h : x k.2.1 = 0
  · simp [entryDen, entryNum, entryDeriv, h]
  · have hA := sum_pderiv_dehom hyp s k.1
    have hB := sum_pderiv_dehom hyp s k.2.1
    simp only [entryDen, entryNum, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, aeval_dehom hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (embed lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ embed lead) (pderiv m (dehom lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ m, v s.1 (embed lead m) * (aeval (x ∘ embed lead) (pderiv m (dehom lead k.2.1)) *
        entryValue x k) = v s.1 k.2.1 * entryValue x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, e3]
    simp only [entryDeriv, entryValue]
    field_simp
    ring

variable (lead) in
def frameEntries (k : S.Frame) (t : S.Free lead) : Entry S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem embed_injective : Function.Injective (embed lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem bounded_mono {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded a P) (hab : a ≤ b) :
    Bounded b P :=
  (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.smallCalculus ι 2 a b P 0 le_rfl).1 h hab

theorem bounded_C {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : Bounded 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm (monomial 0 c) ≤ 2 ^ 1
  rw [AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm_monomial]
  omega

theorem bounded_X {ι : Type} (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm (monomial _ 1) ≤ 2 ^ 1
  rw [AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm_monomial]
  omega

variable (lead) in
theorem bounded_dehom (o : S.σ ⊕ S.ν) : Bounded 1 (dehom lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [dehom, dite_eq_left_of_eq_true (eq_true h)]
      exact bounded_X _
    · simp only [dehom, dite_eq_right_of_eq_false (eq_false h)]
      exact bounded_C (c := 1) (by norm_num)
  · exact bounded_X _

theorem bounded_of_small {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : GaussHyp.Small β n P) (hι : card ι ≤ n) : Bounded ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.apply_le_sum_id m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem logHeight₁_le_sum {F : Type} [Field F] [NumberField F] (euler : BlocksWithoutFree) (hl : S.IsLead lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.Hyp x v) (hn : S.NormalAt lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, blockHeight S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine heightOfBlocks (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem le_of_good {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem add_le_of_good {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem four_mul_sq_le (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem iterate_three_le {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (le_of_good hG.1) 96 (G^[3] b)

theorem size_le {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (four_mul_sq_le n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (iterate_three_le hG n)

theorem const_le {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((four_mul_sq_le (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (le_of_good hG.1 _))
  have h3 := (add_le_of_good hG.1 (G (n + d))).2
  have h4 := (add_le_of_good hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (iterate_three_le hG _))

end NormalBoundWith

open NormalBoundWith in
theorem normalBoundWithOf : NormalBoundWithOf := by
  intro euler G G' hG quot places homog S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have hsizeN : card (S.Free lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ embed_injective).trans hn
  have hsize : card (S.Free lead ⊕ S.ν) + card (Entry S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (Entry S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [Entry, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have hslice : ∀ i, Bounded (4 * (n + 1) ^ 2) (sliceEq lead i) := fun i => by
    have h0 := bounded_of_small (hρ i) hn
    have h1 := (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.smallCalculus _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (dehom lead) h0
      (bounded_dehom lead)
    exact bounded_mono h1 (by nlinarith)
  have hentry : ∀ k, Bounded (4 * (n + 1) ^ 2) (entryNum lead x k) ∧
      Bounded (4 * (n + 1) ^ 2) (entryDen lead x k) := fun k => by
    have hc : Bounded 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.Free lead ⊕ S.ν) ℤ) := bounded_C (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [entryNum, entryDen, h, ↓reduceIte]
      exact ⟨bounded_mono hc (by omega), bounded_mono (bounded_C (c := 1) (by norm_num)) (by omega)⟩
    · simp only [entryNum, entryDen, h, ↓reduceIte]
      have hm := (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.smallCalculus _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (bounded_dehom lead k.2.1)
      have ha := (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.smallCalculus _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (bounded_dehom lead k.1) hm
      exact ⟨bounded_mono ha (by omega), bounded_mono (bounded_dehom lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, hpl⟩ := places S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.Free lead) S.ν (Entry S) (sliceEq lead) (entryNum lead x) (entryDen lead x)
      hsize hslice hentry F (x ∘ embed lead) (fun s m => v s.1 (embed lead m)) (entryValue x) (entryDeriv x v)
      (tangent_slice hyp hnx) (entry_quot hnx) (entry_deriv hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (le_of_good hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := homog S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (size_le hG n), fun α => (hs.2.2 α).trans (size_le hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frameEntries lead (a w)) (fun w => frameEntries lead (b w)) ha hb
    have heq : frameSum (tangentJac (entryValue x) (entryDeriv x v)) (fun I s => entryValue x (I s))
        (fun w => frameEntries lead (a w)) (fun w => frameEntries lead (b w)) =
        frameSum (S.frameJac lead x v) (S.frameU lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, blockHeight S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ embed lead) l) ≤ n * ∑ b, blockHeight S.β x b := by
      calc _ ≤ ∑ _l : S.Free lead ⊕ S.ν, ∑ b, blockHeight S.β x b :=
            Finset.sum_le_sum fun l _ => logHeight₁_le_sum euler hl hyp hnx _
        _ = card (S.Free lead ⊕ S.ν) * ∑ b, blockHeight S.β x b := by simp
        _ ≤ n * ∑ b, blockHeight S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hsizeN) hT
    have hfrac : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, blockHeight S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, blockHeight S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
      apply Real.log_nonneg
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    have hc : ((G (4 * (n + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast const_le hG hn (finrank ℚ F)
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
      nlinarith [(Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)]
    have hG0 : (0 : ℝ) ≤ G (card (S.σ ⊕ S.ν)) := Nat.cast_nonneg _
    have hcL := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have hGd := mul_le_mul_of_nonneg_left hd hG0
    simp only [System.rhs]
    nlinarith

end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
