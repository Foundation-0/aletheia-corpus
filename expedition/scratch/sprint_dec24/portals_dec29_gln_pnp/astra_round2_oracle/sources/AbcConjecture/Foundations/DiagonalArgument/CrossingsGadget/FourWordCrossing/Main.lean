module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing.NormalForm

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FourWordCrossing

@[reducible] def one {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, Tb := Unit, var := fun _ => i, φ := fun _ => φ }

lemma nrm_ring {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ Ln x w ⊕ Bool × Ln (x + 1) w → F) → WeightRing}
    (G : Bool → (Fin 4 × Ln x w → F) → WeightRing) (h : ∀ c v y, nrm D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    nrm D (fourWordCrossingParts A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → WeightRing) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, nrm D (f j) ≤ 2 ^ b) →
      nrm D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (nrm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, fourWordCrossingParts, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (nrm_prod_le _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => nrm_nonneg _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem quad_of_sys [V : Val] {E Kd Y Bl Cd : Type} [Fintype E] [Fintype Bl] [Fintype Kd] [Fintype Cd]
    {S : Sys (Cd → F) E Kd Y} {x w N i D a σ Z s s' : ℕ} {p : UseSizes} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.Has i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.Has i φ → S.Ready V i)
    (Q : UseState → Kd → ℕ → Prop) (e : Bl × Y → Ln x w) (hw : 0 < w) (hq : card Bl * card Cd + N ≤ w)
    (hm : ∀ cd : Bl → Cd → F, wt (S.blockMasks cd (some false)) + wt (S.blockMasks cd (some true)) ≤ x * w)
    (hN : ∀ cd : Bl → Cd → F, S.FlagCountCondition₂ (Q none) cd → wt (S.blockMasks cd none) ≤ N)
    (h1 : card Bl + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (Bl × E) + (x + 1) * w ≤ Z) (h4 : card (Bl × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card Kd + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (tri : ∀ X : Fin 4 × Ln x w → F, (∀ t, nrm D (S.word i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      Tri D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.word i (Q t) fun b v r => X (v, e (b, r))) : Quad D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (Bl × Cd ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (one i φ).IsBoundedValues D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (one i φ).ValuesSubset V := fun _ => hφ
  have rd : S.Ready (one i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have pA : ∀ c v, @IsPlainNet (one i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @isPlainNet_mono (one i φ) _ _ _ _ (Sys.plainNet_ring (V := one i φ) rd hw h1 h2 h3 h4 hσ c v) hs
  have pG : ∀ b, @IsPlainNet (one i φ) _ s fun X : Fin 4 × Ln x w → F =>
      S.word i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := one i φ
    refine isPlainNet_mono (plainNet_sumElim_const (Sys.plainNet_blockSystem_word (ι := Unit ⊕ Fin 4 × Ln x w) rd (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => Lit.var _) 0) (le_trans ?_ hs)
    have a1 : (card Kd + 1) * Z * 1 ≤ (card Kd + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card Kd + 2) h1
    rw [Fintype.card_prod Bl Cd]
    nlinarith [Nat.zero_le (card Kd * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have nA := fun c v y => @IsPlainNet.nrm_le (one i φ) _ _ _ _ _ _ (pA c v) ok y
  have nG := fun b y => @IsPlainNet.nrm_le (one i φ) _ _ _ _ _ _ (pG b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.word i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => isPlainNet_mono ((pA c v).lift' le) hs', fun b => isPlainNet_mono ((pG b).lift' le) hs',
    fun c v y => ⟨@IsPlainNet.ep (one i φ) _ _ _ _ _ _ (pA c v) ok y, (nA c v y).trans up⟩, fun b y => (nG b y).trans up,
    fun _ _ _ _ _ _ => Sys.ring_cls, fun _ _ _ => Sys.ring_zero hm, fun X => ?_⟩
  have key : fourWordCrossingParts (S.ring i (Q none) q e) (fun b X => S.word i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.word i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [Sys.ring_sum hw hm hN X, rfl]
  rw [key]
  refine tri X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (nrm_ring _ nA X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (nG b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma sizes (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * lg w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [lg, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma room {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have n2 : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have n3 : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have w3 := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have w4 := Nat.mul_le_mul_right m n3
  have k1 := Nat.div_mul_le_self w (12 * n)
  have k2 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma budget_word_size_inequalities {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have c3 := Nat.mul_le_mul_left C h2
  have c4 := Nat.mul_le_mul_left C' h2
  have c5 := Nat.mul_le_mul_right w hC
  have c6 := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma norm_room {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem isUniversalCrossingTable_of_block {x C C' β n b J K : ℕ} {B : Blk (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, IsSignTensorNetworkContractionWire (Leg := fun _ => Fin (2 ^ n)) side ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (hJ : card (BlockWordState J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, IsUniversalCrossingTable x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, sm, sn, sR⟩ := exists_sys (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (BlockWordState J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hJ)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → BlockWordState J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.code enc dec).exists_table (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [Sys.code]
      split_ifs
      exacts [sR .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := sizes x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ Ln x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨w0, w3, κ, k1, k2⟩ := room hb hn hm hw hx
  have w1 : x' * m * n = x' * w := by rw [hm]; ring
  have w2 : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have w5 : card (Fin (x' * m) × Fld n) = 6 * (x' * w) := by simp [← w1]; ring
  have w6 : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine quad_of_sys (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * lg w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (flagCountCondition κ) e w0 (by simpa using k1) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [w5, add_mul x']; omega)
    (by rw [w5]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (norm_room hx w0 (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [Sys.wt_msk_eq_sum, Sys.wt_msk_eq_sum, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => sm _).trans_eq (by simp [w1])
  · have h' : Allowed κ none fun c => dec (cd c) := (flagCountCondition_iff ..).1 (by simpa only [Sys.FlagCountCondition₂, Sys.code, sf] using h)
    rw [Sys.wt_msk_eq_sum]
    refine (sum_le_sum fun c _ => sn (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_fail h')).trans_eq (by ring)
  have key : ∀ t, (S.code enc dec).word i (flagCountCondition κ t) (fun c v r => X (v, e (c, r))) = B.word ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => nf n fun r => X (v, e (c, r))) t := fun t => by
    rw [Sys.word_code _ hd]
    simp only [Sys.word, Blk.word, st, Sys.FlagCountCondition₂, sf, flagCountCondition_iff]
  simp only [key] at h ⊢
  have c7 : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, w1]
    exact Nat.mul_le_mul_left _ w2
  obtain ⟨c1, c2⟩ := budget_word_size_inequalities hC hC' w3 k2 c7
  convert word_tri hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(nf n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end FourWordCrossing
end
end AbcFoundations.Diagonal
