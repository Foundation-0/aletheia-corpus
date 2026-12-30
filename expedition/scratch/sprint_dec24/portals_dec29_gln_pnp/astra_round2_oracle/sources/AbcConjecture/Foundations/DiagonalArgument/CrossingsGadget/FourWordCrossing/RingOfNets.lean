module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing.BlockSystems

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

def rv : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def rb : Fin 4 → Bool := ![false, false, true, true]
lemma sdOf_rv_rb : ∀ s, sdOf (rv s) (rb s) = s := by decide
lemma rb_sdOf : ∀ v b, rb (sdOf v b) = b := by decide

section channels
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def Sends (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = pack (m none · = 1) d k) ∧ ∀ b j, u b j = pack (m (some b) · = 1) d (ε b j)

lemma sum_sends (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (ind (∀ v, Sends ε m (d v) L fun b => u (sdOf v b)) : WeightRing) =
      ind (Con m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_ind_uniq (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => pack (m none · = 1) (d 0) k,
    fun s j => pack (m (some (rb s)) · = 1) (d (rv s)) (ε (rb s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (pack_eq_iff (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (pack_eq_iff (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : sdOf v b = sdOf v' b)).trans ((h v').2 b k)
  · exact (pack_eq_iff (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [rb_sdOf]
    refine (pack_eq_iff (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := sdOf_rv_rb (sdOf v b)
    rwa [rb_sdOf] at this
  · have := (ha (rv s)).2 (rb s) j
    simpa only [sdOf_rv_rb] using this

lemma sum_ring (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → WeightRing) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, ind (Sends ε m d L fun b => u (sdOf v b)) * T v d =
      ∑ d : Fin 4 → J → F, ind (Con m d) * ∏ v, T v (d v) := by
  simp only [← sum_pi_prod, prod_mul_distrib, prod_ind, ← sum_sends ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end channels

def place (x w : ℕ) (b : Bool) : Ln x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma place_false {x w : ℕ} (j : Ln x w) : (place x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma place_true {x w : ℕ} (j : Ln x w) : (place x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def Cls (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma Cls.uniq {w c c' P : ℕ} (h : Cls w c P) (h' : Cls w c' P) : c = c' := by
  have k : ∀ {a b}, Cls w a P → Cls w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma sum_cls {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (ind (Cls w c P) : WeightRing) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_ind_uniq (p := True) (fun _ _ => trivial) fun _ => ?_).trans ind_true
  have hc : Cls w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.uniq hc)⟩

namespace Sys
variable {E Kd Y Bl Cd : Type} [Fintype E] [Fintype Bl] [Fintype Kd] [Fintype Cd] (S : Sys (Cd → F) E Kd Y)
  {x w N : ℕ} (i : ℕ) (Q : Kd → ℕ → Prop) (q : Bl × Cd ⊕ Fin N ↪ Fin w)

def partyNet (c : ℕ) (v : Fin 4) (cd : Bl → Cd → F) (L : Fin N → F) (y : Bl → Y → F) (u : Bool → Ln (x + 1) w → F) :
    WeightRing := ind (S.FlagCountCondition₂ Q cd ∧ Cls w c (wt (S.blockMasks cd (some false)))) *
  ∑ d : Bl × E → F, ind (Sends (place (x + 1) w) (S.blockMasks cd) d L u) * S.tb i v cd y d

def ring (e : Bl × Y → Ln x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ Ln x w ⊕ Bool × Ln (x + 1) w → F) : WeightRing :=
  ind (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.partyNet i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : Bl × Y → Ln x w}
lemma ring_cls {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have k := (ind_ne (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (ind_ne (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.uniq k')

lemma ring_zero (hm : ∀ cd : Bl → Cd → F, wt (S.blockMasks cd (some false)) + wt (S.blockMasks cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (ind_ne (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((ind_ne (left_ne_zero_of_mul hd)).2 b j).trans (pack_wt ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [place_false, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [place_true]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma ring_sum (hw : 0 < w)
    (hm : ∀ cd : Bl → Cd → F, wt (S.blockMasks cd (some false)) + wt (S.blockMasks cd (some true)) ≤ x * w)
    (hN : ∀ cd : Bl → Cd → F, S.FlagCountCondition₂ Q cd → wt (S.blockMasks cd none) ≤ N) (X : Fin 4 × Ln x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → Ln (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (sdOf v p.1) p.2)) =
    S.word i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (ind p : WeightRing) = ind p := fun p => by rw [prod_ind]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => sum_place 0 q q.injective fun a => ∑ u : Fin 4 → Ln (x + 1) w → F, ∏ v,
    S.partyNet i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (sdOf v b) j, sum_comm, sum_sum_pi, word, ← sum_curry]
  refine sum_congr rfl fun cd _ => ?_
  simp only [partyNet, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← ind_mul]
  by_cases hA : S.FlagCountCondition₂ Q fun b k => cd (b, k)
  swap
  · simp only [ind_neg hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [sum_cls hw (by omega), mul_one, prod_term, sum_ring _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma plainNet_ring [V : Val] (hS : S.Ready V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card Bl + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (Bl × E) + (x + 1) * w ≤ Z) (h4 : card (Bl × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    IsPlainNet (10 ^ 6 * (card Kd + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ Ln x w ⊕ Bool × Ln (x + 1) w
  let cd : (ι → F) → Bl → Cd → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, Lit (cd · b k) := fun _ _ => Lit.var _
  have lc' : ∀ b k, Lit fun y : ι ⊕ Bl × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).ren Sum.inl
  have p1 := isPlainNet_forall fun k : Fin w => isPlainNet_one_ind (ι := ι) (Lit.var (.inl k)) (Lit.var (.inl k)) (Lit.var (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := plainNet_and (plainNet_blockSystem_Al hS lc Q) (plainNet_block_table_bits (hS.mask (some false)) lc
    (plainNet_pred_wt (a := fun y p => y (.inr p)) (fun _ => Lit.var _) (Cls w c)))
  have p3 := plainNet_block_table_bits (hS.mask none) lc' (plainNet_pack (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => Lit.var _) (fun _ => Lit.var _) fun _ => Lit.var _)
  have p4 := isPlainNet_forall fun b : Bool => plainNet_block_table_bits (hS.mask (some b)) lc' (plainNet_pack (place (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => Lit.var _) (fun _ => Lit.var _) fun _ => Lit.var _)
  have p5 := plainNet_blockSystem_tb hS lc' v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => Lit.var _) fun _ => Lit.var _
  refine isPlainNet_mono (p1.mul (p2.mul (isPlainNet_sum ((plainNet_and p3 p4).mul p5)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have a4 : (card Kd + 1) * (card Bl + 1) ≤ (card Kd + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 a4 ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card Kd) 1 U] at *
  omega
end Sys
end FourWordCrossing
end
end AbcFoundations.Diagonal
