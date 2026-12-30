module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.PromiseTests
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles

@[expose] public section

namespace AbcFoundations.Diagonal.Euler
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil

variable {ι X Kt Ks : Type} [Fintype X]

def ix (z : X) : ℕ := Fintype.equivFin X z
lemma ix_injective : (ix : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma ix_lt_card (z : X) : ix z < card X := Fin.is_lt _

def cycleLabels (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, CycleLabelTest (ix y) (a (ρ y)) (a y)

lemma lbl_lt_card_unique_sameCycle (ρ : Equiv.Perm X) : (∀ y i, cycleLabels ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, CycleLabelTest (ix y) (b (ρ y)) (b y)) ↔ b = cycleLabels ρ) ∧
    ∀ y z, cycleLabels ρ y 0 = cycleLabels ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := cyc ρ⁻¹ ix ix_injective ix_lt_card
  have a4 : ∀ b : X → Fin 3 → ℕ, (∀ y, CycleLabelTest (ix y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => CycleLabelTest (ix (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (a4 a).2 rfl
  obtain rfl : cycleLabels ρ = a := (a4 _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, CycleLabelTest (ix y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, cycleLabels ρ y 1 = n → ∃ u, cycleLabels ρ u 1 = 0 ∧ cycleLabels ρ u 0 = cycleLabels ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold CycleLabelTest at this
      obtain ⟨u, u1, u2, u3⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, u3.of_apply_right⟩
  refine ⟨a1, a4, fun y z h => ?_⟩
  obtain ⟨u, u1, u2, u3⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact u3.symm.trans v3

omit [Fintype X] in
lemma iterate_ne {μ σ : X → X} (hμ : μ.Involutive) (nμ : ∀ z, μ z ≠ z) (nσ : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => nμ z h.symm
  | one => exact fun z h => nσ z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def side (μ σ : X → X) (z : X) : F := ind (cycleLabels (μ ∘ σ) z 0 < cycleLabels (μ ∘ σ) (μ z) 0)

lemma side_flip {μ σ : X → X} (hμ : μ.Involutive) (nμ : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (nσ : ∀ z, σ z ≠ z)
    (z : X) : side μ σ (μ z) = side μ σ z + 1 ∧ side μ σ (σ z) = side μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := lbl_lt_card_unique_sameCycle (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, cycleLabels (μ ∘ σ) (μ (σ y)) 0 = cycleLabels (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : cycleLabels (μ ∘ σ) z 0 ≠ cycleLabels (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact iterate_ne hμ nμ nσ hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [side, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma isPlainNet_label_test [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, Lit (a · i))
    (hb : ∀ i, Lit (b · i)) : IsTableFreeNet (400 * (w + 1)) fun x =>
      ind (CycleLabelTest e (fun i => nv fun t => b x (i, t)) fun i => nv fun t => a x (i, t)) := by
  have v : Lit fun z : ι ⊕ Unit → F => z (.inr ()) := .var _
  have z : ∀ i : Fin w, Lit fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, Lit fun _ : ι ⊕ Unit → F => vn w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).ren (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).ren (κ := ι ⊕ Unit) Sum.inl
  have test := plainNet_ite v (plainNet_and (isPlainNet_add w (B 1) z (A 1) (.const 1)) (isPlainNet_add w (A 2) z (B 2) (.const 1)))
    (plainNet_and (isPlainNet_add w c z (A 0) (.const 0)) (plainNet_and (isPlainNet_add w z z (A 1) (.const 0)) (isPlainNet_add w z z (B 2) (.const 0))))
  simp only [ite_ind_eq_ind_and] at test
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and (isPlainNet_add w (B 0) z (A 0) (.const 0)) (Diagonal.NetAux.cmp_aux w (A 0) c (.const 0) v)) test)
    (fun x _ => ind (nv (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : nv (0 : Fin w → F) = 0 := by simp [binaryValue_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, nv_vn_of_lt_two_pow he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, eq_ind, CycleLabelTest]
  eta_reduce
  generalize (nv fun t => a x (0, t)) = a0, (nv fun t => a x (1, t)) = a1, (nv fun t => a x (2, t)) = a2,
    (nv fun t => b x (0, t)) = b0, (nv fun t => b x (1, t)) = b1, (nv fun t => b x (2, t)) = b2, (u () = 1) = g
  clear test
  grind

lemma promiseTest_side [Fintype Kt] [Fintype Ks] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → Kt → F}
    {S : (ι → F) → X → Ks → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, Lit (T · z k)) (hS : ∀ z k, Lit (S · z k))
    (hr : ∀ z, Lit (r · z)) (hr' : ∀ z, Lit (r' · z)) (ho : ∀ z, Lit (o · z)) (μ σ : (ι → F) → X → X) :
    PP (fun x => IsPartnerMap (T x) (r x) (μ x) ∧ IsPartnerMap (S x) (r' x) (σ x))
      (20000 * card X * (card Kt + card Ks + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = side (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, plainNet_one, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, Lit (U n · z i) := fun _ _ _ => .var _
  have f1 := promiseTest_fetch_partner hX.le (fun z k => (hT z k).ren Sum.inl) (fun z => (hr z).ren Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := promiseTest_fetch_partner hX.le (fun z k => (hS z k).ren Sum.inl) (fun z => (hr' z).ren Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have f3 := isPlainNet_forall fun z => plainNet_and (isPlainNet_label_test ((ix_lt_card z).trans hX) (u 0 z) (u 2 z))
    (Diagonal.NetAux.cmp_aux w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).ren Sum.inl))
  refine (PP.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).and ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).and (PP.of f3 fun _ _ => .rfl))) (fun x t => vn w (cycleLabels (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card Kt = k, card Ks = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := lbl_lt_card_unique_sameCycle (Function.Involutive.toPerm _ h.1.invol * Function.Involutive.toPerm _ h.2.invol)
  have nvl : ∀ y i, nv (vn w (cycleLabels (μ x ∘ σ x) y i)) = cycleLabels (μ x ∘ σ x) y i := fun y i => nv_vn_of_lt_two_pow ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, side, eq_ind]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, nv (fun t => b (0, z, i, t)) = cycleLabels (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => nv fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (eq_vn_of_nv_eq (e0 z i)) t, (e1 ..).trans (congrFun (eq_vn_of_nv_eq (e0 _ i)) t),
      (e2 ..).trans (congrFun (eq_vn_of_nv_eq (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, nvl]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end AbcFoundations.Diagonal.Euler
