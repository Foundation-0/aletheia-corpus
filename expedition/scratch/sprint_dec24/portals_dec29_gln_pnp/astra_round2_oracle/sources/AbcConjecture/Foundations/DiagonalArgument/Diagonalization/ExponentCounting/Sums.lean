module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal.ExponentCounting₂
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma rc_elim {B : Type} [Fintype B] {p : (Bits T → ι ⊕ B → F) → Prop} {q : (Bits T → ι → F) → Prop}
    (h : HasCoverNet s fun x => ind (p x)) (f : (Bits T → ι → F) → Bits T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : HasCoverNet (card B + s) fun x => ind (q x) :=
  rc_congr (rc_sum h) le_rfl fun x => (Diagonal.NetAux.sum_ind _ (e x)).symm

lemma rc_and {p q : (Bits T → ι → F) → Prop} (h : HasCoverNet s fun x => ind (p x)) (h' : HasCoverNet s' fun x => ind (q x)) :
    HasCoverNet (s + s') fun x => ind (p x ∧ q x) :=
  rc_congr (rc_mul h h') le_rfl fun _ => ind_and _ _

lemma rc_prod {J : Type} [Fintype J] {Θ : J → (Bits T → ι → F) → WeightRing} (h : ∀ j, HasCoverNet s (Θ j)) :
    HasCoverNet (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, HasCoverNet (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact rc_congr (rc.loc (plainNet_one (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact rc_congr (rc_mul (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma rc_all {J : Type} [Fintype J] {p : J → (Bits T → ι → F) → Prop} (h : ∀ j, HasCoverNet s fun x => ind (p j x)) :
    HasCoverNet (card J * s) fun x => ind (∀ j, p j x) :=
  rc_congr (rc_prod h) le_rfl fun _ => ind_all _

lemma rc_loc_all {p : (ι → F) → Prop} (h : IsPlainNet s fun x => ind (p x)) :
    HasCoverNet s fun x : Bits T → ι → F => ind (∀ g, p (x g)) :=
  rc_congr (rc.loc h) le_rfl fun _ => ind_all _

lemma rc_of_all {p : (Bits T × ι → F) → Prop} (h : IsPlainNet s fun x => ind (p x)) :
    HasCoverNet s fun x : Bits T → ι → F => ind (∀ g, p fun q => x (g + q.1) q.2) :=
  rc_congr (rc_of h) le_rfl fun _ => ind_all _

def faceSum (f : Bits T → ℕ) (S : Finset (Fin T)) (g : Bits T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma faceSum_empty (f : Bits T → ℕ) (g : Bits T) : faceSum f ∅ g = f g := by simp [faceSum]

omit [Val] in
lemma faceSum_insert (f : Bits T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : Bits T) :
    faceSum f (insert i S) g = faceSum f S g + faceSum f S (g + Pi.single i 1) := by
  rw [faceSum, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma faceSum_univ (f : Bits T → ℕ) (g : Bits T) : faceSum f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : Bits T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [faceSum, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma rc_faceSum {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, Lit (a · i)) → (∀ i, Lit (o · i)) → HasCoverNet (#S * (7 * w + 1) + w) fun x : Bits T → ι → F =>
      ind (∀ g, nv (o (x g)) = faceSum (fun g => nv (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine rc_congr (rc_loc_all (isPlainNet_eq ho ha)) (by simp) fun x => ind_congr ?_
    simp only [faceSum_empty, binaryValue_injective.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := isPlainNet_add w (ι := Bits T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => Lit.var _) (fun _ => Lit.var _) (fun k => (ho k).ren fun j => ((0 : Bits T), Sum.inl j)) (Lit.const 0)
    refine rc_congr (rc_elim (rc_and (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).ren Sum.inl) fun _ => Lit.var _) (rc_of_all add))
      (fun x g => vn w (faceSum (fun g => nv (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, faceSum_insert _ hi]
      refine ⟨fun h => ⟨funext fun g => eq_vn_of_nv_eq (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, nv (b g) = faceSum (fun g => nv (a (x g))) S g := fun g => by
        have := nv_lt_two_pow (o (x g))
        rw [h.1]; exact nv_vn_of_lt_two_pow (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma rc_total [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, Lit (a · i)) (ho : ∀ i, Lit (o · i)) :
    HasCoverNet (T * (7 * w + 1) + w) fun x : Bits T → ι → F => ind (∀ g, nv (o (x g)) = ∑ g', nv (a (x g'))) :=
  rc_congr (rc_faceSum univ ha ho) (by simp) fun x => by simp only [faceSum_univ]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_le_fiber (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma plainNet_sum_over_fiber [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, Lit (y · c i)) (ho : ∀ k i, Lit (o · k i)) : IsPlainNet (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      ind (∀ k, nv (o x k) = ∑ c : {c // vr c = k}, nv (y x c)) := by
  refine (IsPlainNet.prod' fun k => plainNet_adder_tree_sum (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_ind _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma plainNet_partial_sums [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, Lit (y · c i)) (ho : ∀ k i, Lit (o · k i)) :
    IsPlainNet (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      ind (∀ j, nv (o x j) = ∑ c with vr c ≤ j, nv (y x c)) := by
  have tree := fun j : Fin r => isPlainNet_mono (s' := 1000 * (r * (w + 1) + w + 1))
    (plainNet_adder_tree_sum (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => Lit.var _) fun i => (ho j i).ren Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_sum_over_fiber vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).ren Sum.inl) fun _ _ => Lit.var _) (isPlainNet_forall tree))
    (fun x p => vn w (∑ c : {c // vr c = p.1}, nv (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_le_fiber]
    refine ⟨fun h => ⟨funext fun p => congrFun (eq_vn_of_nv_eq (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, nv (fun i => b (k, i)) = ∑ c : {c // vr c = k}, nv (y x c) := fun k => by
      rw [h.1]
      refine nv_vn_of_lt_two_pow (k := ∑ c : {c // vr c = k}, nv (y x c)) (lt_of_le_of_lt ?_ (nv_lt_two_pow (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, nv (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma rc_partial [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, Lit (y · c i)) (ho : ∀ k i, Lit (o · k i)) :
    HasCoverNet (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : Bits T → ι → F =>
      ind (∀ j g, nv (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, nv (y (x g') c)) := by
  refine rc_congr (rc_elim (rc_and
    (rc_loc_all (plainNet_partial_sums vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).ren Sum.inl) fun _ _ => Lit.var _))
    (rc_all fun j : Fin r => rc_total (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => Lit.var _) fun i => (ho j i).ren Sum.inl))
    (fun x g p => vn w (∑ c with vr c ≤ p.1, nv (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (eq_vn_of_nv_eq (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, nv (fun i => b g (j, i)) = ∑ c with vr c ≤ j, nv (y (x g) c) := fun g j => by
      rw [h.1]
      refine nv_vn_of_lt_two_pow (k := ∑ c with vr c ≤ j, nv (y (x g) c)) (lt_of_le_of_lt ?_ (nv_lt_two_pow (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, nv (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end AbcFoundations.Diagonal.ExponentCounting₂
