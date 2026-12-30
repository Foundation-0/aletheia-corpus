module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.PieceSystems.Slots

@[expose] public section

namespace AbcFoundations.Diagonal.Wins
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.nil

variable {l a kb : ℕ} {𝓜 : WordOperationMenu l} (e : ∀ k, 𝓜.Ar k ↪ Fin (a + 1)) (cd : 𝓜.Kd → Fin kb → F)
variable {R X Λ C T Wi U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype Wi] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → BitWord l) → WeightRing}

lemma fn_cell (hst : ∀ v i, IsDecodedObservable m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    Fn s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).sel (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma fn_op (hst : ∀ v i, IsDecodedObservable m (2 ^ m) (st v i)) (hop : ∀ v c, IsDecodedObservable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → BitWord l) → WeightRing) → Option Λ) (g : ((Λ → BitWord l) → WeightRing) → Option (Option (Option T)) → F) :
    Fn s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((hop v c).sel (hst v) sl g).le hs fun _ => rfl

lemma activeItems_computed_from_index (hst : ∀ v i, IsDecodedObservable m (2 ^ m) (st v i)) (hop : ∀ v c, IsDecodedObservable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    Fn s fun κ (_ : Unit) => ind (activeItems (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact fn_op hst hop hs v c (fun _ => none) fun u _ => ind (u ≠ 1)
  · exact fn_cell hst hs v i fun u => ind (u ≠ none)
  · exact fn_op hst hop hs v c (fun _ => none) fun _ _ => ind ((none : Option T) ≠ none)
  · exact fn_cell hst hs v i fun u => ind (u.join ≠ none)

lemma fn_item_description (hst : ∀ v i, IsDecodedObservable m (2 ^ m) (st v i)) (hop : ∀ v c, IsDecodedObservable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (dsc : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : SiteCodeIndex kb l (a + 1) J ⊕ U) :
    Fn s fun κ (_ : Unit) => Sum.elim (isb e cd (st v · κ) (op v · κ) cl j) (dsc (itg (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact fn_op hst hop hs v c (fun _ => none) fun u _ => operationKindCode e cd u k
  · exact fn_op hst hop hs v c (fun _ => none) fun u _ => operationShifts e cd u k
  · exact fn_op hst hop hs v c (oan e cd · k.1) fun u o => cl (if o = some none then none else oan e cd u k.1) k.2
  · exact fn_op hst hop hs v c (fun _ => none) fun _ _ => dsc none k
  · exact fn_cell hst hs v i fun _ => 0
  · exact fn_cell hst hs v i fun _ => 0
  · exact fn_cell hst hs v i fun _ => cl (some i) k.2
  · exact fn_cell hst hs v i fun u => dsc u.join k

lemma control_size_le₂ [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card Wi * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (h6 : card S + card U ≤ q) :
    card ((Σ j, WindowClassPlace Wi J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (Wi × ((WindowPlace J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ Slo J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have hJγ := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card Wi * card (WindowPlace J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using p2 (by omega)).trans
      (by simp))
  have c2 : card (Slo J M) ≤ card (WindowPlace J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (p2 (by omega)).trans (by omega : 2 ^ J ≤ q)
  have c3 : card Wi * card (Slo J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mul_le_mul_pow_add_left c1 (pb1 le_rfl))
  have c4 : card (Σ j, WindowClassPlace Wi J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have c5 := le_refl (N * q ^ (10 * 100))
  have c6 : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have c7 : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card Wi),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card Wi), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card Wi * card (WindowPlace J M) = A, card Wi * card (Slo J M) = B,
    card (Σ j, WindowClassPlace Wi J M j) = D at *
  nb

lemma fn_window_control (hst : ∀ v i, IsDecodedObservable m (2 ^ m) (st v i)) (hop : ∀ v c, IsDecodedObservable m (2 ^ m) (op v c)) (hJ : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {dsc : Option T → U → F}
    (hd : dsc none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card Wi * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (h6 : card (SiteCodeIndex kb l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h8 : 10 ^ 5 ≤ q)
    (h9 : 2 * N ≤ 2 ^ σ) (h10 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Fn (N * q ^ 1020) fun κ (y : Wi × (WindowListIndex J M γ kb l (a + 1) ⊕ Slo J M × U)) =>
      y.2.elim (windowLists e cd γ (st · · κ) (op · · κ) cl y.1) fun z => dsc (globalWordAtSlot γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have pJ : 2 ^ J = 2 ^ m * 2 := by rw [hJ, pow_succ]
  have q10 : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have hJγ := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have hZ : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (base_pow_le_pow_of_le (by omega))
  have hocc := fn_occupant_lists (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => activeItems (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (isb e cd (st v · κ) (op v · κ) cl j) (dsc (itg (st v · κ) j)))
    (activeItems_computed_from_index hst hop hZ) (fn_item_description e cd hst hop hZ cl dsc) (WindowClassPlace Wi J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((card_places_mul_two_pow hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h9 h10
  refine (hocc.comp (Fn.bits fun y => Fn.fn_junta (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (control_size_le₂ hγ h3 h5 h6) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [windowLists, windowPiece, Sum.elim_inl]
    cases occ γ (activeItems (st · · κ) (op · · κ)) (WindowClassPlace Wi J M) _
    · rfl
    · simp only [Option.elim_some]
      cases nth (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [globalWordAtSlot, windowPiece, Sum.elim_inr, val_ofNat hγ _ true]
    cases occ γ (activeItems (st · · κ) (op · · κ)) (WindowClassPlace Wi J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases nth (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end AbcFoundations.Diagonal.Wins
