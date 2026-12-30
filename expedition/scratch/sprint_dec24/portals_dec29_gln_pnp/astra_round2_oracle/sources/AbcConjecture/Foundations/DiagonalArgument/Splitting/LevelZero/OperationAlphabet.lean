module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget
public import AbcConjecture.Foundations.DiagonalArgument.WeightNormAntitone

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def wordFactor (V : Val) (φ : @Fac V) (u : @Ar V → BitWord l) : WeightRing := ∏ p, @Fac.ev V φ fun r => u r p

def HasFac (𝓜 : WordOperationMenu l) (V : Val) : Prop := ∀ φ : @Fac V, 𝓜.At (@Ar V) (wordFactor V φ)

lemma at_rename_translate {𝓜 : WordOperationMenu l} {f : (Λ → BitWord l) → WeightRing} (h : 𝓜.At Λ f) (r : Λ → Option Λ') (t : Λ → Bits l) :
    𝓜.At Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma at_base (𝓜 : WordOperationMenu l) (k : 𝓜.Kd) : 𝓜.At (𝓜.Ar k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma wordFactor_size (V : Val) (φ : @Fac V) : @HasWordNet V _ l (2 ^ l) (wordFactor V φ) := by
  refine ⟨Empty, Bits l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [wordFactor]

lemma HasFac.two {𝓜 : WordOperationMenu l} {V : Val} (h : HasFac 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.At Λ fun a => ind (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := at_rename_translate (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [wordFactor, Fac.ev, ← prod_ind, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def MenuAt (𝓜 : WordOperationMenu l) (D mo i : ℕ) (Λ : Type) (f : (Λ → BitWord l) → WeightRing) : Prop :=
  (f = 1 ∨ 𝓜.At Λ f) ∧ (∀ a, VariablesInRange 0 i (f a)) ∧ ∀ a, nrm D (f a) ≤ 2 ^ mo

section
variable {𝓜 : WordOperationMenu l} {D mo i : ℕ} {V : Val}
lemma MenuAt.menuAt_reindex {f : (Λ → BitWord l) → WeightRing} (h : MenuAt 𝓜 D mo i Λ f) (r : Λ → Option Λ') :
    MenuAt 𝓜 D mo i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using at_rename_translate h r 0
lemma MenuAt.sign {f : (Λ → BitWord l) → WeightRing} (h : f = 1 ∨ 𝓜.At Λ f) (hs : ∀ a, IsSignOrZero (f a)) : MenuAt 𝓜 D mo i Λ f :=
  ⟨h, fun a => (hs a).ep, fun a => (hs a).nrm_le.trans (one_le_pow₀ one_le_two)⟩
lemma MenuAt.one : MenuAt 𝓜 D mo i Λ 1 := .sign (.inl rfl) fun _ => .one
lemma MenuAt.eq (h : HasFac 𝓜 V) (j k : Λ) : MenuAt 𝓜 D mo i Λ fun a => ind (a j = a k) :=
  .sign (.inr (by simpa [funext_iff] using h.two Eq (some j) (some k))) fun _ => .ind _
lemma MenuAt.cst (h : HasFac 𝓜 V) (c : WeightRing) (hc : c = 0 ∨ c = 1) : MenuAt 𝓜 D mo i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .sign (.inr (by simpa using h.two (fun _ _ => False) none none)) fun _ => .zero
  · exact .one
lemma MenuAt.mono {i'} {f : (Λ → BitWord l) → WeightRing} (e : i ≤ i') (h : MenuAt 𝓜 D mo i Λ f) : MenuAt 𝓜 D mo i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma MenuAt.fac (h : HasFac 𝓜 V) (hV : V.IsBoundedValues D 0 i) (hm : 2 * 2 ^ l ≤ mo) (φ : @Fac V) (r : @Ar V → Λ)
    (t : @Ar V → Bits l) : MenuAt 𝓜 D mo i Λ fun a => wordFactor V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (at_rename_translate (h φ) (fun j => some (r j)) t),
    fun a => IsPlainNet.ep (wordFactor_size V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (IsPlainNet.nrm_le (wordFactor_size V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_wd : card (BitWord l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev menuAlphabet {𝓜 : WordOperationMenu l} {V : Val} (h : HasFac 𝓜 V) (D mo : ℕ) : FilteredAlphabet where
  W := BitWord l
  At := MenuAt 𝓜 D mo
  ren := MenuAt.menuAt_reindex
  eq := MenuAt.eq h
  cst := MenuAt.cst h
  mono := MenuAt.mono
  D := D
  mo := mo
  lw := 2 ^ l
  ep h := h.2.1
  nrm h := h.2.2
  card := card_wd

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev GadgetOperationKind (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × UseState × H
def GadgetOperationArgument (H G : Type) [Fintype H] (β ld : ℕ) : GadgetOperationKind H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (crossingWordCount k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (routerLoad (card H) β ld k.2.1)
instance : ∀ k, Fintype (GadgetOperationArgument H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def gadgetOperationValue (A : CrossingTable (BitWord l)) (B : H → RouterTable (BitWord l) H G β ld) : ∀ k, (GadgetOperationArgument H G β ld k → BitWord l) → WeightRing
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_gadgetOperationArgument_le (k : GadgetOperationKind H) : card (GadgetOperationArgument H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (crossingWordCount x y)) ≤ _
    have : crossingWordCount x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (routerLoad (card H) β ld s)) ≤ _
    have : routerLoad (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [routerLoad]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def mn (V : Val) {J : Type} [Fintype J] (A : J → CrossingTable (BitWord l)) (B : J → H → RouterTable (BitWord l) H G β ld) : WordOperationMenu l where
  Kd := @Fac V ⊕ J × GadgetOperationKind H
  Ar := Sum.elim (fun _ => @Ar V) fun k => GadgetOperationArgument H G β ld k.2
  i2 := fun | .inl _ => inferInstanceAs (Fintype (@Ar V)) | .inr k => inferInstanceAs (Fintype (GadgetOperationArgument H G β ld k.2))
  base := fun | .inl φ => wordFactor V φ | .inr k => gadgetOperationValue (A k.1) (B k.1) k.2
end

theorem exists_menu {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {Vi V : Val} {D i₀ s m : ℕ} {p : UseSizes} (hD : 0 < D) (hle : Vi.ValuesSubset V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @WordCrossingByNets V D j p l s ∧ @WordRouterByNets V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : WordOperationMenu l) (h : HasFac 𝓜 Vi), card 𝓜.Kd ≤ card (@Fac Vi) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.Ar k) ≤ Vi.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @HasWordNet V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → HasCrossing (menuAlphabet h D' (2 * s)) p j ∧ HasRouterGadget (menuAlphabet h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B b1 b2 using fun j => (hg' j).2
  refine ⟨mn Vi A B, fun φ => at_base (mn Vi A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [UseState, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin Vi.a) ≤ _
      simp; omega
    · exact (card_gadgetOperationArgument_le k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@isPlainNet_mono V _ _ _ _ (IsPlainNet.lift' hle (wordFactor_size Vi φ)) hs, (a2 j ..).1, (b2 j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : GadgetOperationKind H, (∀ a, VariablesInRange (i₀ + j) (i₀ + j + 1) (gadgetOperationValue (A j) (B j) k a) ∧
        nrm D (gadgetOperationValue (A j) (B j) k a) ≤ 2 ^ (2 * s)) → MenuAt (mn Vi A B) D' (2 * s) (i₀ + j + 1) _ (gadgetOperationValue (A j) (B j) k) :=
      fun k h => ⟨.inr (at_base (mn Vi A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (nrm_anti hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).anti hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (b1 j q x).anti hD hD', fun st v => key (.inr (q, st, v)) (b2 j q st v).2⟩⟩

end
end AbcFoundations.Diagonal.Splitting
