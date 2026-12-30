module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters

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

open Splitting

lemma exists_eps (m l : ℕ) : Nonempty (Bits m × Bits l ≃+ Bits (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (Bits m × Bits l) (Bits (m + l)) (by simp)).toAddEquiv⟩

variable {k : Cst} {k4 : CstBox} {P : Num}
lemma flat₁ (h : Par k k4 P) : (P.Fr k).Flat 1 (1 + k.e * P.I₁) P.Hb₁ :=
  ⟨le_rfl, by simpa [Num.Fr] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [Num.Fr]; rw [if_neg (by omega), if_pos b']⟩
lemma flat₂ (h : Par k k4 P) : (P.Fr k).Flat (P.i₁ k) (P.iD k) P.Hb₂ := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold Num.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [Num.Fr]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold Num.i₁; omega
    simp only [Num.Fr]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma flat₃ (r) : (P.Fr k).Flat (P.iD k + 1) r P.h := by
  have : P.i₁ k ≤ P.iD k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [Num.Fr] <;> split_ifs <;> omega

lemma boxes (h : Par k k4 P) (X : ThickAcrossCopies k4.x k4.C k4.C₂) (Y : Thin k4.e' k4.x k4.C k4.C₃) (hK : 0 < k4.K) {φ}
    (hφ : IsUniversalCrossingTable (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.CellWindowIndex * card (P.Sl₁ k) + (P.π + (P.Rm + (P.Rt * 2 + P.qa)))) (h2 : card J₂ ≤ P.W₀ + P.Wb)
    (h3 : card Kv ≤ P.u₂ k) (i) (hi : P.iD k + 1 ≤ i) (hr : i + (P.bx k k4).ep ≤ P.r k k4) :
    @Box _ _ (P.SimulatingNetMenu k k4 φ) (P.Fr k) P.h i (P.bx k k4) _ (both
      (PrX (T := P.T) (J := J₁) (Kt := Fin P.T ⊕ Fin P.T) (Kv := Bits (P.l + 1)))
      (both (PrX (J := J₂) (Kt := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (ConsistencyBatchIndicator (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kk))) (Kt := Fin (P.kk - 2)) (Kv := Fin 2)))) := by
  let _ := P.SimulatingNetMenu k k4 φ
  have env : BoxEnv (P.SimulatingNetMenu k k4 φ) (P.Fr k) k4.x k4.C P.T P.h (P.iD k + 1) (P.r k k4) P.v₀ k4.K P.n :=
    ⟨flat₃ _, h.x4, h.T0, h.x5, h.x6, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.has_tabs a b).mono Val.le_sum_left, h.x7, h.x8, h.x9, h.x10⟩
  have e : (P.bx k k4).ep = 3 * P.ThreeBoxBound + 0 + (3 * P.ThreeBoxBound + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J Kt Kv : Type} (x : Bits P.T → J × ((Bool ⊕ Kt) ⊕ Kv) → F), IsSignOrZero (PrX x) :=
    fun x => IsSignOrZero.ind _
  have sc : ∀ x, IsSignOrZero (ConsistencyBatchIndicator (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.kk))) (Kt := Fin (P.kk - 2))
    (Kv := Fin 2) x) := fun x => IsSignOrZero.prod fun _ => IsSignOrZero.prod fun _ => IsSignOrZero.ind _
  have b1 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.ThreeBoxBound hi (by omega) rfl h.x11 h.x12 h.x13 h.x14 h.x15
    J₁ (Fin P.T ⊕ Fin P.T) (Bits (P.l + 1)) h1 (by simp) (by simp)
  have b2 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.ThreeBoxBound + 0)) _ (P.T + P.T) _ P.v P.ThreeBoxBound (by omega) (by omega) rfl h.x16 h.x17
    h.x18 h.x14 h.x15 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have b3 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.ThreeBoxBound + 0) + (3 * P.ThreeBoxBound + 0)) P.W₃ P.kk P.kt P.z P.lam P.v (by omega)
    (by omega) h.x19 h.x20 h.x21 h.x22 h.x23 h.x24 h.x25 h.x26 h.x27 (Fin P.W₃) (Fin (2 ^ (2 * P.kk)))
    (Fin (P.kk - 2)) (Fin 2) (by simp) (by simp) (by have := h.x28; simp; omega)
  exact b1.both (b2.both b3 (sp (ι := Unit)) sc ((flat₃ (P.r k k4)).sub (by omega) (by omega) (by
    change _ + (3 * P.ThreeBoxBound + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((flat₃ (P.r k k4)).sub hi (by omega) hr)

lemma cells (h : Par k k4 P) (L : Level k.a k.e k.K k.n₀) (X : ThickAcrossCopies k4.x k4.C k4.C₂) (Y : Thin k4.e' k4.x k4.C k4.C₃)
    (hK : 0 < k4.K) {φ} (hφ : IsUniversalCrossingTable (k4.x + 1) k4.K P.C₀ P.C₀' k4.β P.n φ) {V₁ : Val} {E : (P.Wn₁ k → F) → WeightRing}
    (v1 : V₁.IsBoundedValues P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.Tb ≤ 2 * (k.e * P.I₁))
    (hE : @IsPlainNet V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @IsValidCell (P.SimulatingNetMenu k k4 φ) (P.Fr k) (P.lay k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.iD k + 1) (P.r k k4) (P.p k k4) := by
  obtain ⟨ε₂⟩ := exists_eps P.T₂ P.l₂
  have jk : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.iD k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold Num.iD; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, w1, w2, -, w3⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.Ci P.Ci' P.ni
    (k.a * P.I₂ + 1) P.γ₂ P.kb₂ (v1.mono le_rfl le_rfl (by omega)) h.i1 (v2 ▸ h.i2) h.i3 h.i4 h.i5 h.i6 h.i7 h.i8 h.i9
    h.i10 le_rfl (lt_of_le_of_lt (by rw [card_fac, v2]; gcongr) h.i11)
  have s1 := w3 P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.Wn₁ k) ⟨P.Fr k, P.Hb₂, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.cap h.i12 h.i13 (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.i14) h.i15 h.D1 rfl ((flat₂ h).sub (by omega) (by omega) (by omega))
    h.i16 h.i17 h.i18 h.i19 _ (@CoverNetCalculus.loc V₁ (@rc V₁) _ _ _ _ hE)
  clear w3
  revert E'
  rw [v2]
  intro E' w1 w2 s1
  let _ := P.SimulatingNetMenu k k4 φ
  have cx : card (Bits (P.T₂ + P.l₂) × P.Wn₁ k) = P.xw k := by simp [Num.xw]
  have s2 := inner_net (X := Bits (P.T₂ + P.l₂) × P.Wn₁ k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (cx ▸ h.i20) h.i21 h.i22
  have s3 := relocate_bad_covers (T := P.T) (Q := Fin P.W₀) s2 w1 h.T0 (by simp) h.i23 (by simpa using h.i24) h.i25
    (by simpa [Num.nR₂] using h.i26)
  have cJ : card (Fin P.W₀ × Fin (P.cap false) ⊕ Fin P.Wb × Fin (P.cap true)) = P.J₃ := by simp [Num.J₃, Num.cap]
  have s4 := look (Fr := P.Fr k) (T := P.T) (W := P.W₃) (k := P.kk)
    (J := Fin P.W₀ × Fin (P.cap false) ⊕ Fin P.Wb × Fin (P.cap true))
    (c := P.c + (P.sv k + (P.p₂ k).S) * 2 ^ P.T) w2 h.D0 h.d1 h.d2
    (fun i hi => (Val.has_tabs i.zero_le (by omega)).mono Val.le_sum_right)
    (le_trans (by gcongr; omega) h.d3) (cJ ▸ h.d4) ((flat₂ h).sub (by omega) (by omega) (by omega)) (cJ ▸ h.d5)
  rw [cx, Fintype.card_fin] at s3
  rw [cJ] at s4
  have s5 : Pre (P.Fr k) (P.i₁ k + j * P.k₁ k) (P.c + P.sv k * 2 ^ P.T) (P.p₂ k + P.p₃) (allW (J := P.CellWindowIndex) E) _ :=
    ((Pre.of (cover_red E)).trans ((((s3.mono (q := P.p₂ k) h.i27 rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((s4.both fun _ => IsSignOrZero.ind _).mono (q := P.p₃) (by simp [Num.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have s6 : Pre (P.Fr k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.lay k ε ψ cn).cell (allW E)) _ :=
    (Pre.of (cell_red (P.lay k ε ψ cn) _)).trans (s5.both fun _ => IsSignOrZero.ind _)
  have e3 : (P.pre k).ep = P.k₁ k := Nat.zero_add _
  have := isValidCell_of_box (h := P.h) (i₂ := P.iD k + 1) (r := P.r k k4) s6 (fun x => (IsSignOrZero.ind _).mul ((IsSignOrZero.ind _).mul
    (IsSignOrZero.prod fun _ => IsSignOrZero.prod fun _ => IsSignOrZero.ind _))) (by omega) fun i a b =>
    boxes h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, cx]; rfl) i a b
  rwa [e3] at this

end
end AbcFoundations.Diagonal
