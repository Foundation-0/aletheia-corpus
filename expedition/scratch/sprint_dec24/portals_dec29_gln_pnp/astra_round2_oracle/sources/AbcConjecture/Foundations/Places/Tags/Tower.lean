module

public import AbcConjecture.Foundations.Places.Tags.Defs
import AbcConjecture.Foundations.Places.Tags.Tower.Isomorphism
import AbcConjecture.Foundations.Places.Tags.Tower.ClosedSubobjects

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem NormSys.exists_closed (N : NormSys.{0} ℤ) (h : N.Tame) :
    ∃ T : Closed, Nonempty (N.Iso T.toNormSys) :=
  (TagTower.exists_rep TagTower.base_anti).elim fun r => ⟨TagTower.closed r h, ⟨TagTower.iso r h⟩⟩

namespace Closed
variable {C : Closed} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem piPow_o_pow (φ : ℝ) : C.pw φ (C.o.pow ι) = C.toNormSys.shiftedStandardLattice φ ι := C.power_eq_shift φ ⟨_, C.o_mem ι⟩

private theorem eq_of_window_nat (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.win φ S = C.win φ S') : S = S' :=
  le_antisymm (le_of_le_window hS hS' fun φ => h φ ▸ le_sup_left) (le_of_le_window hS' hS fun φ => h φ ▸ le_sup_left)

private theorem window_piPow (t φ : ℝ) (hS : S ∈ C.C ι) : C.win φ (C.pw t S) = C.pw t (C.win (φ - t) S) :=
  C.power_sup_power t φ S hS

private theorem window_o_eq_o {φ : ℝ} (h : 0 ≤ φ) : C.win φ C.o = C.o := by
  rw [win, piPow_o_pow, sup_eq_left]
  simpa only [TagTower.piPowO_zero, PP.Sub.pow_unit] using TagTower.antitone_piPowO (N := C.toNormSys) (ι := Unit) h
end Closed

namespace TagSys
variable {T : Type} [Preorder T] (τ : TagSys T)

private theorem PreReal.exists_limit {τ : TagSys T} (P : τ.PreReal) {C : Closed} (e : P.N.Iso C.toNormSys) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.FiniteVolumeCorrespondence (P.U l ⊔ P.N.shiftedStandardLattice φ Unit) (C.win φ V) := by
  have self : ∀ φ : ℝ, e.FiniteVolumeCorrespondence (P.U l ⊔ P.N.shiftedStandardLattice φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.FiniteVolumeCorrespondence (P.U l ⊔ P.N.shiftedStandardLattice φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.pw φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').sup (e.corr_pwo_pwo φ)
    rwa [sup_assoc, sup_eq_right.2 (TagTower.antitone_piPowO h), ← Closed.piPow_o_pow] at this
  obtain ⟨V, hV, hwin⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).mem)
    fun n => (self n).unique (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← hwin, sup_assoc, sup_eq_right.2 (Closed.uniformizerPow_anti (Nat.le_ceil φ) Closed.o_mem_C)] at this

theorem PreReal.exists_real {τ : TagSys T} (P : τ.PreReal) {C : Closed} (e : P.N.Iso C.toNormSys) :
    Nonempty τ.Real := by
  choose V mem hV using P.exists_limit e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, U_o := ?_, U_sh := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact Closed.le_of_le_window (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← TagTower.piPowO_zero, ← P.U_o, neg_zero]
      exact le_antisymm (P.mono (τ.le_sh 0 le_rfl _)) (P.mono (τ.sh_zero _))
    refine Closed.eq_of_window_nat (mem _) (PP.Sub.pow_unit C.o ▸ Closed.o_mem_C) fun φ => (hV τ.o φ).unique ?_
    rw [ho, Closed.win, Closed.piPow_o_pow]
    simpa only [PP.Sub.pow_unit] using e.finiteVolumeCorrespondence_o.sup (e.corr_pwo_pwo (ι := Unit) φ)
  · refine Closed.eq_of_window_nat (mem _) (C.power_mem_aux _ _ (mem l)) fun φ => (hV _ φ).unique ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.power_eq_shift] at this
    rw [Closed.window_piPow _ _ (mem l)]
    simpa only [neg_neg] using this
  · have absorb : ∀ {M : PP.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (PP.Sub.span v fun i => U i ⊔ O) ⊔ O.pow ρ = PP.Sub.span v U ⊔ O.pow ρ := fun U O => by
      rw [TagTower.span_sup, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => TagTower.col_le_pow _ O))
    have := (NormSys.Iso.FiniteVolumeCorrespondence.span_sup v (fun i => hV (l i) φ) (e.corr_pwo_pwo φ)).vol
    simp only [Closed.win, Closed.piPow_o_pow] at this ⊢
    rw [← TagTower.piPowO_pow (ι := ρ), ← TagTower.piPowO_pow (ι := ρ), absorb, absorb, TagTower.piPowO_pow, TagTower.piPowO_pow] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem U_congr {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem span_window_eq_span_fromCols {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.pw (φ i) R.C.o) :
    (PP.Sub.span v fun i => R.C.win (φ i) (R.U (l i))) = PP.Sub.span (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [TagTower.span_fromCols, h₁, h₂, Closed.win, TagTower.span_sup, PP.Sub.pow_unit]

private theorem vol_congr {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (PP.Sub.span v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (PP.Sub.span v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toNormSys.vol (PP.Sub.span v fun i => R.U (l i)) = R.C.toNormSys.vol (PP.Sub.span v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (Closed.tendsto_vol_window hl)
    ((Closed.tendsto_vol_window hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.exists_act {τ : TagSys T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Act Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.pw t (R.U (ψ g l)) := fun g t l => by
    rw [R.U_congr (shift g _ l), R.U_sh, neg_neg]
  have hwin : ∀ t φ l, R.C.win (φ + t) (R.C.pw t (R.U l)) = R.C.pw t (R.C.win φ (R.U l)) := fun t φ l => by
    rw [Closed.window_piPow _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.exists_act (fun p : T × ℝ => R.C.win p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.U_congr (one p.1)]) (fun g h p => by simp only [R.U_congr (mul g h p.1)])
    (fun g ρ κ _ _ v α hv => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.span_window_eq_span_fromCols v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.U_sh, neg_neg, R.U_o]
      have e₂ := R.span_window_eq_span_fromCols v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.U_congr (base g), R.U_o]
      rw [e₁, e₂]
      exact R.vol_congr _ (e₂ ▸ R.C.toNormSys.span_mem hv fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toNormSys.span_mem hv fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.U_o, Closed.window_o_eq_o le_rfl], fun g => by
      simp only [R.U_congr (base g), R.U_o, Closed.window_o_eq_o le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.U_sh, neg_neg, hwin], fun g => by simp only [hsh, hwin]⟩
  refine ⟨a, fun g l => Closed.eq_of_window_nat (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), Closed.win, Closed.win, a.sup g _ (R.mem l) _ (R.C.power_mem_aux _ _ Closed.o_mem_C),
    a.pw g _ _ Closed.o_mem_C, a.o]
end TagSys

end AbcFoundations
