module

public import AbcConjecture.Foundations.Places.Tags.SylvesterRank
public import AbcConjecture.Foundations.Places.Tags.Norms.NormSystem

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub FormalExpr

namespace PP.Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem span_fromCols_elim (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span (Matrix.fromCols v v') (Sum.elim U U') = span v U ⊔ span v' U' := by
  rw [span, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_sup_span (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    span v (fun i => U i ⊔ U' i) = span v U ⊔ span v U' := by
  rw [span_eq_map_pi, span_eq_map_pi, span_eq_map_pi, pi_sup]
  exact Sub.map_sup _ _ _

theorem span_const_of_onto {v : Matrix ρ κ R} (h : Onto v) (V : M.Sub Unit) : span v (fun _ => V) = V.pow ρ := by
  have hpi : pi (fun _ : κ => V) = V.pow (Unit × κ) :=
    ext_mem fun x => by simp only [mem_pi, mem_pow, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [span_eq_map_pi, hpi]
  refine map_pow_of_onto ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end PP.Sub

namespace TagSys
variable {T : Type} [Preorder T] {τ : TagSys T}

def shAtom (τ : TagSys T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace LenReal
variable (R : τ.LenReal) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def O (φ : ℝ) : R.N.toPP.Sub Unit := R.U (τ.sh (-φ) τ.o)
def atom (p : T × ℝ) : R.N.toPP.Sub Unit := R.U p.1 ⊔ R.O p.2

theorem U_sh_sh (ϑ ϑ' : ℝ) (l : T) : R.U (τ.sh ϑ' (τ.sh ϑ l)) = R.U (τ.sh (ϑ + ϑ') l) :=
  le_antisymm (R.mono (τ.sh_add ϑ ϑ' l).1) (R.mono (τ.sh_add ϑ ϑ' l).2)

theorem U_sh_zero (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.sh_zero l)) (R.mono (τ.le_sh 0 le_rfl l))

theorem O_sub (φ ϑ : ℝ) : R.O (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [U_sh_sh, O, neg_sub, sub_eq_neg_add]

theorem O_anti : Antitone R.O := fun φ φ' h => by
  have := R.mono (τ.le_sh (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← O_sub, sub_sub_cancel] at this

theorem atom_shAtom (ϑ : ℝ) (p : T × ℝ) : R.atom (τ.shAtom ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.O (p.2 - ϑ) := rfl

theorem atom_shAtom_o (ϑ : ℝ) : R.atom (τ.shAtom ϑ (τ.o, 0)) = R.O (-ϑ) := by
  rw [atom_shAtom, zero_sub, O, neg_neg, sup_idem]

theorem atom_o : R.atom (τ.o, 0) = R.O 0 := by
  rw [atom, O, neg_zero, U_sh_zero, sup_idem]

theorem rel_window {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (span v (fun i => R.U (l i)) ⊔ (R.O φ).pow ρ) ((R.O φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.r_window φ φ' h, ← R.value, ← span_const_of_onto (v := 1) (onto_iff_exists_mul.2 ⟨1, one_mul _⟩),
    ← span_fromCols_elim]
  congr 2
  funext i
  cases i <;> rfl

theorem rel_O_pow {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.O φ).pow ρ) ((R.O φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [span, τ.r_empty] using R.rel_window h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem rel_O {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.O φ) (R.O φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [pow_unit] using R.rel_O_pow (ρ := Unit) h

theorem rel_O_ne_top (φ φ' : ℝ) : R.N.rel (R.O φ) (R.O φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.rel_O h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.rel_of_le (R.O_anti h)]; exact ENNReal.zero_ne_top

theorem rel_U (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.O φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : Onto (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have hv := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [span_const_of_onto h, pow_unit, pow_unit] at hv

theorem rel_span_shAtom (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (span v fun i => R.atom (τ.shAtom ϑ (a i))) ((R.O (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.r_shift φ ϑ, ← R.value]
  simp only [atom_shAtom, span_sup_span, ← span_fromCols_elim]
  congr 2
  funext i
  cases i
  exacts [rfl, R.O_sub _ _]

theorem eventually_O_le (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.O (φ - ϑ) ≤ R.atom (τ.shAtom ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.O_anti (sub_le_sub_right h ϑ)).trans le_sup_right

theorem exists_rel_eval (e : FormalExpr ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.atom ∘ τ.shAtom ϑ)) ((R.O (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, honto, he⟩ := e.normal.{0}
  have hspan : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((pi fun j => R.atom (τ.shAtom ϑ (a j))).map v) ((R.O (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (span_eq_map_pi (fun j i => v j ((), i)) _).symm).trans
      (R.rel_span_shAtom ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := hspan (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := hspan k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.eventually_O_le ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.O (φ - ϑ)).pow (Unit × Fin n) ≤ pi fun j => R.atom (τ.shAtom ϑ (a j)) :=
    fun x hx => mem_pi.2 fun j => hφ j (mem_pow.1 hx ((), j))
  have h := R.N.rel_fromRows honto hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem rel_eval_shAtom (ϑ ϑ' : ℝ) (e e' : FormalExpr ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.atom ∘ τ.shAtom ϑ)) (e'.eval (R.atom ∘ τ.shAtom ϑ)) =
      R.N.rel (e.eval (R.atom ∘ τ.shAtom ϑ')) (e'.eval (R.atom ∘ τ.shAtom ϑ')) := by
  classical
  obtain ⟨c, hc⟩ := R.exists_rel_eval e
  obtain ⟨c', hc'⟩ := R.exists_rel_eval (.infComap 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.atom ∘ τ.shAtom ϑ)) (e'.eval (R.atom ∘ τ.shAtom ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (FormalExpr.infComap 1 e e').eventually_pow_le (U := fun _ => R.atom ∘ τ.shAtom ϑ)
      (R.eventually_O_le ϑ)] with φ h h' hle
    rw [eval, Sub.comap_one] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.rel_inf]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key ϑ')).exists
  rw [h, h']

theorem atom_shAtom_zero (p : T × ℝ) : R.atom (τ.shAtom 0 p) = R.atom p := by
  rw [atom_shAtom, U_sh_zero, sub_zero, atom]

def atoms : Atoms R.N (T × ℝ) where
  U := R.atom
  o := (τ.o, 0)
  σ := τ.shAtom
  isom s _ _ e e' := by
    rw [R.rel_eval_shAtom s 0, show R.atom ∘ τ.shAtom 0 = R.atom from funext R.atom_shAtom_zero]
  σ_add s t p := by
    simp only [atom, shAtom, U_sh_sh, sub_sub, add_comm s t]
  σ_zero := R.atom_shAtom_zero
  fin p := by
    rw [atom_o]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [atom] using R.N.rel_sup_sup_le (R.U p.1) (R.O 0) (R.O p.2) (R.O 0)),
      ne_top_of_le_ne_top (R.rel_O_ne_top 0 p.2) (R.N.rel_anti_right _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.rel_U 0 p.1 ▸ ENNReal.ofReal_ne_top, R.rel_O_ne_top _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.le_sh s hs _)) (R.O_anti (sub_le_self _ hs))
  rel_o s hs := by rw [atom_shAtom_o, atom_o, R.rel_O (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem near_atom (p : T × ℝ) : R.N.Near atTop (fun _ => R.atom p) fun φ : ℝ => R.O (-φ) := by
  refine PreLen.Near.sup_le ?_ (.of_le ((eventually_ge_atTop (-p.2)).mono fun φ h => R.O_anti (neg_le.1 h)))
  simpa only [PreLen.Near, rel_U, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.r_tendsto_zero p.1).comp tendsto_neg_atTop_atBot)

theorem tame : R.atoms.normSys.Tame := by
  refine R.atoms.tame (fun p => ?_) fun p => .of_le ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [atoms, atom_shAtom_o] using R.near_atom p
  · simp only [atoms, atom_shAtom_o, neg_neg]
    exact (R.O_anti h).trans le_sup_right

theorem shiftedLatticePow_eq (φ : ℝ) (ρ : Type) [Fintype ρ] : R.atoms.normSys.shiftedStandardLattice φ ρ = (R.O φ).pow ρ := by
  refine (R.atoms.shiftedLatticePow_eq φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [atoms, atom_shAtom_o, neg_neg]

theorem vol_window (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.atoms.normSys.vol (span v (fun i => R.U (l i)) ⊔ (R.O φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := span v (fun i => R.U (l i)) ⊔ (R.O φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.O ψ).pow ρ ≤ S ⊓ (R.O 0).pow ρ :=
    le_inf ((pow_mono (R.O_anti hφ)).trans le_sup_right) (pow_mono (R.O_anti h₀))
  have h₁ := (R.rel_window hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.rel_O_pow h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.rel_inf] at h₁
  rw [inf_comm S, R.N.rel_inf, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.r_nonneg φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.atom (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.atom (τ.o, 0)).pow ρ) S).toReal = _
  rw [atom_o]
  linarith
end LenReal
end TagSys

end AbcFoundations
