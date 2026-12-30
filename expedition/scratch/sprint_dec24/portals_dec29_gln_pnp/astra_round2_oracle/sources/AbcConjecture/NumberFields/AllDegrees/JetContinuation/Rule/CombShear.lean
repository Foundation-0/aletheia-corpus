import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcFoundations.JetTheory

namespace CombShear

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {D : Digits W} (S : Sys D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem box_box {E E' : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.gens n E) x) (hx' : Cone (S.gens n E) x') (hy : Cone (S.gens n E') y)
    (hy' : Cone (S.gens n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 hE
  have sub := (S.flat_gens h₁).2
  have sub' := (S.flat_gens h₂).2
  exact (N_prod_var ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem sh_add (hγ : IsWindowProfile p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : WindowJets.Sh κ (S.line γ n a) (S.line γ n b)) (s' : WindowJets.Sh κ (S.line γ n a') (S.line γ n b')) :
    WindowJets.Sh κ (S.line γ n (a + a')) (S.line γ n (b + b')) := fun E E' hE => by
  have hE' := WindowJets.unif_shear_one hE κ
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 hE
  have h₃ := (unif_pair_iff.1 hE').1
  have m := fun {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) => S.line_mem hγ hE
  rw [S.line_add hγ h₃, S.line_add hγ h₁, S.line_add hγ h₂, box_box S hE' (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    box_box S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem sh_line_pow (hγ : IsWindowProfile p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, lev a (k + i) ≤ lev b k) :
    WindowJets.Sh ((p : ZMod (p ^ n)) ^ i * χ) (S.line γ n a) (S.line γ n b) := by
  have single : ∀ (j : Fin n) t E, Unif E →
      S.line γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.line_single hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine WindowJets.pairs_induction (ι := Unit) i
    (P := fun A B => WindowJets.Sh ((p : ZMod (p ^ n)) ^ i * χ) (S.line γ n fun k => A ((), k))
      (S.line γ n fun k => B ((), k)))
    (fun A B A' B' s s' => sh_add S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.line_zero γ _).trans (S.line_zero γ _).symm)
  · have gen := (S.sh_pow hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.G_zero hγ hE]
    exact (S.line_zero γ E).trans (HCone.smul_zero t).symm
  · exact ((S.sh_pow hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem comb_two (hγ : IsWindowProfile p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.comb γ n E a = (S.line γ n (fun j => a (α, j)) (E α) ⊞₂ S.line γ n (fun j => a (β, j)) (E β)) ⊞₂
      finsetBoxSum ((Finset.univ.erase α).erase β) fun δ => S.line γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_many hE
  flat.finsetBoxSum_two₂ (u := fun δ => S.line γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.line_mem hγ ((unif_pi_iff.1 hE).1 δ) _)

end CombShear

theorem combShear : CombShear := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := profile_gam (p := p) hU.measurableSet hI
  have upd : Unif fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using WindowJets.unif_update hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [CombShear.comb_two S hγ upd e, CombShear.comb_two S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, CombShear.sh_line_pow S hγ i χ hl _ _ (WindowJets.unif_two hE e)]
  refine congrArg _ (finsetBoxSum_congr₃ fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end AbcNumberFields.DegreeFree.Continued
