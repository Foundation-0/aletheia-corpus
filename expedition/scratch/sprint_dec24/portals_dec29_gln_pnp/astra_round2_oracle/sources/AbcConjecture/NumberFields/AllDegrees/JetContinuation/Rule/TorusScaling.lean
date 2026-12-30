import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace TorusMove

section Lattice
variable {L : Type} [RkLat L]

theorem latticeAut_smul_nnreal_smul (e : ValuePreservingAut L) (t : ℝ≥0) (x : Fil L) : e • (t • x) = t • (e • x) :=
  Fil.mapVal_smul _ _ _ t x

theorem latticeAut_smul_zero (e : ValuePreservingAut L) : e • (0 : Fil L) = 0 :=
  Fil.mapVal_zero _ _ _

theorem latticeAut_smul_boxSum (e : ValuePreservingAut L) {σ : Type} (s : Finset σ) (x : σ → Fil L) :
    e • JetTheory.finsetBoxSum s x = JetTheory.finsetBoxSum s fun α => e • x α := by
  simp only [JetTheory.finsetBoxSum]
  induction s.toList with
  | nil => exact latticeAut_smul_zero e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [ValuePreservingAut.smul_box, ih]

theorem near_nnreal_smul {x y : Fil L} {c : ℝ} (h : Near x y c) (t : ℝ≥0) : Near (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Fil.smul_def, Fil.smul_def, Fil.scale_zero, Fil.scale_zero, NNReal.coe_zero, zero_mul]
    exact Near.refl _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [Fil.smul_step ht, Fil.smul_step ht, key]
      exact h.1 _
    · rw [Fil.smul_step ht, Fil.smul_step ht, key]
      exact h.2 _

theorem near_boxSum {σ : Type} (s : Finset σ) {x y : σ → Fil L} {c : ℝ} (h : ∀ α, Near (x α) (y α) c) :
    Near (JetTheory.finsetBoxSum s x) (JetTheory.finsetBoxSum s y) (s.card * c) := by
  have lists : ∀ l : List σ, Near ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using Near.refl (0 : Fil L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [JetTheory.finsetBoxSum, Finset.length_toList] using lists s.toList
end Lattice

section Names
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem rowVec_apply (r : A → Witt p) (n : ℕ) : rowVec r n = ∑ k, if nameOf A k = n then r k else 0 := by
  unfold rowVec
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem rowVec_name (r : A → Witt p) (k : A) : rowVec r (nameOf A k) = r k := by
  rw [rowVec_apply, Finset.sum_eq_single k (fun k' _ hk' => by simp [(nameOf A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem rowVec_off (r : A → Witt p) {n : ℕ} (hn : ∀ k, nameOf A k ≠ n) : rowVec r n = 0 := by
  rw [rowVec_apply]
  simp [hn]

theorem nameOf_ne_zero (k : A) : nameOf A k ≠ 0 := by
  simp [nameOf]

theorem rowVec_scaleColumn [DecidableEq A] {σ : Type} (l : A) (t : (Kb p)ˣ) (w : Matrix σ A (Witt p)) (α : σ) :
    rowVec (scaleColumn l t w α) = (rowVec (w α)).update (nameOf A l)
      (WittVector.teichmuller p (t : Kb p) * rowVec (w α) (nameOf A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, nameOf A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [rowVec_name, (nameOf A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [scaleColumn]
    · simp [scaleColumn, hk]
  · push Not at hn
    rw [rowVec_off _ hn, rowVec_off _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem unimodular_of_isFrame {σ : Type} {w : Matrix σ A (Witt p)} (hw : IsFrame w) (α : σ) :
    (rowVec (w α)).Unimodular := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨nameOf A l, by rw [rowVec_name]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem isFrame_scaleColumn [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (Kb p)ˣ) {w : Matrix σ A (Witt p)}
    (hw : IsFrame w) : IsFrame (scaleColumn l t w) := by
  let f : (A → Kb p) →ₗ[Kb p] (A → Kb p) :=
    { toFun := fun v k => if k = l then (t : Kb p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have ek := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using ek
    · simpa [f, hk] using ek
  have rows : (fun α k => (scaleColumn l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, scaleColumn, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, scaleColumn, hk]
  unfold IsFrame
  rw [rows]
  exact hw.map' f ker
end Names

end TorusMove

open TorusMove in
theorem torusMove : TorusMove := by
  intro carr move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l hZ hg0 hgh hZg σ _ w a t hw
  set H := carrier m Z with hHdef
  have hH := carr p m Z hZ
  let B : Matrix σ A (Witt p) → R.Ω.F := fun u => JetTheory.finsetBoxSum Finset.univ fun α =>
    JetTheory.finsetBoxSum Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (rowVec (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have hv0 : ∀ r : A → Witt p, rowVec r 0 = 0 := fun r => rowVec_off r fun k => nameOf_ne_zero k
  have term : ∀ u : Matrix σ A (Witt p), IsFrame u → ∀ α (j : Fin (m + 1)),
      H • homFiltration R.hφ (R.Λ.line (rowVec (u α)) ((j : ℕ) + 1)) =
        h • homFiltration R.hφ (R.X.a g • R.Λ.line (rowVec (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.line_move g _ _ (hv0 _) (unimodular_of_isFrame hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (hv0 _) (unimodular_of_isFrame hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, nameOf A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, hZg k]
    · push Not at hk
      exact absurd (rowVec_off _ hk) hn
  have expand : ∀ u : Matrix σ A (Witt p), IsFrame u →
      ruleOf R Z u a = homFiltration (R.hφ.comp (W.act_length h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • homFiltration R.hφ (R.X.a g • B u)
    simp only [B, latticeAut_smul_boxSum, latticeAut_smul_nnreal_smul]
    show homFiltration (W.act_length H) _ = homFiltration (W.act_length h) (homFiltration R.hφ _)
    simp only [JetTheory.mapFiltration_finsetBox, FiniteLengthSystem.mapFiltration_smul₂]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (Dm : ℕ) (s : (Kb p)ˣ) (Y : R.Ω.F),
      ofUnit ((frameLevel R h g (nameOf A l)).tor p Dm s) • homFiltration (R.hφ.comp (W.act_length h)) (R.X.a g • Y) =
        homFiltration (R.hφ.comp (W.act_length h)) (R.X.a g • (ofUnit ((R.X.nl (nameOf A l)).tor p Dm s) • Y)) := by
    intro Dm s Y
    have lvl : frameLevel R h g (nameOf A l) =
        Lvl.map (R.hφ.comp (W.act_length h)) (R.X.mvL g (R.X.nl (nameOf A l))) := rfl
    rw [lvl, ← Lvl.map_tor _ (R.hφ.comp (W.act_length h)), ← homFiltration_unit_smul, smul_smul, ← R.X.a_mul_tor, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), TendsNear p
      (fun Dm => ofUnit ((R.X.nl (nameOf A l)).tor p Dm (rootUnit Dm t)) •
        R.Λ.line (rowVec (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (rowVec (scaleColumn l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [rowVec_scaleColumn]
    exact R.Λ.line_torus _ t _ _ (nameOf_ne_zero l) (hv0 _) (unimodular_of_isFrame hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set Am : ℝ := ∑ i, (a i : ℝ) with hAm
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ Am := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (Am * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with Dm hD
  have hpD : (0 : ℝ) < (p : ℝ) ^ Dm := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ Dm := div_nonneg hC0 hpD.le
  rw [expand w hw, expand _ (isFrame_scaleColumn l t hw), pull]
  refine (near_homFiltration _).2 (Near.smul _ ?_)
  simp only [B, latticeAut_smul_boxSum, latticeAut_smul_nnreal_smul]
  have inner : ∀ α, Near
      (JetTheory.finsetBoxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (ofUnit ((R.X.nl (nameOf A l)).tor p Dm (rootUnit Dm t)) • R.Λ.line (rowVec (w α)) ((j : ℕ) + 1)))
      (JetTheory.finsetBoxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (rowVec (scaleColumn l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (Am * (C / (p : ℝ) ^ Dm))) := by
    intro α
    refine near_boxSum _ fun j => ?_
    refine (near_nnreal_smul ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) hpD.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (near_boxSum _ inner).mono (le_of_eq ?_)
  ring

end AbcNumberFields.DegreeFree.Continued
