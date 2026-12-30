module

public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.Heights.Variables.Shear

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

theorem sum_top_mul {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem mass_top {n : ℕ} (κ : ℝ) (t : ℝ≥0) : mass n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [mass]
  | succ m => simpa [mass, mul_assoc] using sum_top_mul m.succ_pos t fun j => (j + 1) * κ
theorem lev_of_le {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : lev a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem lev_succ {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : lev a l = a l + lev a (l + 1) := by
  rw [lev, lev, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem lev_add {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : lev (a + a') l = lev a l + lev a' l := by
  rw [lev, lev, lev, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem lev_top_le (n : ℕ) (t : ℝ≥0) (l : ℕ) : lev (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [lev]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using sum_top_mul hn t fun _ => 1
theorem wt_succ (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem interlace_wt (n i : ℕ) : Interlace (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, lev (wt n (i + 1)) l ≤ lev (wt n i) l + 1 := fun l => by
    rw [wt_succ, lev_add]
    exact add_le_add le_rfl (lev_top_le n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [wt_succ, lev_add]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := lev_succ (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [lev_of_le _ h]
      exact zero_le
theorem sum_gram {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * gram σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, gram, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem sum_min_succ (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem sum_wt_sub_top (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := sum_min_succ m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace LimData
variable {R : Regime} (W : LimData R)
def Fam {σ : Type} [Fintype σ] (R : Regime) (Z : σ → IntVariableSeq) : Prop := (∀ α, ∃ z, R.HasSize (Z α) z) ∧ R.IndepRes Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → IntVariableSeq}
theorem Fam.of_config {z} (h : R.Config Z z) : Fam R Z := ⟨fun α => ⟨_, h.hasSize α⟩, h.indepRes'⟩
theorem Fam.loc (h : Fam R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem Fam.comp (h : Fam R Z) (e : τ ↪ σ) : Fam R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.loc e⟩
theorem Fam.shear [DecidableEq σ] (h : Fam R Z) {α γ : σ} (hne : α ≠ γ) {β χ : IntegerSeq} (hβ : R.Exp β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.HasSize (β • Z α + χ • Z γ) z) :
    Fam R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.shear h.loc hne hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem g_zero (g : GroupSeq) : g • (0 : W.X) = 0 := by
  rw [← BoxCone.zero_smul' (0 : W.X), W.g_smul, BoxCone.zero_smul', BoxCone.zero_smul']
theorem g_dist (g : GroupSeq) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, BoxCone.dist_sq, BoxCone.dist_sq, W.inner_smul_invariant, W.inner_smul_invariant, W.inner_smul_invariant]
theorem K_zero (h : Fam R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  rw [← hc, c.comb_zero]
theorem K_add (h : Fam R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  rw [← hc, c.comb_add]
theorem K_smul (h : Fam R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  rw [← hc, c.comb_smul]
theorem inner_cone_cone (h : Fam R Z) (a b) : ip (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  rw [← hc, c.innerComb, sum_gram]
theorem dist_K_sq (h : Fam R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  rw [← hc, c.dist_comb_sq, sum_gram]
theorem continuous_K (h : Fam R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  exact hc ▸ c.continuous_comb
theorem K_reindex (h : Fam R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.K_sub Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem K_congr {Z' : σ → IntVariableSeq} (h : Fam R Z) (h' : Fam R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra hne
    exact hp ⟨⟨p.1, p.2, hne⟩, rfl⟩
  rw [W.K_sub Z i a h.1 h.2 off, W.K_sub Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem K_single [DecidableEq σ] (h : Fam R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.K_sub Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem K_pair {X Y : IntVariableSeq} (h : Fam R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.K_add h, W.K_single h 0 fun j => a (0, j), W.K_single h 1 fun j => a (1, j)]
  rfl
theorem ζ_smul {X z} (h : R.HasSize X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.K_smul (Fam.of_config h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem inner_cone_zeta_eq_mass (h : Fam R Z) (a) (α : σ) : ip (W.K Z a) (W.ζ 1 (Z α)) = mass R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.K_single h α (top R.n 1), W.inner_cone_cone h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := sum_top_mul j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem nrm_ζ {X z} (h : R.HasSize X z) (t : ℝ≥0) : nrm (W.ζ t X) = t * √W.z2 := by
  have one : nrm (W.ζ 1 X) ^ 2 = W.z2 := by
    rw [BoxCone.nrm_sq]
    exact (W.inner_cone_zeta_eq_mass (Fam.of_config h) _ ()).trans ((mass_top _ _).trans (one_mul _))
  rw [W.ζ_smul h, BoxCone.nrm_smul, ← one, Real.sqrt_sq dist_nonneg]
theorem D_box (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem D_zero : W.D 0 = 0 := by
  rw [← BoxCone.zero_smul' (0 : W.X), W.D_smul, NNReal.coe_zero, zero_mul]
theorem D_K_le {z : σ → ℕ → ℝ} (h : ∀ α, R.HasSize (Z α) (z α)) (hi : R.IndepRes Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, mass R.n W.κ (fun j => a (α, j)) * R.sz (z α) := by
  classical
  have hZ : Fam R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, mass R.n W.κ (fun j => a (α, j)) * R.sz (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.K_zero hZ)).trans W.D_zero).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.K_add hZ, W.K_single hZ α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.D_box _ _).trans (add_le_add (W.D_K _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem inv {Z' : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.SameLaw Z Z') :
    ∃ g : GroupSeq, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.HasSize (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := Regime.match_sameLaw l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.K_g _ g a hf]
  exact W.K_almostEq _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (JetTheory.Loc.pi fun α => l' α i).comp (f γ i)) fun γ => Regime.AlmostEqual.comp hg (f γ)
end LimData

end AbcFoundations.Heights
