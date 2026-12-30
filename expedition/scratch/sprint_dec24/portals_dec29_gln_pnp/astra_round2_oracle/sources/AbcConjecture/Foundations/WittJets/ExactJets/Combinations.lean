module
public import AbcConjecture.Foundations.WittJets.ExactJets.Cone
public import AbcConjecture.Foundations.WittJets.ExactJets.DigitBandSums
public import AbcConjecture.Foundations.WittJets.ExactJets.GaussJointNormality
import AbcConjecture.Foundations.WittJets.ExactJets.Combinations.OneVariable
import AbcConjecture.Foundations.Heights.JetTiling.TilingLaws

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {D : Digits W}
namespace Sys
variable (S : Sys D)

def comb (γ : ℝ → ℝ≥0) (n : ℕ) : Heights.Comb W n := fun E a =>
  finsetBoxSum Finset.univ fun α => finsetBoxSum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → NameSampleSpace → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem comb_eq (γ : ℝ → ℝ≥0) (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.comb γ n E a = finsetBoxSum Finset.univ fun α => S.line γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem comb_unit_type (γ : ℝ → ℝ≥0) (E : NameSampleSpace → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.comb γ n (fun _ : Unit => E) a = S.line γ n (fun j => a ((), j)) E := by
  rw [comb_eq, Finset.univ_unique, finsetBoxSum_singleton₂]

omit [W.IsDense] [DecidableEq σ] in
private theorem comb_smul (γ : ℝ → ℝ≥0) (E : σ → NameSampleSpace → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.comb γ n E (t • a) = t • S.comb γ n E a := by
  rw [comb_eq, comb_eq, smul_finsetBoxSum]
  exact finsetBoxSum_congr₃ fun α _ => S.line_smul γ t _ _

private theorem comb_add (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.comb γ n E (a + b) = S.comb γ n E a ⊞₂ S.comb γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_many hE
  have unif := (unif_pi_iff.1 hE).1
  rw [comb_eq, comb_eq, comb_eq, ← flat.finsetBoxSum_box₂ (fun α _ => mem α _ (S.line_mem hγ (unif α) _))
    fun α _ => mem α _ (S.line_mem hγ (unif α) _)]
  exact finsetBoxSum_congr₃ fun α _ => S.line_add hγ (unif α) _ _

theorem comb_single (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.comb γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_many hE
  have unif := (unif_pi_iff.1 hE).1
  rw [comb_eq, flat.finsetBoxSum_single₂ (Finset.mem_univ α) (mem α _ (S.line_mem hγ (unif α) _)) fun β _ e => by
    rw [← S.line_zero γ (E β)]
    exact congrArg (S.line γ n · (E β)) (funext fun k => by simp [e]),
    S.line_single hγ (unif α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem inner_comb₂ (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (hE : Unif fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    ip (S.comb γ n E a) (S.comb γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * Heights.gram σ n (profileInnerProduct p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, orth⟩ := S.exists_many hE
  have unif := (unif_pi_iff.1 hE).1
  rw [comb_eq, comb_eq, flat.inner_boxF_boxF_eq_sum (fun α _ => mem α _ (S.line_mem hγ (unif α) _))
    fun α _ => mem α _ (S.line_mem hγ' (unif α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    orth α β _ _ e.symm (S.line_mem hγ (unif α) _) (S.line_mem hγ' (unif β) _), S.inner_line_eq_sum_min_mul_pip hγ hγ' (unif α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [Heights.gram, e.symm]]
  simp [Heights.gram]

private theorem normal_and_fix_comb (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    InInvariantPolarCone (S.comb γ n E a) ∧ Fix (fun ω α => E α ω) (S.comb γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.exists_many hE
  hN _ (flat.finsetBoxSum_mem fun α _ => mem α _ (S.line_mem hγ ((unif_pi_iff.1 hE).1 α) _))

private theorem comb_sub (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.comb γ n E a = S.comb γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_many hE
  exact flat.finsetBoxSum_embedding (u := fun α => S.line γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.line_mem hγ ((unif_pi_iff.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, line_zero]

private theorem comb_two (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.comb γ n E a = (S.line γ n (fun j => a (α, j)) (E α) ⊞₂ S.line γ n (fun j => a (β, j)) (E β)) ⊞₂
      finsetBoxSum ((Finset.univ.erase α).erase β) fun δ => S.line γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_many hE
  flat.finsetBoxSum_two₂ (u := fun δ => S.line γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.line_mem hγ ((unif_pi_iff.1 hE).1 δ) _)

private theorem comb_shear (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, Heights.lev (fun j => a (α, j)) m ≤ Heights.lev (fun j => a (β, j)) m) :
    S.comb γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.comb γ n E a := by
  have two := WindowJets.unif_two hE e
  rw [S.comb_two hγ (WindowJets.unif_update hE e u χ) e, S.comb_two hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.sh_line hγ χ ha _ _ (by simpa using WindowJets.unif_shear two u 0),
    S.line_unit hγ _ u (unif_pair_iff.1 two).1]
  refine congrArg _ (finsetBoxSum_congr₃ fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem comb_near (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, IsBoundedBorelProfile p (δ α i)) ∧
      Near Ξ (S.comb γ n E a) (finsetBoxSum Finset.univ fun α => digitSum D n (δ α) (E α)) := by
  have unif := (unif_pi_iff.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.p7
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => WindowJets.isBoundedBorelProfile_zero, near_zero.2 (finsetBoxSum_congr₃ fun α _ => ?_)⟩
    rw [digitSum, Finset.univ_eq_empty, finsetBoxSum_empty₃, Finset.range_zero, finsetBoxSum_empty₃]
  | succ m =>
    have one : ∀ α, lin ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [lin, Matrix.one_apply]
    have dig_one : ∀ α i, digitOfLinearForm i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = dig p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : dig p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [dig]
      have d₁ : dig p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [dig, ZMod.val_one]
      funext ω
      simp [digitOfLinearForm, lin, Matrix.one_apply, apply_ite (dig p 0), d₀, d₁]
    choose δ prof near using fun α => S.near_line hγ (unif α) fun j => a (α, j)
    have := chart hE 1 isUnit_one δ prof (fun α => S.line γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.isNormalPoint_line hγ _).eqv.fix (unif α)) (fun α => by rw [one]; exact near α) hp
    simp only [dig_one] at this
    exact ⟨_, δ, prof, this⟩

theorem normal_comb (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    Normal (S.comb γ n E a) := by
  obtain ⟨Ξ, δ, hδ, near⟩ := S.comb_near hγ hE a
  have digits := WindowJets.unif_digits hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => dig p q.2 ∘ E q.1) digits
  have bands := normal_bands D (le_trans (by norm_num) S.p7) (E := fun q : σ × Fin n => dig p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.finsetBoxSum_prod fun q => mem _ q (hδ _ _)] at bands
  rw [finsetBoxSum_congr₃ (u := fun α => digitSum D n (δ α) (E α)) fun α _ =>
    flat.finsetBoxSum_range fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at near
  rwa [Normal, near.law.1, near.law.2.1]

theorem isZeta (hγ : IsWindowProfile p γ) (le : ∀ μ, γ μ ≤ lam) : Heights.IsZeta (S.comb γ n) (profileInnerProduct p γ γ) (profileLogIntegral p γ) lam where
  add _ a b hE := S.comb_add hγ hE a b
  smul E t a _ := S.comb_smul γ E t a
  gram _ a b hE := S.inner_comb₂ hγ hγ hE a b
  sub _ i _ hE ha := S.comb_sub hγ hE i ha
  equi E a g hE := by
    rw [comb_eq, renaming_smul_finsetBoxSum]
    exact finsetBoxSum_congr₃ fun α _ => (S.isNormalPoint_line hγ _).eqv g _ ((unif_pi_iff.1 hE).1 α)
  shear E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.comb_shear hγ hE a e u χ ha
  shift_invariant E Z f a hE ind ha := by
    rw [comb_unit_type, comb_unit_type]
    have eqv := (S.isNormalPoint_line hγ fun j => a ((), j)).eqv
    exact shift_box_eq eqv ((S.line_le_F hγ le _).mono_F eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE hE' := by
    rw [comb_unit_type, comb_unit_type]
    simpa using Mod (S.isNormalPoint_line hγ _).eqv (le_iff.1 (S.line_le_F hγ le fun j => a ((), j))) hE hE'
  massF E Z a hE ind := by
    have mem := S.line_mem hγ hE fun j => a ((), j)
    have sub := (S.flat_gens hE).2
    have prod := N_prod_var ind (sub _ mem).1 (inInvariantPolarCone_variableFiltration hE.1) (sub _ (mem.box (S.top_mem E))).1 (sub _ mem).2
      (fix_varFiltration hE.1) (cone_fix Z).1.zero (fix_varFiltration ind.2.1)
    rw [Heights.lab, one_smul, comb_unit_type, ← S.mass_line hγ hE]
    refine (congrArg _ (varFiltration_pair ind).1).trans ?_
    simpa using prod.2.1
  inX _ _ _ _ := LeveledPartitionPartyModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (N_prod_var ind (S.normal_and_fix_comb hγ hE a).1 (S.normal_and_fix_comb hγ hE b).1 (S.comb_add hγ hE a b ▸ (S.normal_and_fix_comb hγ hE _).1)
      (S.normal_and_fix_comb hγ hE a).2 (S.normal_and_fix_comb hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.normal_and_fix_comb hγ hE a).1.mean
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.normal_comb hγ hE a).subGaussian₃ 2
    refine (Heights.JetTiling.tail_of_moment _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem cone_comb (hγ : IsWindowProfile p γ) (hE : Unif fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.comb γ n E a := by
  have zero : 0 = S.comb γ n E 0 := (finsetBoxSum_eq_zero fun α _ => S.line_zero γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.G_zero hγ ((unif_pi_iff.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.comb_single hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.comb_add hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.comb_smul γ E c a).symm⟩

omit [Fintype σ] in
private theorem gram_le {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : Heights.gram σ n κ x y ≤ n * κ := by
  rw [Heights.gram]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem dist_comb (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (hE : Unif fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.comb γ n E a) (S.comb γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * profileLogSqDist p γ γ' := by
  have nonneg : 0 ≤ profileLogSqDist p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, Heights.gram σ n (profileLogSqDist p γ γ') x y =
      Heights.gram σ n (profileInnerProduct p γ γ) x y + Heights.gram σ n (profileInnerProduct p γ' γ') x y - 2 * Heights.gram σ n (profileInnerProduct p γ γ') x y := fun x y => by
    simp only [Heights.gram, profileLogSqDist_eq hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.comb γ n E a) (S.comb γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * Heights.gram σ n (profileLogSqDist p γ γ') x y * a y := by
        rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, S.inner_comb₂ hγ hγ hE, S.inner_comb₂ hγ' hγ' hE, S.inner_comb₂ hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * profileLogSqDist p γ γ') * a y := by
        gcongr with x _ y _
        exact gram_le nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * profileLogSqDist p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem jets_comb {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) (𝒥 : Jets W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, Unif E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : Unif fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = finsetBoxSum Finset.univ fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_many hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((unif_pi_iff.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.comb_smul E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      finsetBoxSum s fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.comb_smul E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.comb_add E _ _ hE, ih, single, finsetBoxSum_insert flat hq fun q _ =>
        mem q.1 _ (S.term_mem (profile_oneA (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem comb_tile {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) (𝒥 : Jets W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, Unif E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : Unif fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    Heights.tile 𝒥 E a = S.comb (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_many hE
  have unif := (unif_pi_iff.1 hE).1
  have pf : ∀ l : Λ, IsWindowProfile p (windowIndicator η l) := fun l => profile_oneA (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (windowIndicator η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.term_mem (pf l) t j _)
  rw [Heights.tile, S.jets_comb hΛ 𝒥 h hE, flat.finsetBoxSum_prod fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, comb]
  refine finsetBoxSum_congr₃ fun α _ => ?_
  rw [flat.finsetBoxSum_prod fun q : Λ × Fin n => term α q.1 q.2 _, flat.finsetBoxSum_comm fun l _ j _ => term α l j _]
  refine finsetBoxSum_congr₃ fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.G_sum (fun (l : Λ) _ => (pf l).smul _) j.2 (unif α), smul_finsetBoxSum]
  exact finsetBoxSum_congr₃ fun l _ => by rw [S.G_smul (pf l) _ j.2 (unif α), mul_smul]

end Sys
end AbcFoundations.WittJets
