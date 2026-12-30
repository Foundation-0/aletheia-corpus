module

public import AbcConjecture.Foundations.JetTheory.WindowJets.Shear

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

theorem exists_prodCone {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, NameSampleSpace → Γ α} (h : IndepF Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, FlatCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InInvariantPolarCone x ∧ Fix (Z α) x) : ∃ ℒ : Set W.M.F, FlatCone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, InInvariantPolarCone x ∧ Fix (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        ip (finsetBoxSum Finset.univ x) (finsetBoxSum Finset.univ x') = ∑ α, ip (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := exists_indep Unit (Loc.pi h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    N_prodF h ind.symm (fun α => (flat α).isCone) hN hx hx' (cone_fix Z').1.zero (cone_fix Z').1.zero
  simp only [box_zero, coneInner_zero_left, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = finsetBoxSum Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (finsetBoxSum_eq_zero fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_finsetBoxSum c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).finsetBoxSum_single₂ (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (cone_fix _).1.finsetBoxSum₂ fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace WindowJets
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, Window D n η l) {σ : Type} [Fintype σ]

def comb (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  finsetBoxSum Finset.univ fun α => comb₁ T (fun q => a (α, q)) (E α)

theorem comb_unit_type (E : NameSampleSpace → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    comb T (fun _ : Unit => E) a = comb₁ T (fun q => a ((), q)) E := by
  rw [comb, Finset.univ_unique, finsetBoxSum_singleton₂]

variable [DecidableEq σ] [W.IsDense] (h : Wins p η Λ) {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω)
include h hE

theorem exists_manyCone : ∃ ℒ : Set W.M.F, FlatCone ℒ ∧ (∀ α a, comb₁ T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, InInvariantPolarCone x ∧ Fix (fun ω α => E α ω) x) ∧
    ∀ a b, ip (comb T E a) (comb T E b) = ∑ α, ip (comb₁ T (fun q => a (α, q)) (E α))
      (comb₁ T (fun q => b (α, q)) (E α)) := by
  obtain ⟨unif, ind⟩ := unif_pi_iff.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    exists_prodCone ind (fun α => flat_cone T (unif α) h) fun α x hx => cone_sub (unif α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (comb_mem T _ a), hN, fun a b =>
    prod _ _ (fun α => comb_mem T _ _) fun α => comb_mem T _ _⟩

theorem many_add (a b : σ × Λ × Fin n → ℝ≥0) : comb T E (a + b) = comb T E a ⊞₂ comb T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := exists_manyCone T h hE
  rw [comb, comb, comb, ← flat.finsetBoxSum_box₂ (fun α _ => mem α _) fun α _ => mem α _]
  exact finsetBoxSum_congr₃ fun α _ => comb_add T ((unif_pi_iff.1 hE).1 α) h _ _

theorem many_gram (a b : σ × Λ × Fin n → ℝ≥0) : ip (comb T E a) (comb T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * wd η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := exists_manyCone T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => gram_comb T ((unif_pi_iff.1 hE).1 α) h _ _

theorem many_sub {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : comb T E a = comb T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := exists_manyCone T h hE
  exact flat.finsetBoxSum_embedding i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, comb_zero]

theorem inInvariantPolarCone_jetCombination (a : σ × Λ × Fin n → ℝ≥0) : InInvariantPolarCone (comb T E a) ∧ Fix (fun ω α => E α ω) (comb T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := exists_manyCone T h hE
  hN _ (flat.finsetBoxSum_mem fun α _ => mem α _)

theorem many_two {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : comb T E a =
    (comb₁ T (fun q => a (α, q)) (E α) ⊞₂ comb₁ T (fun q => a (γ, q)) (E γ)) ⊞₂
      finsetBoxSum ((Finset.univ.erase α).erase γ) fun δ => comb₁ T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := exists_manyCone T h hE
  flat.finsetBoxSum_two₂ e fun δ => mem δ _

omit h [W.IsDense] in
theorem unif_two {α γ : σ} (e : α ≠ γ) : Unif (pair (E α) (E γ)) :=
  hE.comp (balanced_hom ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem unif_update {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    Unif fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (balanced_hom f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem many_shear (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, tail (fun q => a (α, q)) l (m + i) ≤ tail (fun q => a (γ, q)) l m) :
    comb T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = comb T E a := by
  have two := unif_two hE e
  rw [many_two T h (unif_update hE e β _) e, many_two T h hE e, Function.update_self, Function.update_of_ne e.symm,
    sh_comb T h i χ ha _ _ (by simpa using unif_shear two β 0), comb_unit T _ β (unif_pair_iff.1 two).1]
  refine congrArg _ (finsetBoxSum_congr₃ fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem many_prod {Δ : Type} {Z : NameSampleSpace → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : Fix Z y) (hy' : Fix Z y') :
    dist (comb T E a ⊞₂ y) (comb T E b ⊞₂ y') ^ 2 = dist (comb T E a) (comb T E b) ^ 2 + dist y y' ^ 2 :=
  (N_prod_var ind (inInvariantPolarCone_jetCombination T h hE a).1 (inInvariantPolarCone_jetCombination T h hE b).1 (many_add T h hE a b ▸ (inInvariantPolarCone_jetCombination T h hE _).1)
    (inInvariantPolarCone_jetCombination T h hE a).2 (inInvariantPolarCone_jetCombination T h hE b).2 hy hy').1

private theorem many_near (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, IsBoundedBorelProfile p (γ α i)) ∧ Near Ξ (comb T E a) (finsetBoxSum Finset.univ fun α => digitSum D n (γ α) (E α)) := by
  have unif := (unif_pi_iff.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => isBoundedBorelProfile_zero, near_zero.2 (finsetBoxSum_congr₃ fun α _ => ?_)⟩
    rw [comb₁, digitSum, Finset.univ_eq_empty, finsetBoxSum_empty₃, Finset.range_zero, finsetBoxSum_empty₃]
  | succ m =>
    have one : ∀ α, lin ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [lin, Matrix.one_apply]
    have dig_one : ∀ α i, digitOfLinearForm i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = dig p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : dig p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [dig]
      have d₁ : dig p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [dig, ZMod.val_one]
      funext ω
      simp [digitOfLinearForm, lin, Matrix.one_apply, apply_ite (dig p 0), d₀, d₁]
    have prof : ∀ α i, IsBoundedBorelProfile p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • windowIndicator η q.1 else 0) :=
      fun α i => isBoundedBorelProfile_sum fun q _ => by
        split_ifs
        exacts [(isBoundedBorelProfile_windowIndicator _ _).smul _, isBoundedBorelProfile_zero]
    have := chart hE 1 isUnit_one _ prof (fun α => comb₁ T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (isNormalPoint_jet_comb T h _).eqv.fix (unif α))
      (fun α => by rw [one]; exact near_comb T (unif α) h _) hp
    simp only [dig_one] at this
    exact ⟨_, _, prof, this⟩

theorem subGaussian_jetCombination (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : HasSubGaussianMoments (comb T E a) := by
  obtain ⟨Ξ, γ, hγ, near⟩ := many_near T h hE hp a
  have digits := unif_digits hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => dig p q.2 ∘ E q.1) digits
  have sub := D.subGaussian hp (E := fun q : σ × Fin n => dig p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.finsetBoxSum_prod fun q => mem _ q (hγ _ _)] at sub
  rw [finsetBoxSum_congr₃ (u := fun α => digitSum D n (γ α) (E α)) fun α _ =>
    flat.finsetBoxSum_range fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at near
  rwa [HasSubGaussianMoments, near.law.1, near.law.2.1]

end WindowJets
end AbcFoundations.JetTheory
