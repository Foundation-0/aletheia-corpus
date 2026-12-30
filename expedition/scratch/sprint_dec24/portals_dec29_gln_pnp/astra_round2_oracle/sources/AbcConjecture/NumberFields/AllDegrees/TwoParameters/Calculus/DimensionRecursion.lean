import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Calculus.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
variable [Size]

namespace RecStage

section lists

theorem lsum_const {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem lsum_filter {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_univ_filter {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [lsum_filter, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section generic
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → Witt p}

theorem relDim_nonneg (h1 : MirrorRules) (x x' : LatticeWord (Letter ι V)) : 0 ≤ relDim p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem relDim_eq_zero (h1 : MirrorRules) {x x' : LatticeWord (Letter ι V)} (h : aWord p dep N y x' ≤ aWord p dep N y x) :
    relDim p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem relDim_triangle (h1 : MirrorRules) (x x' x'' : LatticeWord (Letter ι V)) :
    relDim p dep N y x x'' ≤ relDim p dep N y x x' + relDim p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem relDim_inf_le (h1 : MirrorRules) (x x' x'' : LatticeWord (Letter ι V)) :
    relDim p dep N y x (x' ⊓ x'') ≤ relDim p dep N y x x' + relDim p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem aWord_atom_le (hloc : IndexLocal) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    aWord p dep N y (.atom (.t v T θ)) ≤ aWord p dep N y (.atom (.t w T' θ)) := by
  show (indGt dep _ (y v) (towerIndicator T) (θ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype ≤
    (indGt dep _ (y w) (towerIndicator T') (θ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N) (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem aWord_sups_le {x₀ b : LatticeWord (Letter ι V)} {l : List (LatticeWord (Letter ι V))} (hb : b ∈ l) :
    aWord p dep N y (LatticeWord.sups x₀ l) ≤ aWord p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change aWord p dep N y a ⊓ aWord p dep N y (LatticeWord.sups x₀ t) ≤ aWord p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end generic

theorem rule_le {ι V : Type} {len : LatticeWord (Letter ι V) → LatticeWord (Letter ι V) → ℝ} {r : Rule ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    lsum_const r.pl (fun f => dp r.z f.ϖ * f.g) (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem templateTowerDepth_le (hn : 0 < n) (l : TemplateTower ι κ φ s) : templateDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | jf | jm | u <;> simp [templateDepth]; omega

theorem place_mem_stageTowers₃ (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : TemplateTower ι κ φ s) ∈ (StageTowers κ i : Finset (TemplateTower ι κ φ s)) := by
  simp [StageTowers]

theorem stageTowers_mono₃ {i j : Fin s} (h : j ≤ i) : (StageTowers κ j : Finset (TemplateTower ι κ φ s)) ⊆ StageTowers κ i := by
  intro l hl
  rcases l with m | c | jf | ⟨j', m⟩ | u <;> simp [StageTowers] at hl ⊢
  exact hl.trans h

theorem relationTowers_subset_stageTowers₃ (i : Fin s) : (RelationTowers κ : Finset (TemplateTower ι κ φ s)) ⊆ StageTowers κ i := by
  intro l hl
  rcases l with m | c | jf | ⟨j', m⟩ | u <;> simp [StageTowers, RelationTowers] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem pointVal_eq {z : ι → Witt p} {ρ : κ → MvPolynomial ι (Witt p)} {pl : ℕ → ι}
    {v w : TemplatePoint ι s (bT ι n s k)} {l : TemplateTower ι κ Unit s}
    (h : pointBase (s := s) (k := k) n z ρ pl v l = pointBase (s := s) (k := k) n z ρ pl w l) :
    pointVal (s := s) (k := k) n z ρ pl v l = pointVal (s := s) (k := k) n z ρ pl w l := by
  simp only [pointVal, Pt.frob, h]

theorem pointBase_true_eq (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) {i j : Fin s}
    (h : j ≤ i) (l : TemplateTower ι κ Unit s) (hl : l ∈ (StageTowers κ j : Finset (TemplateTower ι κ Unit s))) :
    pointBase (s := s) (k := k) n z ρ pl (.inr (.inl j)) l = pointBase (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [StageTowers] at hl; simp [pointBase, hl, hl.trans h])

theorem pointBase_zero_eq (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (i : Fin s)
    (l : TemplateTower ι κ Unit s) (hl : l ∈ (RelationTowers κ : Finset (TemplateTower ι κ Unit s))) :
    pointBase (s := s) (k := k) n z ρ pl (.inl ()) l = pointBase (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [RelationTowers] at hl <;> rfl

def gridPoly {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (i : Fin s) :
    TemplateTower ι κ Unit s → MvPolynomial (Fin d) (Witt p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem eval_gridPoly_grid {d : ℕ} (e : ι ≃ Fin d) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (bT ι n s k + 1)) (l : TemplateTower ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : Witt p)) (gridPoly e ρ pl i l) =
      pointBase (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [gridPoly, pointBase] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem eval_gridPoly_true {d : ℕ} (e : ι ≃ Fin d) {z : ι → Witt p} {ρ : κ → MvPolynomial ι (Witt p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : TemplateTower ι κ Unit s) :
    eval (fun a => z (e.symm a)) (gridPoly e ρ pl i l) =
      pointBase (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [gridPoly, pointBase] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values


section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem aWord_Y_le (hloc : IndexLocal) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    aWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (RelationTowerWord (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      aWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (TruePointWord (ι := ι) (φ := Unit) (k := k) κ n i) :=
  aWord_atom_le hloc (relationTowers_subset_stageTowers₃ i) (fun l hl => pointVal_eq (pointBase_zero_eq z ρ pl i l hl))

theorem aWord_S_le (hloc : IndexLocal) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    aWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (TruePointWord (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      aWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (TruePointWord (ι := ι) (φ := Unit) (k := k) κ n i) :=
  aWord_atom_le hloc (stageTowers_mono₃ h) (fun l hl => pointVal_eq (pointBase_true_eq z ρ pl h l hl))

theorem aWord_Gam_le (hspan : GridSpanWith Size.grid) (hL : Large ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → Witt p} {ρ : κ → MvPolynomial ι (Witt p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : Size.sz k < p) {N : ℝ} (hN : (Size.sz k : ℝ) ≤ N)
    (i : Fin s) :
    aWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (Gam (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      aWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (TruePointWord (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by have := Size.big k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hgrid : Size.grid (Fintype.card ι) n (gM k s) < p := lt_trans hL.grid hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((gM k s : ℕ) : ℝ) * (thC k s * N) := by
    have h0 : (k : ℝ) / thC k s ≤ gM k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have hdeg : ∀ l, (gridPoly e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [gridPoly, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [gridPoly, totalDegree_X]; exact hk
    · simp only [gridPoly]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [gridPoly]
  intro q hq
  change (q : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) ∈ indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p)
    (pointVal (s := s) (k := k) n z ρ pl (.inr (.inl i))) (towerIndicator (StageTowers κ i)) (thC k s * N)
  have hQ : (q : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) ∈ weightedDegreeLE p (templateDepth ι κ Unit n s) (JetTheory.Kb p) 1 N :=
    mem_dLe.2 fun a ha => (mem_dLt.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ Size.grid (Fintype.card ι) n (gM k s)) →
      (q : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) ∈ indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p)
        (Pt.frob (fun l => n - templateDepth ι κ Unit n s l) fun l => eval (fun a => ((ω a : ℤ) : Witt p)) (gridPoly e ρ pl i l))
        (towerIndicator (StageTowers κ i)) (thC k s * N + thC k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (side ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (bT ι n s k + 1) := toLarge g₀
    have hg : ∀ a, ((ω a : ℤ) : Witt p) = ((g (e.symm a) : ℕ) : Witt p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have hev : (fun l => eval (fun a => ((ω a : ℤ) : Witt p)) (gridPoly e ρ pl i l)) =
        pointBase (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact eval_gridPoly_grid e z ρ pl i g l
    rw [hev]
    unfold Gam at hq
    have hmem := aWord_sups_le (p := p) (dep := templateDepth ι κ Unit n s) (N := N)
      (y := pointVal (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) ∈ indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p)
      (pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (towerIndicator (StageTowers κ i)) (2 * thC k s * N) at hmem
    rwa [show 2 * thC k s * N = thC k s * N + thC k s * N by ring] at hmem
  have key := hspan (Fintype.card ι) n (gM k s) p hgrid (TemplateTower ι κ Unit s) (templateDepth ι κ Unit n s)
    (gridPoly e ρ pl i) k (StageTowers κ i) N (thC k s * N) (thC k s * N) q (templateTowerDepth_le hn) hdeg
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z (e.symm a))
  have htrue : (fun l => eval (fun a => z (e.symm a)) (gridPoly e ρ pl i l)) =
      pointBase (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (eval_gridPoly_true e pl i fun c => (hρ c).2)
  rw [htrue] at key
  exact key

end main

section consts

def stepFactor (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eC k)

def stepError (k s : ℕ) : ℝ := 1 / ((Size.sz k : ℝ) * (cC k s 1 * eC k))

theorem recursionConst_pos₂ {k : ℕ} (hk : 1 ≤ k) : 0 < eC k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eC
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0 2))

theorem recursionConst_div_sq_le_one₂ {k : ℕ} (hk : 1 ≤ k) : eC k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  rw [div_le_one (by linarith)]
  unfold eC
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem cC_pos {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < cC k s j := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold cC
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold qC
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0))
  · exact pow_pos (div_pos (recursionConst_pos₂ hk) (pow_pos hk0 2)) _

theorem cC_mono {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : cC k s 1 ≤ cC k s j := by
  unfold cC
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold qC; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (recursionConst_pos₂ hk).le (sq_nonneg _)) (recursionConst_div_sq_le_one₂ hk) (by omega)

end consts

end RecStage

open RecStage in
theorem recStage : RecStage := by
  intro h1 hloc hspan ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN hN3 hdp hgap hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := recursionConst_pos₂ hk
  have hc1 : 0 < cC k s 1 := cC_pos hk one_ne_zero
  have hR0 : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by have := Size.big k; omega)
  have hA : 0 ≤ stepFactor k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ stepError k s := (one_div_pos.2 (mul_pos hR0 (mul_pos hc1 he))).le
  set Y := pointVal (s := s) (k := k) n z ρ pl
  have hdp' : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f := by
    intro i f
    cases f
    exact hdp i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n ⟨j, h⟩) (Kw κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (Kw κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact relDim_nonneg h1 _ _
    · exact le_rfl
  have hSY : ∀ i : Fin s, relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (RelationTowerWord κ n) = 0 :=
    fun i => relDim_eq_zero h1 (aWord_Y_le hloc z ρ pl N i)
  have hSS : ∀ i j : Fin s, j ≤ i → relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (TruePointWord κ n j) = 0 :=
    fun i j h => relDim_eq_zero h1 (aWord_S_le hloc z ρ pl N h)
  have hSG : ∀ i : Fin s, relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (Gam κ n i) = 0 :=
    fun i => relDim_eq_zero h1 (aWord_Gam_le hspan hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (prefixMeetWord κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSY i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [prefixMeetWord]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (relDim_inf_le h1 _ _ _).trans ?_
      have h2' := relDim_triangle (p := p) (dep := templateDepth ι κ Unit n s) (N := N) (y := Y) h1 (TruePointWord κ n i)
        (TruePointWord κ n ⟨j, hjs⟩) (Kw κ n x ⟨j, hjs⟩)
      rw [hSS i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstep : ∀ i : Fin s, r i ≤ stepFactor k * ∑ j ∈ Finset.range i, r j + stepError k s := by
    intro i
    rw [hrj i]
    have hD : relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (relDim_inf_le h1 _ _ _).trans ?_
      rw [hSY i, add_zero]
      refine (relDim_inf_le h1 _ _ _).trans ?_
      rw [hSG i, add_zero]
      exact hpre i i le_rfl
    have hD0 := relDim_nonneg (p := p) (dep := templateDepth ι κ Unit n s) (N := N) (y := Y) h1 (TruePointWord κ n i)
      (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n)
    have hX0 := relDim_nonneg (p := p) (dep := templateDepth ι κ Unit n s) (N := N) (y := Y) h1 (TruePointWord κ n i) (Kw κ n x i)
    have hmem : ruleAt κ n x i (prefixMeetWord κ n x i) ∈ (gridTemplate ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((ruleAt κ n x i (prefixMeetWord κ n x i)).pl.map fun f =>
        dp (ruleAt κ n x i (prefixMeetWord κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f) := by
      simp only [ruleAt, List.map_map, Function.comp_def, hdp']
      exact sum_univ_filter _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) - cutLetterExponent k s (i + 1) (stageExponent₂ x i)) *
          relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (Kw κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) *
          relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n) + 1 / (Size.sz k : ℝ) := by
      have h := rule_le (len := relDim p (templateDepth ι κ Unit n s) N Y) (o := (.inl () : TemplatePoint ι s (bT ι n s k)))
        (dp := dp) (e := 1 / (Size.sz k : ℝ))
        (D := relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨f0, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨f0, -, rfl⟩ := List.mem_map.1 hf
          exact relDim_eq_zero h1 (aWord_atom_le hloc (Finset.singleton_subset_iff.2 (place_mem_stageTowers₃ i i f0))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have hgap3 := hgap.2.2 i
    have hc : cC k s 1 ≤ cC k s (i + 1) := cC_mono hk (by omega)
    have hcpos : 0 < cC k s (i + 1) := cC_pos hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)
    set X := relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (Kw κ n x i)
    set D := relDim p (templateDepth ι κ Unit n s) N Y (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n)
    set Sm := ∑ j ∈ Finset.range i, r j
    set c := cC k s (i + 1)
    have h3 : c * eC k * X ≤ c * (k : ℝ) ^ 2 / 3 * Sm + 1 / (Size.sz k : ℝ) := by
      have h4 : c * eC k * X ≤ (S0 - cutLetterExponent k s (i + 1) (stageExponent₂ x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [hgap.2.1 i]) hX0
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * Sm := mul_le_mul hgap3 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * eC k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eC k * (stepFactor k * Sm + stepError k s) =
        c * (k : ℝ) ^ 2 / 3 * Sm + c / ((Size.sz k : ℝ) * cC k s 1) := by
      have he' : eC k ≠ 0 := he.ne'
      have hc1' : cC k s 1 ≠ 0 := hc1.ne'
      have hR' : (Size.sz k : ℝ) ≠ 0 := hR0.ne'
      unfold stepFactor stepError
      field_simp
    have e2 : 1 / (Size.sz k : ℝ) ≤ c / ((Size.sz k : ℝ) * cC k s 1) := by
      rw [div_le_div_iff₀ hR0 (mul_pos hR0 hc1)]
      nlinarith
    rw [e1]
    linarith
  have hgeo : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + stepError k s ≤ (stepFactor k + 2) ^ j * stepError k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ stepFactor k * ∑ j' ∈ Finset.range j, r j' + stepError k s := hstep ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ stepFactor k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstep i
  have h6 := hgeo i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ stepFactor k + 2)
  have hrB : rB k s i / (Size.sz k : ℝ) = (stepFactor k + 2) ^ ((i : ℕ) + 1) * stepError k s := by
    unfold rB stepFactor stepError
    rw [mul_one_div, div_div]
    ring
  rw [hrB, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end AbcNumberFields.BlockC.Gridded.Over
