import AbcConjecture.NumberFields.GridTemplates.Stages
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

variable [Size]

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
  {y : V → ι → ℤ}

theorem relDim_words_nonneg (h1 : C1) (x x' : LatticeWord (Letter ι V)) : 0 ≤ dr p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem relDim_words_eq_zero_of_le (h1 : C1) {x x' : LatticeWord (Letter ι V)} (h : WordSpace₂ p dep N y x' ≤ WordSpace₂ p dep N y x) :
    dr p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem relDim_words_triangle (h1 : C1) (x x' x'' : LatticeWord (Letter ι V)) :
    dr p dep N y x x'' ≤ dr p dep N y x x' + dr p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem relDim_words_inf_le (h1 : C1) (x x' x'' : LatticeWord (Letter ι V)) :
    dr p dep N y x (x' ⊓ x'') ≤ dr p dep N y x x' + dr p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem wordSpace_atom_le₂ (h1f : C1f) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    WordSpace₂ p dep N y (.atom (.t v T θ)) ≤ WordSpace₂ p dep N y (.atom (.t w T' θ)) := by
  show (indGt dep _ (auxiliaryPoint p _ (y v)) (towerIndicator T) (θ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype ≤
    (indGt dep _ (auxiliaryPoint p _ (y w)) (towerIndicator T') (θ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem wordSpace_sups_le₂ {x₀ b : LatticeWord (Letter ι V)} {l : List (LatticeWord (Letter ι V))} (hb : b ∈ l) :
    WordSpace₂ p dep N y (LatticeWord.sups x₀ l) ≤ WordSpace₂ p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change WordSpace₂ p dep N y a ⊓ WordSpace₂ p dep N y (LatticeWord.sups x₀ t) ≤ WordSpace₂ p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem rule_le {r : Rule ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * dr p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (dr p dep N y r.S f.P + dr p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, dr p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, dr p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * dr p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (dr p dep N y r.S f.P + dr p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    lsum_const r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => dr p dep N y r.S f.P + dr p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end generic

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem templateDepth_le_of_pos₂ (hn : 0 < n) (l : TemplateTower ι κ φ s) : templateDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | jf | jm | u <;> simp [templateDepth] <;> omega

theorem place_mem_stageTowers₄ (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : TemplateTower ι κ φ s) ∈ (StageTowers κ i : Finset (TemplateTower ι κ φ s)) := by
  simp [StageTowers]

theorem stageTowers_mono₄ {i j : Fin s} (h : j ≤ i) : (StageTowers κ j : Finset (TemplateTower ι κ φ s)) ⊆ StageTowers κ i := by
  intro l hl
  rcases l with m | c | jf | ⟨j', m⟩ | u <;> simp [StageTowers] at hl ⊢
  exact hl.trans h

theorem relationTowers_subset_stageTowers₄ (i : Fin s) : (RelationTowers κ : Finset (TemplateTower ι κ φ s)) ⊆ StageTowers κ i := by
  intro l hl
  rcases l with m | c | jf | ⟨j', m⟩ | u <;> simp [StageTowers, RelationTowers] at hl ⊢

def xiC {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    TemplateTower ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def xiV (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    TemplateTower ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_xiC_eq_xiV {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : TemplateTower ι κ φ s) :
    eval (fun a => w (e.symm a)) (xiC e ρ u i l) = xiV ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [xiC, xiV] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem templateValue_at_grid_point (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (bT ι n s k + 1)) (l : TemplateTower ι κ φ s) :
    yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = xiV ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [yv, xiV]; split_ifs <;> rfl)

theorem xiV_modEq_yv (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : TemplateTower ι κ φ s) :
    xiV ρ u i z l ≡ yv (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [xiV, yv]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem yv_eq_of_mem_stageTowers (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : TemplateTower ι κ φ s) (hl : l ∈ (StageTowers κ j : Finset (TemplateTower ι κ φ s))) :
    yv (s := s) (k := k) n z ρ u (.inr (.inl j)) l = yv (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [StageTowers] at hl; simp [yv, hl, hl.trans h])

theorem yv_eq_of_mem_relationTowers (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : TemplateTower ι κ φ s) (hl : l ∈ (RelationTowers κ : Finset (TemplateTower ι κ φ s))) :
    yv (s := s) (k := k) n z ρ u (.inl ()) l = yv (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [RelationTowers] at hl <;> rfl

theorem cong_pts (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ} (hy : Cong p n y' (yv (s := s) (k := k) n z ρ u))
    {v w : TemplatePoint ι s (bT ι n s k)} {l : TemplateTower ι κ φ s}
    (h : yv (s := s) (k := k) n z ρ u v l = yv (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ templateDepth ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (templateDepth_le_of_pos₂ hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem wordSpace_relationTowerWord_le₂ (h1f : C1f) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ}
    (hy : Cong p n y' (yv (s := s) (k := k) n z ρ u)) (i : Fin s) :
    WordSpace₂ p (templateDepth ι κ φ n s) N y' (RelationTowerWord (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      WordSpace₂ p (templateDepth ι κ φ n s) N y' (TruePointWord (ι := ι) (φ := φ) (k := k) κ n i) :=
  wordSpace_atom_le₂ h1f (relationTowers_subset_stageTowers₄ i) (fun l hl => cong_pts hn hy (yv_eq_of_mem_relationTowers z ρ u i l hl))

theorem wordSpace_le_of_congruent (h1f : C1f) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ}
    (hy : Cong p n y' (yv (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    WordSpace₂ p (templateDepth ι κ φ n s) N y' (TruePointWord (ι := ι) (φ := φ) (k := k) κ n j) ≤
      WordSpace₂ p (templateDepth ι κ φ n s) N y' (TruePointWord (ι := ι) (φ := φ) (k := k) κ n i) :=
  wordSpace_atom_le₂ h1f (stageTowers_mono₄ h) (fun l hl => cong_pts hn hy (yv_eq_of_mem_stageTowers z ρ u h l hl))

theorem wordSpace_gridLetter_le (h1f : C1f) (h2 : C2) (hL : Large ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : Size.sz k < p) {N : ℝ} (hN : (Size.sz k : ℝ) ≤ N)
    {y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ} (hy : Cong p n y' (yv (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    WordSpace₂ p (templateDepth ι κ φ n s) N y' (Gam (ι := ι) (φ := φ) (k := k) κ n i) ≤
      WordSpace₂ p (templateDepth ι κ φ n s) N y' (TruePointWord (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by have := Size.big k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hgrid : Size.grid (Fintype.card ι) n (gM k s) < p := lt_trans hL.grid hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((gM k s : ℕ) : ℝ) * (thC k s * N) := by
    have h0 : (k : ℝ) / thC k s ≤ gM k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  have hdeg : ∀ l, (xiC (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [xiC, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [xiC]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [xiC]
  intro q hq
  change (q : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) ∈ indGt (templateDepth ι κ φ n s) (JetTheory.Kb p)
    (auxiliaryPoint p (JetTheory.Kb p) (y' (.inr (.inl i)))) (towerIndicator (StageTowers κ i)) (thC k s * N)
  have hQ : (q : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) ∈ weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) 1 N :=
    mem_dLe.2 fun a ha => (mem_dLt.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ Size.grid (Fintype.card ι) n (gM k s)) →
      (q : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) ∈ indGt (templateDepth ι κ φ n s) (JetTheory.Kb p)
        (auxiliaryPoint p (JetTheory.Kb p) fun l => eval ω (xiC (Fintype.equivFin ι) ρ u i l)) (towerIndicator (StageTowers κ i))
        (thC k s * N + thC k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (side ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (bT ι n s k + 1) := toLarge g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hω' : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have hev : ∀ l, eval ω (xiC (Fintype.equivFin ι) ρ u i l) =
        yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [templateValue_at_grid_point, hω']
      exact eval_xiC_eq_xiV (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold Gam at hq
    have hmem := wordSpace_sups_le₂ (p := p) (dep := templateDepth ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) ∈ indGt (templateDepth ι κ φ n s) (JetTheory.Kb p)
      (auxiliaryPoint p (JetTheory.Kb p) (y' (.inr (.inr (i, g))))) (towerIndicator (StageTowers κ i)) (2 * thC k s * N) at hmem
    have h3 := h1f p (templateDepth ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (xiC (Fintype.equivFin ι) ρ u i l)) (StageTowers κ i) (StageTowers κ i) (2 * thC k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (xiC (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ templateDepth ι κ φ n s l]
        rw [hev]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (templateDepth_le_of_pos₂ hn l))) subset_rfl hmem
    rwa [show 2 * thC k s * N = thC k s * N + thC k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (gM k s) p hgrid (JetTheory.Kb p) (TemplateTower ι κ φ s) (templateDepth ι κ φ n s)
    (xiC (Fintype.equivFin ι) ρ u i) k (StageTowers κ i) N (thC k s * N) (thC k s * N) q (templateDepth_le_of_pos₂ hn) hdeg
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (templateDepth ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (xiC (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (StageTowers κ i) (StageTowers κ i) (thC k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (xiC (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ templateDepth ι κ φ n s l]
  rw [eval_xiC_eq_xiV]
  exact ((xiV_modEq_yv (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (templateDepth_le_of_pos₂ hn l))

end main

section consts

def aR (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eC k)
def eR (k s : ℕ) : ℝ := 1 / ((Size.sz k : ℝ) * (cC k s 1 * eC k))

private theorem stageConstant_pos {k : ℕ} (hk : 1 ≤ k) : 0 < eC k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eC
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0 2))

theorem eC_div_sq_le_one {k : ℕ} (hk : 1 ≤ k) : eC k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
  rw [div_le_one (by linarith)]
  unfold eC
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem cC_pos {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < cC k s j := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold cC
  rw [if_neg hj]
  apply mul_pos
  · unfold qC
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0))
  · exact pow_pos (div_pos (stageConstant_pos hk) (pow_pos hk0 2)) _

theorem cC_mono {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : cC k s 1 ≤ cC k s j := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold cC
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold qC; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (stageConstant_pos hk).le (sq_nonneg _)) (eC_div_sq_le_one hk) (by omega)

end consts

theorem c10 : GridRulesAtCongruentValuation := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN hN3 hy hdp
    hgap hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := stageConstant_pos hk
  have hc1 : 0 < cC k s 1 := cC_pos hk one_ne_zero
  have hR0 : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by have := Size.big k; omega)
  have hA : 0 ≤ aR k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ eR k s := (one_div_pos.2 (mul_pos hR0 (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n ⟨j, h⟩) (Kw κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (Kw κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact relDim_words_nonneg h1 _ _
    · exact le_rfl
  have hSY : ∀ i : Fin s, dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (RelationTowerWord κ n) = 0 :=
    fun i => relDim_words_eq_zero_of_le h1 (wordSpace_relationTowerWord_le₂ h1f hn hy i)
  have hSS : ∀ i j : Fin s, j ≤ i → dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (TruePointWord κ n j) = 0 :=
    fun i j h => relDim_words_eq_zero_of_le h1 (wordSpace_le_of_congruent h1f hn hy h)
  have hSG : ∀ i : Fin s, dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (Gam κ n i) = 0 :=
    fun i => relDim_words_eq_zero_of_le h1 (wordSpace_gridLetter_le h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (prefixMeetWord κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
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
      rw [prefixMeetWord, dif_pos hjs, Finset.sum_range_succ]
      refine (relDim_words_inf_le h1 _ _ _).trans ?_
      have h2' := relDim_words_triangle (p := p) (dep := templateDepth ι κ φ n s) (N := N) (y := y') h1 (TruePointWord κ n i)
        (TruePointWord κ n ⟨j, hjs⟩) (Kw κ n x ⟨j, hjs⟩)
      rw [hSS i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstep : ∀ i : Fin s, r i ≤ aR k * ∑ j ∈ Finset.range i, r j + eR k s := by
    intro i
    rw [hrj i]
    have hSm0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (relDim_words_inf_le h1 _ _ _).trans ?_
      rw [hSY i, add_zero]
      refine (relDim_words_inf_le h1 _ _ _).trans ?_
      rw [hSG i, add_zero]
      exact hpre i i le_rfl
    have hD0 := relDim_words_nonneg (p := p) (dep := templateDepth ι κ φ n s) (N := N) (y := y') h1 (TruePointWord κ n i)
      (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n)
    have hX0 := relDim_words_nonneg (p := p) (dep := templateDepth ι κ φ n s) (N := N) (y := y') h1 (TruePointWord κ n i) (Kw κ n x i)
    have hmem : ruleAt κ n x i (prefixMeetWord κ n x i) ∈ (gridTemplate ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((ruleAt κ n x i (prefixMeetWord κ n x i)).pl.map fun f =>
        dp (ruleAt κ n x i (prefixMeetWord κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f) := by
      simp only [ruleAt, List.map_map, Function.comp_def, hdp]
      exact sum_univ_filter _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) - cutLetterExponent k s (i + 1) (stageExponent₂ x i)) *
          dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (Kw κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) *
          dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n) + 1 / (Size.sz k : ℝ) := by
      have h := rule_le (dep := templateDepth ι κ φ n s) (N := N) (y := y') (o := (.inl () : TemplatePoint ι s (bT ι n s k)))
        (dp := dp) (R := (Size.sz k : ℝ))
        (D := dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨f0, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨f0, -, rfl⟩ := List.mem_map.1 hf
          exact relDim_words_eq_zero_of_le h1 (wordSpace_atom_le₂ h1f (Finset.singleton_subset_iff.2 (place_mem_stageTowers₄ i i f0))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have hgap2 := hgap.2.1 i
    have hgap3 := hgap.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * placeExponent k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (hgap.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : cC k s 1 ≤ cC k s (i + 1) := cC_mono hk (by omega)
    have hcpos : 0 < cC k s (i + 1) := cC_pos hk (by omega)
    have he' : eC k ≠ 0 := he.ne'
    have hc1' : cC k s 1 ≠ 0 := hc1.ne'
    have hR' : (Size.sz k : ℝ) ≠ 0 := hR0.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)
    set X := dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (Kw κ n x i)
    set D := dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (prefixMeetWord κ n x i ⊓ Gam κ n i ⊓ RelationTowerWord κ n)
    set Sm := ∑ j ∈ Finset.range i, r j
    set c := cC k s (i + 1)
    have h3 : c * eC k * X ≤ c * (k : ℝ) ^ 2 / 3 * Sm + 1 / (Size.sz k : ℝ) := by
      have h4 : c * eC k * X ≤ (S0 - cutLetterExponent k s (i + 1) (stageExponent₂ x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hX0
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * Sm := mul_le_mul hgap3 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * eC k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eC k * (aR k * Sm + eR k s) = c * (k : ℝ) ^ 2 / 3 * Sm + c / ((Size.sz k : ℝ) * cC k s 1) := by
      unfold aR eR
      field_simp
    have e2 : 1 / (Size.sz k : ℝ) ≤ c / ((Size.sz k : ℝ) * cC k s 1) := by
      rw [div_le_div_iff₀ hR0 (mul_pos hR0 hc1)]
      nlinarith
    rw [e1]
    linarith
  have hgeo : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + eR k s ≤ (aR k + 2) ^ j * eR k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ aR k * ∑ j' ∈ Finset.range j, r j' + eR k s := hstep ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ aR k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstep i
  have h6 := hgeo i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ aR k + 2)
  have hrB : rB k s i / (Size.sz k : ℝ) = (aR k + 2) ^ ((i : ℕ) + 1) * eR k s := by
    unfold rB aR eR
    rw [mul_one_div, div_div]
    ring
  rw [hrB, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end AbcNumberFields.BlockC.Gridded
