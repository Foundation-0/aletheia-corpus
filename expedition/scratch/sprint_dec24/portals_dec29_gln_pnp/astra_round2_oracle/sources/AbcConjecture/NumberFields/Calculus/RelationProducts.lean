import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.Substitution

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace RelationComponentProducts

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem deg_add_w (ω₁ ω₂ : ι → ℝ) (a : Mon dep) :
    deg p (fun l => ω₁ l + ω₂ l) a = deg p ω₁ a + deg p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb => rw [deg_add, deg_add, deg_add, ha, hb]; ring
  | single v c => simp only [deg, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem deg_eq_wt [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mon dep) :
    deg p (towerIndicator T) a = (Finsupp.weight (wtN p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := weight_natWeight_mul_eq_deg (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

theorem ev_mono {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetsTheory.Fil S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : Var dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : Var dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : Mon dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittJetsTheory.Fil.aeval_eq Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_filLe_neg_zero {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittJetsTheory.filLe K fun v => -(w v : ℤ)).F 0 := WittJetsTheory.mem_filLe.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen

section wts
variable {σ : Type}
theorem weight_neg_cast (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittJetsTheory.weight_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem weight_mul_cast (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittJetsTheory.weight_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end wts

section tpl
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def splitDepth (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

variable {p} in
theorem templateDepth_le_self (hn : 0 < n) (l : TemplateTower ι κ φ s) : templateDepth ι κ φ n s l ≤ n := by
  unfold templateDepth; split <;> omega

variable (φ s) in
def ptS (ρ : κ → MvPolynomial ι ℤ) : Pt p (Bool × κ) (O (JetTheory.Kb p) (templateDepth ι κ φ n s)) := fun bc =>
  if bc.1 then aeval (fun m => uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inl m)) (ρ bc.2) -
      uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inr (.inl bc.2))
  else uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inr (.inl bc.2))

theorem universalPoint_isobaric_one {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (degFil p dep (JetTheory.Kb p) n Finset.univ) 1 m (uni p dep (JetTheory.Kb p) l) := by
  have h := uni_isobaric_degFil (p := p) (K := JetTheory.Kb p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem splitPoint_isobaric_degree {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (bc : Bool × κ) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ n s) (JetTheory.Kb p) n Finset.univ) (k : ℤ) m (ptS φ s p ρ bc) := by
  have hm : Monotone (degFil p (templateDepth ι κ φ n s) (JetTheory.Kb p) n Finset.univ).F := WittJetsTheory.filLe_mono _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (universalPoint_isobaric_one (τ := TemplateTower ι κ φ s) (dep := templateDepth ι κ φ n s) p (.inr (.inl bc.2)) rfl m).mono hm hk'
  unfold ptS
  split_ifs
  · have hr := GridSpan.isobaric_aeval_of_totalDegree_le hm zero_le_one
      (fun l => universalPoint_isobaric_one (τ := TemplateTower ι κ φ s) (dep := templateDepth ι κ φ n s) p (.inl l) rfl m) (hρ bc.2)
    rw [sub_eq_add_neg]
    exact (hr.of_eq (by ring)).add hy.neg
  · exact hy
end tpl

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def FalseSide : Finset (Bool × κ) := Finset.univ.filter fun bc => bc.1 = false
variable (κ) in
def TrueSide₂ : Finset (Bool × κ) := Finset.univ.filter fun bc => bc.1 = true

theorem uni_coeff_lt {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (uni p dep (JetTheory.Kb p) l).coeff j = X (⟨(l, j), hj⟩ : Var dep) := by
  simp only [uni, WittVector.coeff_mk]; exact dif_pos hj

theorem uni_coeff_ge {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (uni p dep (JetTheory.Kb p) l).coeff j = 0 := by
  simp only [uni, WittVector.coeff_mk]; exact dif_neg hj

theorem universalPoint_isobaric_neg_one {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe (JetTheory.Kb p) fun v : Var dep => -(wtN p n Finset.univ v : ℤ)) (-1) m
      (uni p dep (JetTheory.Kb p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [uni_coeff_lt p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(wtN p n Finset.univ (⟨(l, j), hj⟩ : Var dep) : ℤ) := by
      simp [wtN, hl]
    rw [hw]; exact WittJetsTheory.X_mem_filLe _ _

  · rw [uni_coeff_ge p l hj]; exact zero_mem _

theorem splitPoint_order_relationTowers (ρ : κ → MvPolynomial ι ℤ) (v : Var (splitDepth κ n)) :
    (ptS φ s p ρ v.1.1).coeff v.1.2 ∈
      (WittJetsTheory.filLe (JetTheory.Kb p) fun w : Var (templateDepth ι κ φ n s) =>
        -(wtN p n (RelationTowers (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(wtN p n (FalseSide κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < templateDepth ι κ φ n s (.inr (.inl c)) := hj
    have hc : (ptS φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : Var (templateDepth ι κ φ n s)) :=
      uni_coeff_lt p (dep := templateDepth ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ FalseSide κ := by simp [FalseSide]
    have h2 : (.inr (.inl c) : TemplateTower ι κ φ s) ∈ RelationTowers (ι := ι) (φ := φ) (s := s) κ := by simp [RelationTowers]
    have hw : (wtN p n (FalseSide κ) (⟨((false, c), j), hj⟩ : Var (splitDepth κ n)) : ℤ) =
        wtN p n (RelationTowers (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : Var (templateDepth ι κ φ n s)) := by
      simp only [wtN]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact WittJetsTheory.X_mem_filLe _ _
  · have hw : (wtN p n (FalseSide κ) (⟨((true, c), j), hj⟩ : Var (splitDepth κ n)) : ℤ) = 0 := by simp [wtN, FalseSide]
    rw [hw]; exact mem_filLe_neg_zero _ _

theorem indFil_mono {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (JetTheory.Kb p)) : Monotone (indFil dep (JetTheory.Kb p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittJetsTheory.filLe_mono _ h (AddSubgroup.mem_comap.1 hP))

theorem indFil_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (JetTheory.Kb p)) (P : O (JetTheory.Kb p) dep) : P ∈ (indFil dep (JetTheory.Kb p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_filLe_neg_zero _ _)

variable {p} in
theorem splitPoint_index_gridPoint (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (bT ι n s k + 1)) (v : Var (splitDepth κ n)) :
    (ptS φ s p ρ v.1.1).coeff v.1.2 ∈
      (indFil (templateDepth ι κ φ n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := φ) κ i)
        (auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(wtN p n (TrueSide₂ κ) v : ℤ)) := by
  set y := auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have hmI := indFil_mono p (n := n) (dep := templateDepth ι κ φ n s) (StageTowers (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (wtN p n (TrueSide₂ κ) (⟨((false, c), j), hj⟩ : Var (splitDepth κ n)) : ℤ) = 0 := by simp [wtN, TrueSide₂]
    rw [hw]; exact indFil_zero p _ _ _
  · have hU : ∀ l : TemplateTower ι κ φ s, l ∈ StageTowers (ι := ι) (φ := φ) κ i → templateDepth ι κ φ n s l = n →
        WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ φ n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) l -
            Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y l) := fun l hl hd => by
      have h := uni_sub_isobaric_indFil (p := p) (K := JetTheory.Kb p) (dep := templateDepth ι κ φ n s) (n := n)
        (StageTowers (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have hmap : ∀ l, Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y l =
        ((yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [Pt.map, hy, auxiliaryPoint]
    have h3 : aeval (fun m => Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y (.inl m)) (ρ c) =
        Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y (.inl m)) =
          auxiliaryPoint p _ (fun m => yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => hmap (.inl m)
      rw [e1, GridSpan.aeval_intPoint, hmap]
      rfl
    have hsub := GridSpan.isobaric_aeval_sub_aeval hmI (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y (.inl m))
      (u := fun m => uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inl m))
      (fun m => by rw [hmap]; exact GridSpan.isobaric_intCast _)
      (fun m => hU (.inl m) (by simp [StageTowers]) rfl) (ρ c)
    have hE : WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ φ n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (ptS φ s p ρ (true, c)) := by
      have e : ptS φ s p ρ (true, c) =
          (aeval (fun m => uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inl m)) (ρ c) -
            aeval (fun m => Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inr (.inl c)) -
            Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inl m)) (ρ c) -
          uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [StageTowers]) rfl).neg
    have hw : (-(wtN p n (TrueSide₂ κ) (⟨((true, c), j), hj⟩ : Var (splitDepth κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [wtN, TrueSide₂, splitDepth]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section GammaFacts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def SplitRelationPoint : Pt p κ (O (JetTheory.Kb p) (splitDepth κ n)) := fun c =>
  uni p (splitDepth κ n) (JetTheory.Kb p) (false, c) + uni p (splitDepth κ n) (JetTheory.Kb p) (true, c)

theorem G_iso (B : Mon (fun _ : κ => n)) (a : Mon (splitDepth κ n))
    (ha : a ∈ (ev (JetTheory.Kb p) (fun _ : κ => n) (SplitRelationPoint κ n p) (monomial B 1)).support) :
    Finsupp.weight (wtN p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (wtN p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : Var (splitDepth κ n) → ℤ) (c : JetTheory.Kb p),
      algebraMap (JetTheory.Kb p) (O (JetTheory.Kb p) (splitDepth κ n)) c ∈ (WittJetsTheory.filLe (JetTheory.Kb p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c
  apply le_antisymm
  · have hV : ∀ c m, WittJetsTheory.ComponentsInFiltration (degFil p (splitDepth κ n) (JetTheory.Kb p) n Finset.univ) 1 m (SplitRelationPoint κ n p c) :=
      fun c m => (universalPoint_isobaric_one p (τ := Bool × κ) (dep := splitDepth κ n) (false, c) rfl m).add
        (universalPoint_isobaric_one p (τ := Bool × κ) (dep := splitDepth κ n) (true, c) rfl m)
    have h := ev_mono (degFil p (splitDepth κ n) (JetTheory.Kb p) n Finset.univ) (hK _)
      (fun v : Var (fun _ : κ => n) => (wtN p n Finset.univ v : ℤ)) (SplitRelationPoint κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (wtN p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [wtN]
        rw [e]; exact h1) B
    have h2 := WittJetsTheory.mem_filLe.1 h a ha
    rw [WittJetsTheory.weight_cast, WittJetsTheory.weight_cast] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe (JetTheory.Kb p) fun v : Var (splitDepth κ n) => -(wtN p n Finset.univ v : ℤ))
        (-1) m (SplitRelationPoint κ n p c) :=
      fun c m => (universalPoint_isobaric_neg_one p (τ := Bool × κ) (dep := splitDepth κ n) (false, c) rfl m).add
        (universalPoint_isobaric_neg_one p (τ := Bool × κ) (dep := splitDepth κ n) (true, c) rfl m)
    have h := ev_mono (WittJetsTheory.filLe (JetTheory.Kb p) fun v : Var (splitDepth κ n) => -(wtN p n Finset.univ v : ℤ)) (hK _)
      (fun v : Var (fun _ : κ => n) => -(wtN p n Finset.univ v : ℤ)) (SplitRelationPoint κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(wtN p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [wtN]
        rw [e]; exact h1) B
    have h2 := WittJetsTheory.mem_filLe.1 h a ha
    rw [weight_neg_cast, weight_neg_cast] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

theorem eval_splitPoint_monomial (ρ : κ → MvPolynomial ι ℤ) (B : Mon (fun _ : κ => n)) :
    ev (JetTheory.Kb p) (splitDepth κ n) (ptS φ s p ρ) (ev (JetTheory.Kb p) (fun _ : κ => n) (SplitRelationPoint κ n p) (monomial B 1)) =
      emb (κ := κ) (φ := φ) (s := s) p n (ev (JetTheory.Kb p) (fun _ : κ => n)
        (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : O (JetTheory.Kb p) (splitDepth κ n) →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s) :=
    (ev (JetTheory.Kb p) (splitDepth κ n) (ptS (n := n) φ s p ρ) : O (JetTheory.Kb p) (splitDepth κ n) →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s))
  let ε : O (JetTheory.Kb p) (fun _ : ι => n) →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s) :=
    (emb (ι := ι) (κ := κ) (φ := φ) (s := s) p n : O (JetTheory.Kb p) (fun _ : ι => n) →+* O (JetTheory.Kb p) (templateDepth ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (uni p (splitDepth κ n) (JetTheory.Kb p) (b, c))) =
      WittVector.truncate n (ptS φ s p ρ (b, c)) := fun b =>
    truncate_map_uni (K := JetTheory.Kb p) (dep := splitDepth κ n) (ptS (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (uni p (fun _ : ι => n) (JetTheory.Kb p) m) =
      uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [uni_coeff_lt p (dep := fun _ : ι => n) m hjm,
        uni_coeff_lt p (dep := templateDepth ι κ φ n s) (.inl m) (show j < templateDepth ι κ φ n s (.inl m) from hjm)]
      show rename (mainTowerVarEmbedding (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : Var (fun _ : ι => n)) : O (JetTheory.Kb p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [uni_coeff_ge p (dep := fun _ : ι => n) m hjm,
        uni_coeff_ge p (dep := templateDepth ι κ φ n s) (.inl m) (show ¬ j < templateDepth ι κ φ n s (.inl m) from hjm), map_zero]
  have htr : WittVector.truncate n (WittVector.map σ (SplitRelationPoint κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c))) := by
    rw [GridSpan.map_aeval_int, funext hε, SplitRelationPoint, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inr (.inl c)) +
      (aeval (fun m => uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inl m)) (ρ c) -
        uni p (templateDepth ι κ φ n s) (JetTheory.Kb p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htr
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end GammaFacts

section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem splitPoint_monomial_mem_weightedDegreeLE (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : Mon (splitDepth κ n)) :
    ev (JetTheory.Kb p) (splitDepth κ n) (ptS (n := n) φ s p ρ) (monomial a 1) ∈
      weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) 1 (k * deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a) := by
  have h := ev_mono (K := JetTheory.Kb p) (dep := splitDepth κ n) (degFil p (templateDepth ι κ φ n s) (JetTheory.Kb p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c)
    (fun v : Var (splitDepth κ n) => (k : ℤ) * (wtN p n Finset.univ v : ℤ)) (ptS (n := n) φ s p ρ) (fun v => by
      have h1 := (splitPoint_isobaric_degree (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (wtN p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [wtN, splitDepth]
      rw [e]; exact h1) a
  rw [weight_mul_cast] at h
  refine mem_dLe.2 fun b hb => ?_
  have h2 := WittJetsTheory.mem_filLe.1 h b hb
  rw [WittJetsTheory.weight_cast] at h2
  have h3 : (Finsupp.weight (wtN p n (Finset.univ : Finset (TemplateTower ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (wtN p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : deg p (1 : TemplateTower ι κ φ s → ℝ) b = deg p (towerIndicator (Finset.univ : Finset (TemplateTower ι κ φ s))) b := by
    congr 1; funext l; simp [towerIndicator]
  rw [e1, deg_eq_wt (p := p) (dep := templateDepth ι κ φ n s) (n := n) (templateDepth_le_self hn) Finset.univ b, deg_eq_wt (p := p) (dep := splitDepth κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (wtN p n (Finset.univ : Finset (TemplateTower ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (wtN p n (Finset.univ : Finset (TemplateTower ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (wtN p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem splitPoint_monomial_order_relationTowers (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : Mon (splitDepth κ n)) :
    ev (JetTheory.Kb p) (splitDepth κ n) (ptS (n := n) φ s p ρ) (monomial a 1) ∈
      weightedDegreeGE p (templateDepth ι κ φ n s) (JetTheory.Kb p) (towerIndicator (RelationTowers (ι := ι) (φ := φ) (s := s) κ)) (deg p (towerIndicator (FalseSide κ)) a) := by
  have h := ev_mono (K := JetTheory.Kb p) (dep := splitDepth κ n) (WittJetsTheory.filLe (JetTheory.Kb p) fun w : Var (templateDepth ι κ φ n s) =>
      -(wtN p n (RelationTowers (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c)
    (fun v : Var (splitDepth κ n) => -(wtN p n (FalseSide κ) v : ℤ)) (ptS (n := n) φ s p ρ) (splitPoint_order_relationTowers p ρ) a
  rw [weight_neg_cast] at h
  refine mem_dGe.2 fun b hb => ?_
  have h2 := WittJetsTheory.mem_filLe.1 h b hb
  rw [weight_neg_cast] at h2
  have h3 : (Finsupp.weight (wtN p n (FalseSide κ)) a : ℝ) ≤
      (Finsupp.weight (wtN p n (RelationTowers (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [deg_eq_wt (p := p) (dep := templateDepth ι κ φ n s) (n := n) (templateDepth_le_self hn) _ b, deg_eq_wt (p := p) (dep := splitDepth κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (wtN p n (FalseSide κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (wtN p n (FalseSide κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem splitPoint_monomial_index_gridPoint (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (bT ι n s k + 1)) (a : Mon (splitDepth κ n)) :
    tr (templateDepth ι κ φ n s) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (ev (JetTheory.Kb p) (splitDepth κ n) (ptS (n := n) φ s p ρ) (monomial a 1)) ∈
      weightedDegreeGE p (templateDepth ι κ φ n s) (JetTheory.Kb p) (towerIndicator (StageTowers (ι := ι) (φ := φ) κ i)) (deg p (towerIndicator (TrueSide₂ κ)) a) := by
  have h := ev_mono (K := JetTheory.Kb p) (dep := splitDepth κ n) (indFil (templateDepth ι κ φ n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := φ) κ i)
      (auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => indFil_zero p _ _ _) (fun v : Var (splitDepth κ n) => -(wtN p n (TrueSide₂ κ) v : ℤ)) (ptS (n := n) φ s p ρ)
    (splitPoint_index_gridPoint hn z ρ u i g) a
  rw [weight_neg_cast] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine mem_dGe.2 fun b hb => ?_
  have h2 := WittJetsTheory.mem_filLe.1 h' b hb
  rw [weight_neg_cast] at h2
  have h3 : (Finsupp.weight (wtN p n (TrueSide₂ κ)) a : ℝ) ≤
      (Finsupp.weight (wtN p n (StageTowers (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [deg_eq_wt (p := p) (dep := templateDepth ι κ φ n s) (n := n) (templateDepth_le_self hn) _ b, deg_eq_wt (p := p) (dep := splitDepth κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (wtN p n (TrueSide₂ κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (wtN p n (TrueSide₂ κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main
open AbcFoundations.WittJets (LatticeWord)

theorem mem_wordSpace_sups₂ {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : LatticeWord (Letter τ V)) (l : List (LatticeWord (Letter τ V)))
    {q : PolynomialsDegreeLT p dep (JetTheory.Kb p) N} (h₀ : q ∈ WordSpace₂ p dep N y x₀) (h : ∀ x ∈ l, q ∈ WordSpace₂ p dep N y x) :
    q ∈ WordSpace₂ p dep N y (LatticeWord.sups x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ WordSpace₂ p dep N y x ⊓ WordSpace₂ p dep N y (LatticeWord.sups x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem sum_split {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end RelationComponentProducts

open RelationComponentProducts in
theorem c9y : C9Y := by
  intro hC1f ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (TemplateTower ι κ φ s)) l, 0 ≤ towerIndicator T l := fun T l => by unfold towerIndicator; split_ifs <;> norm_num
  have hmod : ∀ v l, yv (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ templateDepth ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (templateDepth_le_self hn l))
  rw [← eval_splitPoint_monomial p ρ B, sum_split _ _ A (fun a => thC k s * N < deg p (towerIndicator (FalseSide κ)) a)]
  set G := ev (JetTheory.Kb p) (fun _ : κ => n) (SplitRelationPoint κ n p) (monomial B 1) with hG
  set σ := ev (JetTheory.Kb p) (splitDepth κ n) (ptS (n := n) φ s p ρ) with hσ
  have hdeg : ∀ a ∈ G.support, deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a = deg p 1 B := fun a ha => by
    have e1 : deg p (1 : κ → ℝ) B = deg p (towerIndicator (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [towerIndicator]
    rw [e1, deg_eq_wt (p := p) (dep := splitDepth κ n) (n := n) (fun _ => le_rfl) _ a,
      deg_eq_wt (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, G_iso p B a ha]
  have hOT : ∀ S : Finset (Mon (splitDepth κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := splitPoint_monomial_mem_weightedDegreeLE (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdeg a (hS ha)] at h1
      have h2 := dLe_mul (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_dLt.2 fun b hb => (mem_dLe.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => thC k s * N < deg p (towerIndicator (FalseSide κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      indGt (templateDepth ι κ φ n s) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) (y' (.inl ())))
        (towerIndicator (RelationTowers (ι := ι) (φ := φ) (s := s) κ)) (thC k s * N) := by
    refine hC1f p (templateDepth ι κ φ n s) (yv (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (thC k s * N)
      (fun l _ => hmod _ l) subset_rfl ?_
    have h0 : auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [auxiliaryPoint, yv]
    rw [h0, indGt_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2 := (Finset.mem_filter.1 ha).2
    have h1 := splitPoint_monomial_order_relationTowers (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightedDegreeGT p (templateDepth ι κ φ n s) (JetTheory.Kb p)
        (towerIndicator (RelationTowers (ι := ι) (φ := φ) (s := s) κ)) (thC k s * N) :=
      mem_dGt.2 fun b hb => ha2.trans_le (mem_dGe.1 h1 b hb)
    have h3 := dGt_mul_dGe h2 (mem_dGe.2 fun b _ => deg_nonneg (hω _) b : A ∈ weightedDegreeGE p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hgrid : ∀ g : ι → Fin (bT ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ thC k s * N < deg p (towerIndicator (FalseSide κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        indGt (templateDepth ι κ φ n s) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) (y' (.inr (.inr (i, g)))))
          (towerIndicator (StageTowers (ι := ι) (φ := φ) κ i)) (2 * thC k s * N) := by
    intro g
    refine hC1f p (templateDepth ι κ φ n s) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * thC k s * N) (fun l _ => hmod _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    have hsplit : deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a =
        deg p (towerIndicator (FalseSide κ)) a + deg p (towerIndicator (TrueSide₂ κ)) a := by
      rw [← deg_add_w]; congr 1; funext bc
      rcases bc with ⟨b, c⟩; cases b <;> simp [towerIndicator, FalseSide, TrueSide₂]
    have hE : 2 * thC k s * N < deg p (towerIndicator (TrueSide₂ κ)) a := by
      have := hdeg a ha1; push_neg at ha2; linarith
    have h1 := splitPoint_monomial_index_gridPoint (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ indGt (templateDepth ι κ φ n s) (JetTheory.Kb p)
        (auxiliaryPoint p (JetTheory.Kb p) (yv (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (towerIndicator (StageTowers (ι := ι) (φ := φ) κ i)) (2 * thC k s * N) :=
      Submodule.mem_comap.2 (mem_dGt.2 fun b hb => hE.trans_le (mem_dGe.1 h1 b hb))
    have h3 := indGt_mul (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold MemWordSpace
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ WordSpace₂ p (templateDepth ι κ φ n s) N y' (Gam κ n i) ⊔ WordSpace₂ p (templateDepth ι κ φ n s) N y' (RelationTowerWord κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold Gam
  refine mem_wordSpace_sups₂ p _ N y' _ _ (hgrid _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hgrid g

end AbcNumberFields.BlockC
