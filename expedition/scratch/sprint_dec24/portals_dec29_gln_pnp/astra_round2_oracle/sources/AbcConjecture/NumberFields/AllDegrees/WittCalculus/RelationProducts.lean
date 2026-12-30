import AbcConjecture.NumberFields.AllDegrees.WittCalculus.LocalAlgebraStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial BlockC
open AbcFoundations.WittJets (LatticeWord)

namespace RelStage

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem deg_add_weights (ω₁ ω₂ : ι → ℝ) (a : Mon dep) :
    deg p (fun l => ω₁ l + ω₂ l) a = deg p ω₁ a + deg p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb => rw [deg_add, deg_add, deg_add, ha, hb]; ring
  | single v c => simp only [deg, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem deg_eq_weight [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mon dep) :
    deg p (towerIndicator T) a = (Finsupp.weight (wtN p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := weight_natWeight_mul_eq_deg (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem ev_monomial_mem {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetsTheory.Fil S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : Var dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : Var dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : Mon dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittJetsTheory.Fil.aeval_eq Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_filLe_neg_zero {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittJetsTheory.filLe K fun v => -(w v : ℤ)).F 0 := WittJetsTheory.mem_filLe.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem weight_neg_cast (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittJetsTheory.weight_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem weight_mul_cast (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittJetsTheory.weight_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : WittJetsTheory.Fil S} {m : ℕ}

theorem wittWeight_eval_of_coeff_weight_zero (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittJetsTheory.ComponentsInFiltration Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittJetsTheory.ComponentsInFiltration Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : WittJetsTheory.ComponentsInFiltration Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
  have hprod : ∀ t : Finset σ, WittJetsTheory.ComponentsInFiltration Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using WittJetsTheory.ComponentsInFiltration.one
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq (by push_cast; ring)
  refine ((hf _).mul (hprod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem wittWeight_eval_sub_eval (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittJetsTheory.ComponentsInFiltration Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, WittJetsTheory.ComponentsInFiltration Φ 0 m (c i))
    (hu : ∀ i, WittJetsTheory.ComponentsInFiltration Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    WittJetsTheory.ComponentsInFiltration Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, WittJetsTheory.ComponentsInFiltration Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using WittJetsTheory.ComponentsInFiltration.zero
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have hcP : WittJetsTheory.ComponentsInFiltration Φ 0 m (eval₂ f c P) := by
      simpa using wittWeight_eval_of_coeff_weight_zero hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).of_eq (add_zero γ)).add ((hcP.mul (hu i)).of_eq (zero_add γ))
end subst

section template
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def splitDep (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem towerDepth_unit_le (hn : 0 < n) (l : TemplateTower ι κ Unit s) : templateDepth ι κ Unit n s l ≤ n := by
  unfold templateDepth; split <;> omega

variable (s) in
def splitPt (ρ : κ → MvPolynomial ι (Witt p)) : Pt p (Bool × κ) (O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) :=
  fun bc =>
  if bc.1 then eval₂ (WittVector.map C) (fun m => uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inl m)) (ρ bc.2) -
      uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inr (.inl bc.2))
  else uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inr (.inl bc.2))

theorem universalPoint_degreeWeight_one {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (degFil p dep (JetTheory.Kb p) n Finset.univ) 1 m (uni p dep (JetTheory.Kb p) l) := by
  have h := uni_isobaric_degFil (p := p) (K := JetTheory.Kb p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem map_C_degreeWeight_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : Witt p) :
    WittJetsTheory.ComponentsInFiltration (degFil p dep (JetTheory.Kb p) n Finset.univ) 0 m
      (WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetsTheory.C_mem_filLe _ _

theorem splitPt_deg {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (Witt p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (bc : Bool × κ) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ Unit n s) (JetTheory.Kb p) n Finset.univ) (k : ℤ) m (splitPt s p ρ bc) := by
  have hm : Monotone (degFil p (templateDepth ι κ Unit n s) (JetTheory.Kb p) n Finset.univ).F := WittJetsTheory.filLe_mono _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (universalPoint_degreeWeight_one (τ := TemplateTower ι κ Unit s) (dep := templateDepth ι κ Unit n s) p (.inr (.inl bc.2)) rfl m).mono hm hk'
  unfold splitPt
  split_ifs
  · have hr := wittWeight_eval_of_coeff_weight_zero hm _ (map_C_degreeWeight_zero p m) zero_le_one
      (fun l => universalPoint_degreeWeight_one (τ := TemplateTower ι κ Unit s) (dep := templateDepth ι κ Unit n s) p (.inl l) rfl m) (hρ bc.2)
    rw [sub_eq_add_neg]
    exact (hr.of_eq (by ring)).add hy.neg
  · exact hy
end template

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def relSide : Finset (Bool × κ) := Finset.univ.filter fun bc => bc.1 = false
variable (κ) in
def errSide : Finset (Bool × κ) := Finset.univ.filter fun bc => bc.1 = true

theorem uni_coeff_lt {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (uni p dep (JetTheory.Kb p) l).coeff j = X (⟨(l, j), hj⟩ : Var dep) := by
  simp only [uni, WittVector.coeff_mk]; exact dite_eq_left hj

theorem uni_coeff_ge {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (uni p dep (JetTheory.Kb p) l).coeff j = 0 := by
  simp only [uni, WittVector.coeff_mk]; exact dite_eq_right hj

theorem universalPoint_orderWeight_neg_one {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe (JetTheory.Kb p) fun v : Var dep => -(wtN p n Finset.univ v : ℤ)) (-1) m
      (uni p dep (JetTheory.Kb p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [uni_coeff_lt p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(wtN p n Finset.univ (⟨(l, j), hj⟩ : Var dep) : ℤ) := by
      simp [wtN, hl]
    rw [hw]; exact WittJetsTheory.X_mem_filLe _ _
  · rw [uni_coeff_ge p l hj]; exact zero_mem _

theorem splitPt_zero (ρ : κ → MvPolynomial ι (Witt p)) (v : Var (splitDep κ n)) :
    (splitPt s p ρ v.1.1).coeff v.1.2 ∈
      (WittJetsTheory.filLe (JetTheory.Kb p) fun w : Var (templateDepth ι κ Unit n s) =>
        -(wtN p n (RelationTowers (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(wtN p n (relSide κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < templateDepth ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (splitPt s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : Var (templateDepth ι κ Unit n s)) :=
      uni_coeff_lt p (dep := templateDepth ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ relSide κ := by simp [relSide]
    have h2 : (.inr (.inl c) : TemplateTower ι κ Unit s) ∈ RelationTowers (ι := ι) (φ := Unit) (s := s) κ := by simp [RelationTowers]
    have hw : (wtN p n (relSide κ) (⟨((false, c), j), hj⟩ : Var (splitDep κ n)) : ℤ) =
        wtN p n (RelationTowers (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : Var (templateDepth ι κ Unit n s)) := by
      simp only [wtN]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact WittJetsTheory.X_mem_filLe _ _
  · have hw : (wtN p n (relSide κ) (⟨((true, c), j), hj⟩ : Var (splitDep κ n)) : ℤ) = 0 := by
      simp [wtN, relSide]
    rw [hw]; exact mem_filLe_neg_zero _ _

theorem indFil_mono {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (JetTheory.Kb p)) : Monotone (indFil dep (JetTheory.Kb p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittJetsTheory.filLe_mono _ h (AddSubgroup.mem_comap.1 hP))

theorem indFil_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (JetTheory.Kb p)) (P : O (JetTheory.Kb p) dep) : P ∈ (indFil dep (JetTheory.Kb p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_filLe_neg_zero _ _)

theorem indexWeight_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (JetTheory.Kb p)) (m : ℕ) (w : WittVector p (O (JetTheory.Kb p) dep)) :
    WittJetsTheory.ComponentsInFiltration (indFil dep (JetTheory.Kb p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact indFil_zero p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem pointVal_of_depth {k : ℕ} (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι)
    (v : TemplatePoint ι s (bT ι n s k)) (l : TemplateTower ι κ Unit s) (hl : templateDepth ι κ Unit n s l = n) :
    pointVal (s := s) (k := k) n z ρ pl v l = pointBase (s := s) (k := k) n z ρ pl v l := by
  simp only [pointVal, Pt.frob, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
theorem splitPt_grid {k : ℕ} (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (bT ι n s k + 1)) (v : Var (splitDep κ n)) :
    (splitPt s p ρ v.1.1).coeff v.1.2 ∈
      (indFil (templateDepth ι κ Unit n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := Unit) κ i)
        (pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(wtN p n (errSide κ) v : ℤ)) := by
  set y := pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have hmI := indFil_mono p (n := n) (dep := templateDepth ι κ Unit n s) (StageTowers (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (wtN p n (errSide κ) (⟨((false, c), j), hj⟩ : Var (splitDep κ n)) : ℤ) = 0 := by
      simp [wtN, errSide]
    rw [hw]; exact indFil_zero p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : TemplateTower ι κ Unit s, l ∈ StageTowers (ι := ι) (φ := Unit) κ i → templateDepth ι κ Unit n s l = n →
        WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ Unit n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) l -
            Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) y l) := fun l hl hd => by
      have h := uni_sub_isobaric_indFil (p := p) (K := JetTheory.Kb p) (dep := templateDepth ι κ Unit n s) (n := n)
        (StageTowers (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) y (.inl m)) (ρ c) =
        Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [Pt.map, hy, pointVal_of_depth z ρ pl _ (.inl _) rfl,
        pointVal_of_depth z ρ pl _ (.inr (.inl c)) rfl, pointBase, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := wittWeight_eval_sub_eval hmI (WittVector.map C) (fun _ => indexWeight_zero p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) y (.inl m))
      (u := fun m => uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inl m))
      (fun m => indexWeight_zero p _ y _ _)
      (fun m => hU (.inl m) (by simp [StageTowers]) rfl) (ρ c)
    have hE : WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ Unit n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (splitPt s p ρ (true, c)) := by
      have e : splitPt s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m => uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inr (.inl c)) -
            Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inl m)) (ρ c) -
          uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [StageTowers]) rfl).neg
    have hw : (-(wtN p n (errSide κ) (⟨((true, c), j), hj⟩ : Var (splitDep κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [wtN, errSide, splitDep]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section GammaFacts
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def splitSum : Pt p κ (O (JetTheory.Kb p) (splitDep κ n)) := fun c =>
  uni p (splitDep κ n) (JetTheory.Kb p) (false, c) + uni p (splitDep κ n) (JetTheory.Kb p) (true, c)

theorem splitSum_isobaric (B : Mon (fun _ : κ => n)) (a : Mon (splitDep κ n))
    (ha : a ∈ (ev (JetTheory.Kb p) (fun _ : κ => n) (splitSum κ n p) (monomial B 1)).support) :
    Finsupp.weight (wtN p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (wtN p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : Var (splitDep κ n) → ℤ) (c : JetTheory.Kb p),
      algebraMap (JetTheory.Kb p) (O (JetTheory.Kb p) (splitDep κ n)) c ∈ (WittJetsTheory.filLe (JetTheory.Kb p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c
  apply le_antisymm
  · have hV : ∀ c m, WittJetsTheory.ComponentsInFiltration (degFil p (splitDep κ n) (JetTheory.Kb p) n Finset.univ) 1 m (splitSum κ n p c) :=
      fun c m => (universalPoint_degreeWeight_one p (τ := Bool × κ) (dep := splitDep κ n) (false, c) rfl m).add
        (universalPoint_degreeWeight_one p (τ := Bool × κ) (dep := splitDep κ n) (true, c) rfl m)
    have h := ev_monomial_mem (degFil p (splitDep κ n) (JetTheory.Kb p) n Finset.univ) (hK _)
      (fun v : Var (fun _ : κ => n) => (wtN p n Finset.univ v : ℤ)) (splitSum κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (wtN p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [wtN]
        rw [e]; exact h1) B
    have h2 := WittJetsTheory.mem_filLe.1 h a ha
    rw [WittJetsTheory.weight_cast, WittJetsTheory.weight_cast] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe (JetTheory.Kb p) fun v : Var (splitDep κ n) =>
        -(wtN p n Finset.univ v : ℤ)) (-1) m (splitSum κ n p c) :=
      fun c m => (universalPoint_orderWeight_neg_one p (τ := Bool × κ) (dep := splitDep κ n) (false, c) rfl m).add
        (universalPoint_orderWeight_neg_one p (τ := Bool × κ) (dep := splitDep κ n) (true, c) rfl m)
    have h := ev_monomial_mem (WittJetsTheory.filLe (JetTheory.Kb p) fun v : Var (splitDep κ n) => -(wtN p n Finset.univ v : ℤ))
      (hK _) (fun v : Var (fun _ : κ => n) => -(wtN p n Finset.univ v : ℤ)) (splitSum κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(wtN p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [wtN]
        rw [e]; exact h1) B
    have h2 := WittJetsTheory.mem_filLe.1 h a ha
    rw [weight_neg_cast, weight_neg_cast] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem ev_splitPt_sum (ρ : κ → MvPolynomial ι (Witt p)) (B : Mon (fun _ : κ => n)) :
    ev (JetTheory.Kb p) (splitDep κ n) (splitPt s p ρ)
        (ev (JetTheory.Kb p) (fun _ : κ => n) (splitSum κ n p) (monomial B 1)) =
      emb (κ := κ) (φ := Unit) (s := s) p n (ev (JetTheory.Kb p) (fun _ : κ => n) (relPt p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : O (JetTheory.Kb p) (splitDep κ n) →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s) :=
    (ev (JetTheory.Kb p) (splitDep κ n) (splitPt (n := n) s p ρ) :
      O (JetTheory.Kb p) (splitDep κ n) →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s))
  let ε : O (JetTheory.Kb p) (fun _ : ι => n) →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s) :=
    (emb (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      O (JetTheory.Kb p) (fun _ : ι => n) →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (uni p (splitDep κ n) (JetTheory.Kb p) (b, c))) =
      WittVector.truncate n (splitPt s p ρ (b, c)) := fun b =>
    truncate_map_uni (p := p) (K := JetTheory.Kb p) (dep := splitDep κ n) (splitPt (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (uni p (fun _ : ι => n) (JetTheory.Kb p) m) =
      uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [uni_coeff_lt p (dep := fun _ : ι => n) m hjm,
        uni_coeff_lt p (dep := templateDepth ι κ Unit n s) (.inl m) (show j < templateDepth ι κ Unit n s (.inl m) from hjm)]
      show rename (mainTowerVarEmbedding (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : Var (fun _ : ι => n)) : O (JetTheory.Kb p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [uni_coeff_ge p (dep := fun _ : ι => n) m hjm,
        uni_coeff_ge p (dep := templateDepth ι κ Unit n s) (.inl m) (show ¬ j < templateDepth ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (emb (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have htr : WittVector.truncate n (WittVector.map σ (splitSum κ n p c)) =
      WittVector.truncate n (WittVector.map ε (relPt p n ρ c)) := by
    rw [relPt, hom_eval₂, hC, funext hε, splitSum, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inl m)) (ρ c) -
        uni p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htr
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end GammaFacts

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem splitPt_monomial_dLe (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (Witt p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : Mon (splitDep κ n)) :
    ev (JetTheory.Kb p) (splitDep κ n) (splitPt (n := n) s p ρ) (monomial a 1) ∈
      weightedDegreeLE p (templateDepth ι κ Unit n s) (JetTheory.Kb p) 1 (k * deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a) := by
  have h := ev_monomial_mem (K := JetTheory.Kb p) (dep := splitDep κ n)
    (degFil p (templateDepth ι κ Unit n s) (JetTheory.Kb p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c)
    (fun v : Var (splitDep κ n) => (k : ℤ) * (wtN p n Finset.univ v : ℤ)) (splitPt (n := n) s p ρ) (fun v => by
      have h1 := (splitPt_deg (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (wtN p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [wtN, splitDep]
      rw [e]; exact h1) a
  rw [weight_mul_cast] at h
  refine mem_dLe.2 fun b hb => ?_
  have h2 := WittJetsTheory.mem_filLe.1 h b hb
  rw [WittJetsTheory.weight_cast] at h2
  have h3 : (Finsupp.weight (wtN p n (Finset.univ : Finset (TemplateTower ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (wtN p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : deg p (1 : TemplateTower ι κ Unit s → ℝ) b = deg p (towerIndicator (Finset.univ : Finset (TemplateTower ι κ Unit s))) b := by
    congr 1; funext l; simp [towerIndicator]
  rw [e1, deg_eq_weight (p := p) (dep := templateDepth ι κ Unit n s) (n := n) (towerDepth_unit_le hn) Finset.univ b,
    deg_eq_weight (p := p) (dep := splitDep κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (wtN p n (Finset.univ : Finset (TemplateTower ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (wtN p n (Finset.univ : Finset (TemplateTower ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (wtN p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem splitPt_monomial_zero (hn : 0 < n) (ρ : κ → MvPolynomial ι (Witt p)) (a : Mon (splitDep κ n)) :
    ev (JetTheory.Kb p) (splitDep κ n) (splitPt (n := n) s p ρ) (monomial a 1) ∈
      weightedDegreeGE p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (towerIndicator (RelationTowers (ι := ι) (φ := Unit) (s := s) κ))
        (deg p (towerIndicator (relSide κ)) a) := by
  have h := ev_monomial_mem (K := JetTheory.Kb p) (dep := splitDep κ n)
    (WittJetsTheory.filLe (JetTheory.Kb p) fun w : Var (templateDepth ι κ Unit n s) =>
      -(wtN p n (RelationTowers (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c)
    (fun v : Var (splitDep κ n) => -(wtN p n (relSide κ) v : ℤ)) (splitPt (n := n) s p ρ) (splitPt_zero p ρ) a
  rw [weight_neg_cast] at h
  refine mem_dGe.2 fun b hb => ?_
  have h2 := WittJetsTheory.mem_filLe.1 h b hb
  rw [weight_neg_cast] at h2
  have h3 : (Finsupp.weight (wtN p n (relSide κ)) a : ℝ) ≤
      (Finsupp.weight (wtN p n (RelationTowers (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [deg_eq_weight (p := p) (dep := templateDepth ι κ Unit n s) (n := n) (towerDepth_unit_le hn) _ b,
    deg_eq_weight (p := p) (dep := splitDep κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (wtN p n (relSide κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (wtN p n (relSide κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem splitPt_monomial_grid (hn : 0 < n) {k : ℕ} (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (bT ι n s k + 1)) (a : Mon (splitDep κ n)) :
    tr (templateDepth ι κ Unit n s) (JetTheory.Kb p) (pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
        (ev (JetTheory.Kb p) (splitDep κ n) (splitPt (n := n) s p ρ) (monomial a 1)) ∈
      weightedDegreeGE p (templateDepth ι κ Unit n s) (JetTheory.Kb p) (towerIndicator (StageTowers (ι := ι) (φ := Unit) κ i))
        (deg p (towerIndicator (errSide κ)) a) := by
  have h := ev_monomial_mem (K := JetTheory.Kb p) (dep := splitDep κ n)
    (indFil (templateDepth ι κ Unit n s) (JetTheory.Kb p) n (StageTowers (ι := ι) (φ := Unit) κ i)
      (pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => indFil_zero p _ _ _) (fun v : Var (splitDep κ n) => -(wtN p n (errSide κ) v : ℤ))
    (splitPt (n := n) s p ρ) (splitPt_grid z ρ pl i g) a
  rw [weight_neg_cast] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine mem_dGe.2 fun b hb => ?_
  have h2 := WittJetsTheory.mem_filLe.1 h' b hb
  rw [weight_neg_cast] at h2
  have h3 : (Finsupp.weight (wtN p n (errSide κ)) a : ℝ) ≤
      (Finsupp.weight (wtN p n (StageTowers (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [deg_eq_weight (p := p) (dep := templateDepth ι κ Unit n s) (n := n) (towerDepth_unit_le hn) _ b,
    deg_eq_weight (p := p) (dep := splitDep κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (wtN p n (errSide κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (wtN p n (errSide κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem mem_aWord_sups {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → Witt p) (x₀ : LatticeWord (Letter τ V)) (l : List (LatticeWord (Letter τ V)))
    {q : PolynomialsDegreeLT p dep (JetTheory.Kb p) N} (h₀ : q ∈ aWord p dep N y x₀) (h : ∀ x ∈ l, q ∈ aWord p dep N y x) :
    q ∈ aWord p dep N y (LatticeWord.sups x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ aWord p dep N y x ⊓ aWord p dep N y (LatticeWord.sups x₀ l)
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

end RelStage

open RelStage in
theorem relStage : RelStage := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (TemplateTower ι κ Unit s)) l, 0 ≤ towerIndicator T l := fun T l => by unfold towerIndicator; split_ifs <;> norm_num
  rw [← ev_splitPt_sum (s := s) p ρ B, sum_split _ _ A (fun a => thC k s * N < deg p (towerIndicator (relSide κ)) a)]
  set G := ev (JetTheory.Kb p) (fun _ : κ => n) (splitSum κ n p) (monomial B 1) with hG
  set σ := ev (JetTheory.Kb p) (splitDep κ n) (splitPt (n := n) s p ρ) with hσ
  set y := pointVal (s := s) (k := k) n z ρ pl with hy
  have hdeg : ∀ a ∈ G.support, deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a = deg p 1 B := fun a ha => by
    have e1 : deg p (1 : κ → ℝ) B = deg p (towerIndicator (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [towerIndicator]
    rw [e1, deg_eq_weight (p := p) (dep := splitDep κ n) (n := n) (fun _ => le_rfl) _ a,
      deg_eq_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, splitSum_isobaric p B a ha]
  have hOT : ∀ S : Finset (Mon (splitDep κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ PolynomialsDegreeLT p (templateDepth ι κ Unit n s) (JetTheory.Kb p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := splitPt_monomial_dLe (s := s) p hn hk ρ hρ a
      rw [hdeg a (hS ha)] at h1
      have h2 := dLe_mul (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_dLt.2 fun b hb => (mem_dLe.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => thC k s * N < deg p (towerIndicator (relSide κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p) (y (.inl ()))
          (towerIndicator (RelationTowers (ι := ι) (φ := Unit) (s := s) κ)) (thC k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, indGt_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2 := (Finset.mem_filter.1 ha).2
    have h1 := splitPt_monomial_zero (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightedDegreeGT p (templateDepth ι κ Unit n s) (JetTheory.Kb p)
        (towerIndicator (RelationTowers (ι := ι) (φ := Unit) (s := s) κ)) (thC k s * N) :=
      mem_dGt.2 fun b hb => ha2.trans_le (mem_dGe.1 h1 b hb)
    have h3 := dGt_mul_dGe h2 (mem_dGe.2 fun b _ => deg_nonneg (hω _) b : A ∈ weightedDegreeGE p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hgrid : ∀ g : ι → Fin (bT ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ thC k s * N < deg p (towerIndicator (relSide κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p) (y (.inr (.inr (i, g))))
          (towerIndicator (StageTowers (ι := ι) (φ := Unit) κ i)) (2 * thC k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    have hsplit : deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a =
        deg p (towerIndicator (relSide κ)) a + deg p (towerIndicator (errSide κ)) a := by
      rw [← deg_add_weights]; congr 1; funext bc
      rcases bc with ⟨b, c⟩; cases b <;> simp [towerIndicator, relSide, errSide]
    have hE : 2 * thC k s * N < deg p (towerIndicator (errSide κ)) a := by
      have := hdeg a ha1; push Not at ha2; linarith
    have h1 := splitPt_monomial_grid (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p) (y (.inr (.inr (i, g))))
        (towerIndicator (StageTowers (ι := ι) (φ := Unit) κ i)) (2 * thC k s * N) :=
      Submodule.mem_comap.2 (mem_dGt.2 fun b hb => hE.trans_le (mem_dGe.1 h1 b hb))
    have h3 := indGt_mul (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold InWord
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ aWord p (templateDepth ι κ Unit n s) N y (Gam κ n i) ⊔ aWord p (templateDepth ι κ Unit n s) N y (RelationTowerWord κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold Gam
  refine mem_aWord_sups p _ N y _ _ (hgrid _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hgrid g

end AbcNumberFields.DegreeFree.Calc
