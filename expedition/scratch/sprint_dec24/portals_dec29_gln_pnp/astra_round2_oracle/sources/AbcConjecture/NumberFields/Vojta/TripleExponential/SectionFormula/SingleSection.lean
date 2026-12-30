module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
    AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)
open AbcFoundations.JetTheory (Kb)

private theorem one_mem_dLe_zero {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  classical
  rw [mem_dLe]
  intro a ha
  rw [show (1 : O K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, deg, map_zero]

private theorem dLe_mono {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω x) (h : x ≤ y) :
    Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun b hb => (mem_dLe.1 hQ b hb).trans h

private theorem X_mem_dLe {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : Var dep) :
    (X v : O K dep) ∈ weightedDegreeLE p dep K 1 (dv p v) := by
  classical
  rw [mem_dLe]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [deg, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem prod_pow_mem_dLe {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → O K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ weightedDegreeLE p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ weightedDegreeLE p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_dLe_zero (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact dLe_mul (dLe_pow (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem bind₁_mem_dLe {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {dep' : κ → ℕ}
    {K : Type} [CommRing K] (φ : Var dep → O K dep') (hφ : ∀ w, φ w ∈ weightedDegreeLE p dep' K 1 (dv p w))
    {γ : ℝ} {R : O K dep} (hR : R ∈ weightedDegreeLE p dep K 1 γ) : bind₁ φ R ∈ weightedDegreeLE p dep' K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (dLe_mono (prod_pow_mem_dLe _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (mem_dLe.1 hR a ha)
  simp [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem ev_C {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem pow_pred_mul_pow_div_pow_eq_one {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem sum_le_of_totalDegree {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def coord {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : Var fun _ : ι => n := ⟨(i, j), h⟩

section LevelZero
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem X_coord_zero_mem {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (coord i 0 hn) : O K fun _ : ι => n) ∈
      weightedDegreeLE p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : dv p (coord i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [dv, coord]
  rw [← e]
  exact X_mem_dLe _

omit [Fact p.Prime] in
private theorem ev_X_coord_zero {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : Pt p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (coord i 0 hn)) = (z i).coeff 0 := by
  rw [ev_X]
  rfl

private def levelZero {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    O K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (coord l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem ev_levelZero {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : Pt p κ S) :
    ev K _ z (levelZero hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [levelZero, map_sum, map_mul, map_prod, map_pow, ev_C, ev_X_coord_zero]

private theorem levelZero_pow_mem {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    levelZero hn G ^ p ^ (n - 1) ∈ weightedDegreeLE p (fun _ : κ => n) K 1 d := by
  have h1 : levelZero hn G ∈
      weightedDegreeLE p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (dLe_mono (prod_pow_mem_dLe Finset.univ
      (fun l => X (coord l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => X_coord_zero_mem hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_of_totalDegree hG hα) (by positivity)
  refine dLe_mono (dLe_pow h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, pow_pred_mul_pow_div_pow_eq_one hn, one_mul]

private def homogenized {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    O K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (coord (.inr (some l)) 0 hn) ^ α l) *
    X (coord (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem ev_homogenized {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : Pt p (ζ ⊕ Option Φ) S) :
    ev K _ z (homogenized (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [homogenized, map_sum, map_mul, map_prod, map_pow, ev_C, ev_X_coord_zero]

private theorem homogenized_pow_mem {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    homogenized (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ weightedDegreeLE p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : homogenized (ζ := ζ) hn d G ∈
      weightedDegreeLE p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sum_le_of_totalDegree hG hα
    have hP := prod_pow_mem_dLe (p := p) Finset.univ
      (fun l => (X (coord (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        O K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => X_coord_zero_mem (p := p) hn _
    have hX := dLe_pow (X_coord_zero_mem (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have hPX := dLe_mul hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (dLe_mono hPX (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine dLe_mono (dLe_pow h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, pow_pred_mul_pow_div_pow_eq_one hn, one_mul]

end LevelZero

private theorem homogenize_eval {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sum_le_of_totalDegree hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def toRefined {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : O K fun _ : ζ => n) :
    O K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : Var (fun _ : ζ => n) => X (coord (.inl w.1.1) w.1.2 w.2)) R

private theorem ev_toRefined {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p (ζ ⊕ Option Φ) S) (R : O K fun _ : ζ => n) :
    ev K _ z (toRefined (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem toRefined_mem {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : O K fun _ : ζ => n} (hR : R ∈ weightedDegreeLE p _ K 1 γ) :
    toRefined (Φ := Φ) K R ∈ weightedDegreeLE p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bind₁_mem_dLe _ (fun w => ?_) hR
  have e : dv p (coord (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = dv p w := by
    simp only [dv, coord]
  rw [← e]
  exact X_mem_dLe _

section Expressions
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : Classes Φ η ψ ζ)

private def unitPower {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def monoExpr {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * unitPower y μ.2

private def gainExpr {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  monoExpr y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def entryExpr {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (monoExpr y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem map_unitPower {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (unitPower y e) = unitPower (fun l => φ (y l)) e := by
  simp only [unitPower, map_prod, map_mul, map_pow]

private theorem map_monoExpr {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (monoExpr y μ) = monoExpr (fun l => φ (y l)) μ := by
  simp only [monoExpr, map_mul, map_unitPower]

private theorem map_gainExpr {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (gainExpr 𝒞 b D y f) = gainExpr 𝒞 b D (fun l => φ (y l)) f := by
  simp only [gainExpr, map_mul, map_pow, map_monoExpr]

private theorem map_entryExpr {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (entryExpr 𝒞 inv y f i) = entryExpr 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [entryExpr, h, map_monoExpr]
  · simp [entryExpr]
  · simp [entryExpr]

private theorem unitPower_units {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    unitPower (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem gainExpr_units {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    gainExpr 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.gainTop b D v u f := by
  simp only [gainExpr, monoExpr, unitPower_units, Sum.elim_inl, Classes.gainTop, Classes.gain,
    monoVal]

private theorem entryExpr_units {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    entryExpr 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.entryTop inv v u f := by
  have hm : monoExpr (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      monoVal v u :=
    funext fun μ => by simp only [monoExpr, unitPower_units, Sum.elim_inl, monoVal]
  funext i
  rcases i with i | o
  · simp only [entryExpr, Classes.entryTop, Classes.entry, Sum.elim_inl, hm]
  · simp only [entryExpr, Classes.entryTop, Sum.elim_inr, Sum.elim_inl]

end Expressions

private theorem satisfies_map {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : Satisfies I c) :
    Satisfies I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem coeff_zero_mul_inv {γ Φ : Type} {s : ℕ} {𝓜 : Model γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (Kb p)} (hc : Satisfies I c) {S : Type} [CommRing S] [Algebra (Kb p) S]
    {T : Pt p (Fin s) S} {Θ : WittVector p S} {v : Pt p Φ S} (h : WittPoint 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (satisfies_map (WittVector.map (algebraMap (Kb p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem coeff_zero_pow_mul_pow {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem coeff_zero_eq_of_truncate {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem oneSectionOf_holds : OneSectionOf := by
  intro hComp hGV γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc hGS
  classical
  obtain ⟨m, Ωr, hF, hA, Tr, Θr, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : ModelHolds 𝓜 I := hV.1
  have hq0 : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold GenericSections at hGS
  choose Q hQ using fun i => hGS (Ωr i) (Tr i) (Θr i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : Jet (Kb p) n Φ := ∑ j, levelZero hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let Rf : ψ × Φ → O (Kb p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, homogenized (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      toRefined (Φ := Φ) (Kb p) (R j f.1) ^ b
  have hPdeg : P ∈ weightedDegreeLE p (fun _ : Φ => n) (Kb p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => dLe_mono (dLe_mul
      (levelZero_pow_mem hn (Γ j) (2 * g) (hrep j).2.2.1) (dLe_pow (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have hRdeg : ∀ f, Rf f ∈
      weightedDegreeLE p (fun _ : ζ ⊕ Option Φ => n) (Kb p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => dLe_mono (dLe_mul
      (homogenized_pow_mem hn (2 * g) (Γ j) (hrep j).2.2.1)
      (dLe_pow (toRefined_mem (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have hevP : ∀ {S : Type} [CommRing S] [Algebra (Kb p) S] (v : Pt p Φ S), ev (Kb p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (Kb p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, ev_levelZero]
  have hrepP : ∀ i, ev (Kb p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (Kb p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [hevP, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow hq0, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hrepne : ∀ i, ev (Kb p) _ (vr i) P ≠ 0 := fun i => by
    rw [hrepP]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have htr : ∀ (Ω' : Type) [Field Ω'] [Algebra (Kb p) Ω'] (v' : Pt p Φ Ω') (i : Fin m)
      (χ : Ωr i →ₐ[Kb p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : Ωr i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have hPne : GenericallyNonzero 𝓜 p n c P := by
    intro Ω' _ _ T' Θ' v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' Θ' v' hW hinj
    have hz : ev (Kb p) (fun _ : Φ => n) (Pt.map (χ : Ωr i →+* Ω') (vr i)) = ev (Kb p) _ v' :=
      ev_congr fun l => htr Ω' v' i χ hχ l
    rw [← hz, ← map_ev]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : Ωr i →+* Ω'))).2 (hrepne i)
  let U := uni p (fun _ : Φ ⊕ η ⊕ η => n) (Kb p)
  let Diff : ψ × Φ → Jet (Kb p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (Kb p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (gainExpr 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (Kb p) _ (entryExpr 𝒞 𝓜.inv U f) (Rf f)
  have hDiff : ∀ f {S : Type} [CommRing S] [Algebra (Kb p) S] (x : Pt p (Φ ⊕ η ⊕ η) S),
      ev (Kb p) _ x (Diff f) = ev (Kb p) _ (fun l => x (.inl l)) P -
        (gainExpr 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (Kb p) _ (entryExpr 𝒞 𝓜.inv x f) (Rf f) := by
    intro f S _ _ x
    set φ := ev (Kb p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : Jet (Kb p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => truncate_map_uni (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := Kb p) x l
    have h1 : φ (ev (Kb p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (Kb p) _ (fun l => x (.inl l)) P := by
      rw [map_ev]
      exact DFunLike.congr_fun (ev_congr fun l => hU (.inl l)) P
    have h2 : φ ((gainExpr 𝒞 b (2 * g) U f).coeff 0) = (gainExpr 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : Jet (Kb p) n (Φ ⊕ η ⊕ η) →+* S)
        (gainExpr 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, map_gainExpr]
      refine coeff_zero_eq_of_truncate hn ?_
      rw [map_gainExpr 𝒞 (WittVector.truncate n), map_gainExpr 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (Kb p) _ (entryExpr 𝒞 𝓜.inv U f) (Rf f)) =
        ev (Kb p) _ (entryExpr 𝒞 𝓜.inv x f) (Rf f) := by
      rw [map_ev]
      refine DFunLike.congr_fun (ev_congr fun i => ?_) (Rf f)
      change WittVector.truncate n (WittVector.map _ (entryExpr 𝒞 𝓜.inv U f i)) = _
      rw [map_entryExpr, map_entryExpr 𝒞 (WittVector.truncate n),
        map_entryExpr 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, hPne, fun f => ⟨Rf f, hRdeg f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (Kb p) Ω'] T' Θ' (v' : Pt p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), WittPoint 𝓜 p c T' Θ' v' →
      Function.Injective (ev (Kb p) (fun _ : Fin s => n) T') → ev (Kb p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' Θ' v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' Θ' v' hW' hinj
    let _ : Algebra (Ωr i) Ω' := (χ : Ωr i →+* Ω').toAlgebra
    have : IsScalarTower (Kb p) (Ωr i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (Kb p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (Kb p) _ (Sum.elim (Pt.map (algebraMap (Ωr i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine ev_congr fun l => ?_
      rcases l with l | l
      · exact (htr Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, hDiff, sub_eq_zero, gainExpr_units, entryExpr_units]
    simp only [Sum.elim_inl]
    have hvm0 : ∀ l, (Pt.map (algebraMap (Ωr i) Ω') (vr i) l).coeff 0 =
        algebraMap (Ωr i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (Pt.map (algebraMap (Ωr i) Ω') (vr i) f.2).coeff 0 *
        (Pt.map (algebraMap (Ωr i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [hvm0, hvm0, ← map_mul, coeff_zero_mul_inv hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (Pt.map (algebraMap (Ωr i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (Ωr i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [hvm0]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [hevP, Classes.gainTop, coeff_zero_pow_mul_pow]
    simp only [Rf, map_sum, map_mul, map_pow, ev_homogenized, ev_toRefined, Finset.mul_sum,
      Classes.entryTop, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      homogenize_eval (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (Kb p) _ (Pt.map (algebraMap (Ωr j) Ω') (vr j)) (Q j) =
          algebraMap (Ωr j) Ω' (ev (Kb p) _ (vr j) (Q j)) :=
        (map_ev (IsScalarTower.toAlgHom (Kb p) (Ωr j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', formValue]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow hq0, zero_mul, zero_mul]
  have hz := hGV γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [hDiff, sub_eq_zero, gainExpr_units, entryExpr_units] at hz
  simp only [Sum.elim_inl] at hz
  rw [formValue]
  exact hz

end AbcNumberFields.V.Four
