/- Reading edition
Defines nonarchimedean valuations, coordinate bounds, weight filtrations and bounded
congruence subgroups of matrix Lie groups, then states the exponential, translation, coset
counting and relative index hypotheses used to bound orbit counts.
-/

import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)

structure Val (K : Type) [Field K] where
  ν : AbsoluteValue K ℝ
  add7 : IsNonarchimedean ν
def padicVal (l : ℕ) [Fact l.Prime] : Val ℚ_[l] := ⟨NormedField.toAbsoluteValue _, IsUltrametricDist.isNonarchimedean_norm⟩
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] (v : Val K) {ι κ μ : Type}
def logT (r : ℝ) (x : ι → K) : Prop := ∀ i, v.ν (x i) ≤ r
def RationalPeriodMap (r : ℝ) (A : Matrix ι κ K) : Prop := ∀ i j, v.ν (A i j) ≤ r
def IsBoundedApproximation (r : ℝ) (P Q : Submodule K (Vec2 n K)) : Prop := ∀ x ∈ P, ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ Q, logT v s y ∧ logT v (r * s) (x - y)
variable {v} {r s : ℝ}
theorem nu_sum_le {f : ι → K} (t : Finset ι) (h0 : 0 ≤ r) (h : ∀ i ∈ t, v.ν (f i) ≤ r) : v.ν (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (v.ν · ≤ r) (fun a b p q => (v.add7 a b).trans (max_le p q)) (by simpa using h0) h
theorem logT.add {x y : ι → K} (a : logT v r x) (b : logT v r y) : logT v r (x + y) := fun i => (v.add7 _ _).trans (max_le (a i) (b i))
theorem RationalPeriodMap.add {A B : Matrix ι κ K} (a : RationalPeriodMap v r A) (b : RationalPeriodMap v r B) : RationalPeriodMap v r (A + B) := fun i => logT.add (a i) (b i)
theorem RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion [Fintype κ] {A : Matrix ι κ K} {x : κ → K} (a : RationalPeriodMap v r A) (b : logT v s x) (p : 0 ≤ r) (q : 0 ≤ s) :
    logT v (r * s) (A *ᵥ x) := fun i => nu_sum_le _ (mul_nonneg p q) fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul (a i j) (b j) (v.ν.nonneg _) p)
theorem RationalPeriodMap.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (a : RationalPeriodMap v r A) (b : RationalPeriodMap v s B) (p : 0 ≤ r) (q : 0 ≤ s) :
    RationalPeriodMap v (r * s) (A * B) := fun i j => a.mul_vec_eq_of_cm_fixed_torsion (x := fun k => B k j) (fun k => b k j) p q i
theorem entryBound_one : RationalPeriodMap v 1 (1 : SquareMatrix n K) := fun i j => by rw [one_apply]; split_ifs <;> simp
variable (v)
def wt (h : Vec2 n K) (i : ℤ) : Submodule K (Vec2 n K) := Module.End.eigenspace (ad L K h).mulVecLin i
def lo (h : Vec2 n K) (i : ℤ) : Submodule K (Vec2 n K) := ⨆ j ≤ i, wt L h j
def residualTerm2 (c : ℕ) (h : Vec2 n K) : Prop := ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i = ⊤
def withinBounds (c : ℕ) (b : ℝ) : Prop := n + 2 ≤ c ∧ 1 ≤ b * v.ν ((2 * c).factorial * (killingMatrix2 L K).det)
def lieCenter (K : Type) [Field K] : Set (SquareMatrix n K) := {z | ∀ x, z * ad L K x = ad L K x * z}
def genericFiberMap (S : Set (SquareMatrix n K)) : Subgroup (GL (Fin n) K) := (Submonoid.centralizer S).units
def vecStabilizer (x : Vec2 n K) : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | g *ᵥ x = x}, fun a b => by rw [Set.mem_setOf_eq, ← mulVec_mulVec, b, a]⟩, one_mulVec x⟩
def G (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | harm L g}, harm.mul⟩, fun x => by rw [one_mul, mul_one, one_mulVec]⟩ ⊓ genericFiberMap (lieCenter L K)
def congruenceSubgroup3 (r : ℝ) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | RationalPeriodMap v 1 g ∧ RationalPeriodMap v |r| (g - 1)}, fun {g h} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, by
    rw [show g * h - 1 = g * (h - 1) + (g - 1) by noncomm_ring]
    exact RationalPeriodMap.add (one_mul |r| ▸ a.1.mul b.2 one_pos.le (abs_nonneg r)) a.2⟩⟩, entryBound_one, fun i j => by simp⟩
def filtrationApproxSubgroup (h : Vec2 n K) (r : ℝ) : Subgroup (GL (Fin n) K) := Submonoid.units ⟨⟨{g | RationalPeriodMap v 1 g ∧
    ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ lo L h i, logT v s y ∧ logT v (|r| * s) (g *ᵥ x - y)}, fun {g g'} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, fun i x m s p q => by
    obtain ⟨y, hOneLeY, y2, hySpec⟩ := b.2 i x m s p q
    obtain ⟨z, hTraceBounds, hTopGram, hRatioBound⟩ := a.2 i y hOneLeY s p y2
    refine ⟨z, hTraceBounds, hTopGram, ?_⟩
    rw [show (g * g') *ᵥ x - z = g *ᵥ (g' *ᵥ x - y) + (g *ᵥ y - z) by rw [mulVec_sub, mulVec_mulVec]; abel]
    exact logT.add (one_mul (|r| * s) ▸ a.1.mul_vec_eq_of_cm_fixed_torsion hySpec one_pos.le (by positivity)) hRatioBound⟩⟩,
  entryBound_one, fun i x m s p q => ⟨x, m, q, fun j => by simp; positivity⟩⟩
def Control (b : ℝ) (g : GL (Fin n) K) : Prop := RationalPeriodMap v b g.1 ∧ RationalPeriodMap v b g⁻¹.1
variable [CharZero K]
def ExponentVector (y : Vec2 n K) (g : GL (Fin n) K) : Prop := IsNilpotent (ad L K y) ∧ g.1 = IsNilpotent.exp (ad L K y)
def generatedGroup (K : Type) [Field K] [CharZero K] : Subgroup (GL (Fin n) K) := .closure {g | ∃ y, ExponentVector L y g}
def UniformResiduesBelowDepth (c : ℕ) (V : Submodule K (Vec2 n K)) (h : Vec2 n K) (r : ℝ) (u : GL (Fin n) K) : Prop := ∃ s : List (GL (Fin n) K),
  s.length ≤ c ∧ u = s.prod ∧ ∀ g ∈ s, ∃ y ∈ V ⊓ lo L (-h) (-1), logT v r y ∧ ExponentVector L y g
structure IsPrimrecBoundedIndex (c : ℕ) (e : SquareMatrix n K) (h x E F : Vec2 n K) (B : Prop) : Prop where
  main_of_bounds : e * e = e ∧ eᵀ * killingMatrix2 L K = killingMatrix2 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0)
  mem : e *ᵥ h = h ∧ e *ᵥ E = E ∧ e *ᵥ F = F ∧ ad L K (x - e *ᵥ x) * e = 0 ∧ h ≠ 0 ∧ E ≠ 0
  isBounded_iff2 : residualTerm2 L c h ∧ residualTerm2 L 2 x ∧ x ∈ wt L h 0 ∧ E ∈ wt L h 0 ∧ F ∈ wt L h 0
  binaryValuation : ∀ y i k, e *ᵥ y = y → y ∈ wt L h i → y ∈ wt L x k → y ≠ 0 → i ≠ 0 → |k| ≤ 1 ∧ (¬ B → 0 ≤ i * k)
  one : ¬ B → E ∈ wt L x 1
  two : B → e *ᵥ x = x ∧ E ∈ wt L x 2 ∧ F ∈ wt L x (-2) ∧ ad L K E *ᵥ F = x ∧
    ∃ m, ∀ y i, e *ᵥ y = y → y ∈ wt L h i → y ≠ 0 → i = 0 ∨ |i| = m
end

def ForAllMinimalIdeals (P : ℕ → ℕ → ∀ {n : ℕ} (_ : LieLattice2 n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, ∃ C, ∀ n (L : LieLattice2 n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), withinBounds L v c b → P c C L v b
def GoodReductionBound2 : Prop := ForAllMinimalIdeals fun c C n L K _ _ v b => ∀ h, residualTerm2 L c h → logT v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  RationalPeriodMap v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : Vec2 n K))
def NilpotentExpEstimates : Prop := ForAllMinimalIdeals fun _ C n L K _ _ v b => generatedGroup L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), ExponentVector L y g → harm L k.1 → ExponentVector L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, ExponentVector L y g ∧ ExponentVector L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → logT v r y → RationalPeriodMap v (b ^ C * r) (g.1 - 1)
def UnipotentWordTranslation : Prop := ForAllMinimalIdeals fun c C _ L K _ _ v b => ∀ V h r, residualTerm2 L c h → logT v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), logT v r m → ∃ u, UniformResiduesBelowDepth L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, UniformResiduesBelowDepth L v c V h r u → u ∈ generatedGroup L K ∧ RationalPeriodMap v (b ^ C * r) (u.1 - 1) ∧ UniformResiduesBelowDepth L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', UniformResiduesBelowDepth L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def hasModularRealizations : Prop := ForAllMinimalIdeals fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (Vec2 n K)) (I : Set ℤ), residualTerm2 L c h → logT v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    IsBoundedApproximation v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, UniformResiduesBelowDepth L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def factorization3 : Prop := ForAllMinimalIdeals fun c C _ L K _ _ v b => ∀ V h h' r s, residualTerm2 L c h → logT v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → residualTerm2 L c h' → h' ∈ V → logT v s (h' - h) → b ^ C * r < 1 →
    (∀ i, IsBoundedApproximation v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', UniformResiduesBelowDepth L v c V h (b ^ C * r) u ∧ UniformResiduesBelowDepth L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', UniformResiduesBelowDepth L v c V h r u → UniformResiduesBelowDepth L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, IsBoundedApproximation v (b ^ C * r) (lo L h' i) (lo L h i) ∧ IsBoundedApproximation v (b ^ C * r) (lo L h i) (lo L h' i)
def ProjectiveEmbeddingFromForms : Prop := ∀ n (L : LieLattice2 n) (K : Type) [Field K] [CharZero K] c (S : Set (Vec2 n K)), (killingMatrix2 L K).det ≠ 0 →
  (∀ a ∈ S, residualTerm2 L c a ∧ ∀ b ∈ S, ad L K a *ᵥ b = 0) → S.encard ≤ ((2 * c + 1) ^ n : ℕ)
def PadicCosetCountBound : Prop := ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (i j : ℕ), ∃ s : Finset (GL (Fin n) ℚ_[l]), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
  ∀ g ∈ G L ℚ_[l], Control (padicVal l) (l ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ congruenceSubgroup3 L (padicVal l) (l ^ j)⁻¹
def RelIndexConjInversion : Prop := ∀ (Z : Type) [Group Z] (K S : Subgroup Z) (t w : Z), w * t * w⁻¹ = t⁻¹ →
  (∀ z, K.relIndex (K.map (MulAut.conj z).toMonoidHom) ≠ 0) → K.relIndex S ≠ 0 → S.relIndex K ≠ 0 →
  let K₂ := K.map (MulAut.conj t).toMonoidHom
  S.relIndex K₂ ≠ 0 ∧ S.relIndex K₂ * K.relIndex S = S.relIndex K * K₂.relIndex S

section
variable {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime]
abbrev padicGL (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
def ProductExpansionNormBounds (l : ℕ) [Fact l.Prime] : Subgroup (padicGL n l) := congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖
structure SameWeightHeightLe (l : ℕ) [Fact l.Prime] (c a β : ℕ) (B : Prop) (δ w t : padicGL n l) where
  (e₁ e : SquareMatrix n ℚ_[l])
  (h h' x E F : Vec2 n ℚ_[l])
  t₀ : padicGL n l
  ok : withinBounds L (padicVal l) c (l ^ β) ∧ 0 < a
  ty : IsPrimrecBoundedIndex L c e h x E F B ∧ residualTerm2 L c h'
  rowSchedule : (∀ y ∈ [h, h', x], logT (padicVal l) (l ^ β) y) ∧ RationalPeriodMap (padicVal l) (l ^ β) e ∧ RationalPeriodMap (padicVal l) (l ^ β) e₁ ∧ Control (padicVal l) (l ^ β) (t₀⁻¹ * t)
  cut : e₁ ∈ lieCenter L ℚ_[l] ∧ e₁ * e₁ = e₁ ∧ e₁ * e = e ∧ e₁ *ᵥ x = x ∧ e₁ *ᵥ h' = 0
  tt : t ∈ G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1} ∧ (B → t = t₀) ∧ ∀ i, ∀ y ∈ wt L x i, t₀.1 *ᵥ y = (l : ℚ_[l]) ^ (a * i) • y
  ww : w ∈ G L ℚ_[l] ∧ w.1 * e = e ∧ ∀ k ∈ G L ℚ_[l], (k.1 * (1 - e₁) = 1 - e₁ → k ∈ vecStabilizer h → k ∈ genericFiberMap {δ.1}) ∧
    (k ∈ genericFiberMap {δ.1} → k ∈ vecStabilizer h ⊓ vecStabilizer h') ∧ (B → k ∈ genericFiberMap {w.1} ⊓ vecStabilizer h → k ∈ genericFiberMap {e})
variable {L} {c a β : ℕ} {B : Prop} {δ w t : padicGL n l} (d : SameWeightHeightLe L l c a β B δ w t)
def SameWeightHeightLe.K' : Subgroup (padicGL n l) := ProductExpansionNormBounds L l ⊓ filtrationApproxSubgroup L (padicVal l) d.h' (l ^ a)⁻¹
def SameWeightHeightLe.P (C : ℕ) : Subgroup (padicGL n l) := congruenceSubgroup3 L (padicVal l) (l ^ (C * β))⁻¹ ⊓ genericFiberMap {d.e, w.1} ⊓ vecStabilizer (d.x - d.e *ᵥ d.x) ⊓
  filtrationApproxSubgroup L (padicVal l) d.h (l ^ (a + C * β))⁻¹ ⊓ filtrationApproxSubgroup L (padicVal l) d.h' (l ^ (a + C * β))⁻¹
variable (L)
structure Lower (K' P : Subgroup (padicGL n l)) (δ w t : padicGL n l) (e : SquareMatrix n ℚ_[l]) (m I J : ℕ) : Prop where
  level2 : K' ≤ ProductExpansionNormBounds L l ∧ P ≤ ProductExpansionNormBounds L l ∧ congruenceSubgroup3 L (padicVal l) (l ^ m)⁻¹ ≤ K' ∧ t ∈ G L ℚ_[l] ∧ Control (padicVal l) (l ^ m) t
  exists_fourth_roots : ∃ 𝒱 : Finset (padicGL n l ⧸ K'), 𝒱.card ≤ I ∧ (∀ k ∈ ProductExpansionNormBounds L l ⊓ genericFiberMap {δ.1, w.1}, ∀ o ∈ 𝒱, k • o ∈ 𝒱) ∧ ∀ k ∈ P,
    ∃ z ∈ G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1}, ↑(z⁻¹ * k * t) ∈ 𝒱 ∧ ∃ g ∈ generatedGroup L ℚ_[l], z⁻¹ * g * k * t ∈ ProductExpansionNormBounds L l
  sp : ∃ 𝒮 : Finset (padicGL n l), 𝒮.card = J ∧ ∀ k ∈ 𝒮, k ∈ P ∧ (∃ g ∈ generatedGroup L ℚ_[l], t⁻¹ * g * k * t ∈ K') ∧
    ∀ k' ∈ 𝒮, ∀ g ∈ G L ℚ_[l], g.1 * e = e → (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l → k = k'
end
def UniformlyBoundedProperty (P : ℕ → ℕ → ∀ {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l},
    SameWeightHeightLe L l c a β B δ w t → Prop) : Prop := ∀ c, ∃ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : SameWeightHeightLe L l c a β B δ w t), P C C' d
def boundedQuotientFamily : Prop := UniformlyBoundedProperty fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ ProductExpansionNormBounds L l ⊓ genericFiberMap {δ.1, w.1}, ∃ u,
  UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def WeightOneCaseOrbitCount : Prop := UniformlyBoundedProperty fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, Lower L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def Sl2CaseConjugateInverse : Prop := UniformlyBoundedProperty fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ generatedGroup L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def Sl2CaseConjugateBounded : Prop := UniformlyBoundedProperty fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ ProductExpansionNormBounds L l → Control (padicVal l) (l ^ (C' * β)) (t⁻¹ * k * t)
def BoundedProjectorRealization : Prop := UniformlyBoundedProperty fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1} ⊓ MulAction.stabilizer (padicGL n l) (↑(u * t) : padicGL n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (ProductExpansionNormBounds L l).relIndex S ∧ ∀ s ∈ S, Control (padicVal l) (l ^ (C' * β)) (t⁻¹ * s * t)
def Sl2CaseOrbitCount : Prop := UniformlyBoundedProperty fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, Lower L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def uniformApprox : Prop := ∀ n (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (δ w t : padicGL n l) e (m : ℕ), t ∈ G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1} →
  Control (padicVal l) (l ^ m) t → (l = 3 → 0 < m) → Lower L (ProductExpansionNormBounds L l) (congruenceSubgroup3 L (padicVal l) (l ^ (3 * m))⁻¹) δ w t e m 1 1
def BoundedSymplecticDiagonalization : Prop := UniformlyBoundedProperty fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    Control (padicVal l) (l ^ (4 * a + C' * β)) g ∧ RationalPeriodMap (padicVal l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, logT (padicVal l) 1 y →
      ∃ y' ∈ lo L d.h' 0, logT (padicVal l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → logT (padicVal l) 1 ((k * t)⁻¹.1 *ᵥ y) → logT (padicVal l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end PureShimura2.PadicLevelBounds
