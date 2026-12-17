/- Reading edition
Packages compatible residue-field reductions of the unit ball into a connected frame and
shows that elements whose dyadic powers times suitable growth factors satisfy growth
conditions are reductions of genuine constants.
-/

import P.Arithmetic.A.AttainedGaussNormCalculus
import P.Arithmetic.R.ResidueFieldDirectionValuations

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [HasAttainedConstantBound K t]
local notation "ι" => algebraMap K F

def tInUnitBall : nuUnitBall K t := ⟨t, nu_t_le_one⟩
variable {K t} in
def IsConstant (g : nuUnitBall K t) : Prop := ∃ c : K, (g : F) = ι c

structure ReductionSystem where
  V : Type
  root : V
  κ : V → Type
  instField13 : ∀ x, Field (κ x)
  G : ∀ x, CharTwoValuedField (κ x)
  ρ : ∀ x, nuUnitBall K t →+* κ x
  ker : ∀ g : nuUnitBall K t, nu2 K t g < 1 ↔ ∀ x, ρ x g = 0
  size_lt_one : ∀ g : nuUnitBall K t, IsConstant g → ∀ x, ρ x g = 0 → nu2 K t g < 1
  mem_C_iff : ∀ x z, z ∈ (G x).C ↔ ∃ g, IsConstant g ∧ z = ρ x g
  rootAvoids : ∀ x, ρ x (tInUnitBall K t) ∉ (G x).C
  Adj : nuUnitBall K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (tInUnitBall K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
attribute [instance] ReductionSystem.instField13

variable {K t}
theorem IsConstant.add {f g : nuUnitBall K t} (a : IsConstant f) (b : IsConstant g) : IsConstant (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem IsConstant.sub2 {f g : nuUnitBall K t} (a : IsConstant f) (b : IsConstant g) : IsConstant (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem IsConstant.mul {f g : nuUnitBall K t} (a : IsConstant f) (b : IsConstant g) : IsConstant (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem IsConstant.pow {f : nuUnitBall K t} (a : IsConstant f) (n : ℕ) : IsConstant (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem IsConstant.one2 : IsConstant (1 : nuUnitBall K t) := ⟨1, by simp⟩

namespace ReductionSystem
variable (R : ReductionSystem K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (tInUnitBall K t)
def Good (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, IsConstant g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem constant_mem {g : nuUnitBall K t} (a : IsConstant g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.mem_C_iff x _).2 ⟨g, a, rfl⟩
theorem constant_residue_zero_at_all_vertices {g : nuUnitBall K t} (a : IsConstant g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.size_lt_one g a x h) x'
theorem Good.of_constant {g : nuUnitBall K t} (a : IsConstant g) : R.Good 0 fun x => R.ρ x g :=
  ⟨fun x => CharTwoValuedField.H.constant_mem (constant_mem a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem Good.congr (a : R.Good k y) (h : ∀ x, z x = y x) : R.Good k z := by rwa [funext h]
theorem Good.add (a : R.Good k y) (b : R.Good k z) : R.Good k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem Good.mul (a : R.Good j y) (b : R.Good k z) : R.Good (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (constant_mem hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (constant_mem hg' f.1))
  have hXBound22 := mul_lt_one_of_lt_of_le (a f hf) c2
  have hProdLt := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at hXBound22 hProdLt
  convert Valuation.map_add_lt _ hXBound22 hProdLt using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem Good.pow (a : R.Good j y) (n : ℕ) : R.Good (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (Good.of_constant IsConstant.one2).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem Good.up (o : R.Good 1 fun _ => 1) (a : R.Good j y) (h : j ≤ k) : R.Good k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem Good.add' (o : R.Good 1 fun _ => 1) (a : R.Good j y) (b : R.Good k z) :
    R.Good (max j k) fun x => y x + z x := (Good.up o a (le_max_left _ _)).add (Good.up o b (le_max_right _ _))
theorem constant_eq_zero_of_valuation_lt_one2 {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (CharTwoValuedField.valuation_constant_eq_one4 hc h0 d)
theorem pow_two_pow_injective {κ : Type} [Field κ] (G : CharTwoValuedField κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.eq_of_sq_eq h)
theorem exists_constant_lift_of_local_growth {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.Good k y ∧ R.Good k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, IsConstant g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.mem_C_iff _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine constant_eq_zero_of_valuation_lt_one2 (sub_mem (mul_mem b (constant_mem hg _)) (constant_mem hg' _)) (d := f.2) ?_
      have hXBound22 := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at hXBound22
      convert Valuation.map_sub_lt _ (a2 f hf) hXBound22 using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [constant_residue_zero_at_all_vertices hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have hKeyX := key ⟨x, d⟩ (by simp)
    have hKeyXPrime := key ⟨x', d'⟩ (by simp)
    simp only at hKeyX hKeyXPrime
    have hIneq := constant_residue_zero_at_all_vertices (((ha.pow (2 ^ n)).mul hg).sub2 hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, hKeyX]) x'
    rw [map_sub, map_mul, map_pow] at hIneq
    exact pow_two_pow_injective (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination hKeyXPrime - hIneq))
variable (o : R.Good 1 fun _ => 1) (hGrowthT3 : R.Good 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o hGrowthT3 hc
theorem exists_const_of_square_power_growth (m n : ℕ) (a : R.Good j fun x => c x ^ 2 ^ m) (b : R.Good k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, IsConstant g ∧ ∀ x, c x = R.ρ x g := exists_constant_lift_of_local_growth hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using hGrowthT3.pow k, b, by simp [max_eq_right h]⟩
theorem exists_const_of_shifted_square_growth (m n : ℕ) (hy : R.Good j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.Good j fun x => c x ^ 2 ^ m * y x) (b : R.Good k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, IsConstant g ∧ ∀ x, c x = R.ρ x g := exists_constant_lift_of_local_growth hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add hGrowthT3).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end ReductionSystem

macro "prove_complexity_bound" o:term : tactic => `(tactic| ((apply ReductionSystem.Good.up $o); (focus (repeat' with_reducible first | assumption | exact ReductionSystem.Good.of_constant (by assumption) | apply ReductionSystem.Good.add' $o | apply ReductionSystem.Good.mul | apply ReductionSystem.Good.pow)); decide))

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : nuUnitBall K t) : (Φ.S x).projectedUnitValuation g ≤ 1 := nu_le_one_iff.1 g.2 _ (Φ.ultrametric2 x)
omit [HasAttainedConstantBound K t] in
theorem Frame.one_le_base_indicator_sub_const (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).projectedUnitValuation (t - ι c) := by
  have := (Φ.ultrametric2 x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.base_indicator_t_eq_one (x : Φ.V) : (Φ.S x).projectedUnitValuation t = 1 := le_antisymm (Φ.le x (tInUnitBall K t)) (by simpa using Φ.one_le_base_indicator_sub_const x 0)
theorem Frame.base_indicator_eq_one_of_mem_one_t (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).projectedUnitValuation m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.base_indicator_t_eq_one x
def Frame.reduction6 (o : Φ.Good 1 fun _ => 1) : ReductionSystem K t where
  V := Φ.V
  root := Φ.root
  κ x := ResidueField4 (Φ.S x)
  instField13 _ := inferInstance
  G x := toCharTwoValuedField (Φ.localSpec x)
  ρ x := { toFun g := residue3 (Φ.S x) g
           map_one' := residue_one3
           map_mul' a b := residue_mul5 (Φ.le x a) (Φ.le x b)
           map_zero' := reduce_eq_zero_of_lt_one (by simp)
           map_add' a b := residue_add5 (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => reduce_eq_zero_of_lt_one (nu_lt_one_iff.1 h _ (Φ.ultrametric2 x)), fun h => nu_lt_one_iff.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.compat17 w hw
    exact hx.lt_one_iff_lt_one.1 ((residue_eq_zero_iff6 (Φ.le x g)).1 (h x))⟩
  size_lt_one := by
    rintro g ⟨c, hc⟩ x h
    have := (residue_eq_zero_iff6 (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [nu_algebra_map]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.ultrametric2 x).1 1 c).2 (by simpa using b))
  mem_C_iff x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨ι c, (nu_algebra_map c).le.trans (by simpa using ((Φ.ultrametric2 x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  rootAvoids x := fun ⟨c, h, e⟩ => (Φ.one_le_base_indicator_sub_const x c).not_gt ((residue_eq_iff_sub_lt_one (Φ.base_indicator_t_eq_one x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show directionalResidueValue f.2 (residue3 _ m) = max 1 (directionalResidueValue f.2 (residue3 _ t))
    refine (lowerUnit_reduce_eq (S := Φ.S f.1) f.2 (Φ.base_indicator_eq_one_of_mem_one_t f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (lowerUnit_reduce_eq (S := Φ.S f.1) f.2 (Φ.base_indicator_t_eq_one f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨tInUnitBall K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.Good.le {k : ℕ} {Y : Φ.V → F} (a : Φ.Good k Y) (x : Φ.V) : (Φ.S x).projectedUnitValuation (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using base_indicator_le_of_direction_le2 (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.base_indicator_t_eq_one] using base_indicator_le_of_direction_le2 (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.one_le_base_indicator_sub_const x c).not_gt hc).elim
theorem Frame.Good.reduction6 (o : Φ.Good 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.Good k Y) :
    (Φ.reduction6 o).Good k fun x => residue3 (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((lowerUnit_reduce_le (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (lowerUnit_reduce_eq (S := Φ.S x) d (Φ.base_indicator_t_eq_one x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).projectedUnitValuation (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.base_indicator_eq_one_of_mem_one_t x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).projectedUnitValuation (ι c) ≤ 1 := by
      have b := (base_indicator_le_of_direction_le2 (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).projectedUnitValuation (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : nuUnitBall K t := ⟨ι c, (nu_algebra_map c).le.trans (by simpa using ((Φ.ultrametric2 e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.base_indicator_eq_one_of_mem_one_t f.1 h.2.1
    have m1 : (Φ.reduction6 o).ρ f.1 m ≠ 0 := fun z => ((residue_eq_zero_iff6 (Φ.le f.1 m)).1 z).ne (Φ.base_indicator_eq_one_of_mem_one_t f.1 h.2.1)
    have e0 : residue3 (Φ.S f.1) ((m : F) ^ k) = residue3 (Φ.S f.1) m ^ k := map_pow ((Φ.reduction6 o).ρ f.1) m k
    have e1 : residue3 (Φ.S f.1) (Y f.1) / residue3 (Φ.S f.1) m ^ k - residue3 (Φ.S f.1) (ι c) =
        residue3 (Φ.S f.1) (Y f.1 / (m : F) ^ k - ι c) := by
      have hCoeffNe : residue3 (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).projectedUnitValuation (ι c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).projectedUnitValuation ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [residue_sub (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ hCoeffNe), ← e0, ← residue_mul5 (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (directionalResidueValue (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (lowerUnit_reduce_le (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end ArithmeticCore.GaussNorm
