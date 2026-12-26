/- Reading edition
Analyzes the kernel fixed field of an unramified mod-p character in characteristic p,
shows its integral trace ideal avoids maximal ideals, obtains a trace-one integral
element, and constructs an integral Artin-Schreier element.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open Function

namespace integral_artin_schreier

variable {k : Type} [Field k]

lemma mem_galois_subgroup_spec {s : Set (algClosureRatFunc k)} {g : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k} (hg : g ∈ fixingGroupOverT s) :
    g (rationalVariable k) = rationalVariable k ∧ (∀ x ∈ s, g x = x) ∧ ∀ x, IsAlgebraic k x → g x = x := by
  simp only [fixingGroupOverT, mem_fixingSubgroup_iff, AlgEquiv.smul_def] at hg
  exact ⟨hg _ (Or.inl (Set.mem_insert _ _)), fun x hx => hg x (Or.inl (Set.mem_insert_of_mem _ hx)),
    fun x hx => hg x (Or.inr hx)⟩

lemma map_adjoin_eq_self {u : algClosureRatFunc k} {g : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k} (hu : g u = u)
    (a : Algebra.adjoin k {u}) : g a = a := by
  have h : Algebra.adjoin k {u} ≤
      AlgHom.equalizer (g : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) (AlgHom.id k _) :=
    Algebra.adjoin_le (by simpa using hu)
  exact h a.2

lemma map_mem_integralClosure_of_fixed {u : algClosureRatFunc k} {g : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k} (hu : g u = u) {x : algClosureRatFunc k}
    (hx : x ∈ integralClosureOver u) : g x ∈ integralClosureOver u := by
  let g' : algClosureRatFunc k →ₐ[Algebra.adjoin k {u}] algClosureRatFunc k :=
    { (g : algClosureRatFunc k →+* algClosureRatFunc k) with commutes' := fun a => map_adjoin_eq_self hu a }
  exact (show IsIntegral _ x from hx).map g'

lemma map_coord_or_inv_eq_self {u : algClosureRatFunc k} (hu : u = rationalVariable k ∨ u = (rationalVariable k)⁻¹) {g : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k}
    (ht : g (rationalVariable k) = rationalVariable k) : g u = u := by
  rcases hu with rfl | rfl <;> simp [ht, map_inv₀]

lemma inertia_of_sub_mem_maximal {u : algClosureRatFunc k} (P : Ideal (integralClosureOver u)) [P.IsMaximal]
    {O : ValuationSubring (algClosureRatFunc k)}
    (hO : (∀ x, x ∈ O ↔ ∃ a b : integralClosureOver u, b ∉ P ∧ x * b = a) ∧
      ∀ x : integralClosureOver u, x.1 ∈ O.nonunits ↔ x ∈ P)
    {g : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k} (hg : ∀ x ∈ integralClosureOver u, g x ∈ integralClosureOver u)
    (hSubMem11 : ∀ x : integralClosureOver u, (⟨g x, hg x x.2⟩ : integralClosureOver u) - x ∈ P) : AgreeModMaximal O g id := by
  have hunit : ∀ c : integralClosureOver u, c ∉ P → O.valuation c.1 = 1 := by
    intro c hc
    have h1 : c.1 ∈ O := (hO.1 _).mpr
      ⟨c, 1, fun h => (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), mul_one _⟩
    exact le_antisymm ((O.valuation_le_one_iff _).mpr h1)
      (not_lt.mp fun h => hc ((hO.2 c).mp ((O.mem_nonunits_iff).mpr h)))
  intro x hx
  obtain ⟨a, b, hb, hxb⟩ := (hO.1 x).mp hx
  set ga : integralClosureOver u := ⟨g a, hg a a.2⟩ with hga
  set gb : integralClosureOver u := ⟨g b, hg b b.2⟩ with hgbAux
  have hgb : gb ∉ P := fun h => hb (by
    have := P.sub_mem h (hSubMem11 b); rwa [sub_sub_cancel] at this)
  have hgx : g x * gb.1 = ga.1 := by simp only [ga, gb, ← hxb, map_mul]
  refine ⟨(hO.1 _).mpr ⟨ga, gb, hgb, hgx⟩, hx, ?_⟩
  have hw : ga * b - a * gb ∈ P := by
    have : ga * b - a * gb = (ga - a) * b - a * (gb - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (hSubMem11 a)) (P.mul_mem_left _ (hSubMem11 b))
  have hWitness := (O.mem_nonunits_iff).mp ((hO.2 _).mpr hw)
  have hDiffEq : (g x - id x) * (gb * b : integralClosureOver u).1 = (ga * b - a * gb : integralClosureOver u).1 := by
    show (g x - x) * (gb.1 * b.1) = ga.1 * b.1 - a.1 * gb.1
    linear_combination b.1 * hgx - gb.1 * hxb
  have hNotMem : gb * b ∉ P := fun h =>
    (Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim hgb hb
  rw [O.mem_nonunits_iff]
  rw [← hDiffEq, map_mul, hunit _ hNotMem, mul_one] at hWitness
  exact hWitness


variable {p : ℕ} {s : Set (algClosureRatFunc k)}

abbrev kerFixedField (χ : fixingGroupOverT s →* Multiplicative (ZMod p)) : IntermediateField k (algClosureRatFunc k) :=
  IntermediateField.fixedField (χ.ker.map (fixingGroupOverT s).subtype)

lemma mem_kerFixedField_iff {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} {x : algClosureRatFunc k} :
    x ∈ kerFixedField χ ↔ ∀ n : fixingGroupOverT s, χ n = 1 → n.1 x = x := by
  simp only [kerFixedField, IntermediateField.mem_fixedField_iff, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · intro h n hn; exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩; exact h n hn

lemma mem_kerFixedField_of_fixed {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} {x : algClosureRatFunc k}
    (h : ∀ g : fixingGroupOverT s, g.1 x = x) : x ∈ kerFixedField χ :=
  mem_kerFixedField_iff.mpr fun n _ => h n

lemma map_ratFunc_eq_self (g : fixingGroupOverT s) (r : RatFunc k) :
    g.1 (algebraMap (RatFunc k) (algClosureRatFunc k) r) = algebraMap (RatFunc k) (algClosureRatFunc k) r := by
  let φ : Polynomial k →ₐ[k] algClosureRatFunc k := (IsScalarTower.toAlgHom k (RatFunc k) (algClosureRatFunc k)).comp
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
  have hφ : (g.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k).comp φ = φ := by
    apply Polynomial.algHom_ext
    have := (mem_galois_subgroup_spec g.2).1
    simpa [φ, rationalVariable, RatFunc.algebraMap_X] using this
  have hq : ∀ q : Polynomial k, g.1 (φ q) = φ q := fun q => AlgHom.congr_fun hφ q
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hq
  rw [hq, hq]

lemma isGalois_kerFixedField [Fact p.Prime] [CharP k p] (χ : fixingGroupOverT s →* Multiplicative (ZMod p)) :
    IsGalois (kerFixedField χ) (algClosureRatFunc k) := by
  have : CharP (algClosureRatFunc k) p := charP_of_injective_algebraMap (algebraMap k (algClosureRatFunc k)).injective p
  have : CharP (kerFixedField χ) p := charP_of_injective_algebraMap (algebraMap k (kerFixedField χ)).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hPerfect : PerfectRing (kerFixedField χ) p := by
    refine PerfectRing.ofSurjective _ _ fun x => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : algClosureRatFunc k) hp
    have hyL : y ∈ kerFixedField χ := mem_kerFixedField_iff.mpr fun n hn => by
      apply frobenius_inj (algClosureRatFunc k) p
      rw [frobenius_def, frobenius_def, ← map_pow, hy]
      exact mem_kerFixedField_iff.mp x.2 n hn
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa [frobenius_def] using hy)⟩
  have : PerfectField (kerFixedField χ) := PerfectRing.toPerfectField _ p
  have halg : Algebra.IsAlgebraic (kerFixedField χ) (algClosureRatFunc k) := by
    constructor
    intro x
    obtain ⟨f, hfNe, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc k) x)
    let φ : RatFunc k →+* kerFixedField χ := (algebraMap (RatFunc k) (algClosureRatFunc k)).codRestrict (kerFixedField χ)
      (fun r => mem_kerFixedField_of_fixed fun g => map_ratFunc_eq_self g r)
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hfNe, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hf
  have : IsAlgClosure (kerFixedField χ) (algClosureRatFunc k) := ⟨inferInstance, halg⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

def toG {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} :
    (algClosureRatFunc k ≃ₐ[kerFixedField χ] algClosureRatFunc k) →* fixingGroupOverT s where
  toFun σ := ⟨σ.restrictScalars k, by
    simp only [fixingGroupOverT, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
    intro x hx
    have hxL : x ∈ kerFixedField χ := mem_kerFixedField_of_fixed fun g => by
      rcases hx with hx | hx
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (mem_galois_subgroup_spec g.2).1
        · exact (mem_galois_subgroup_spec g.2).2.1 x hx
      · exact (mem_galois_subgroup_spec g.2).2.2 x hx
    exact σ.commutes ⟨x, hxL⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma exists_ker_eq_aut [Fact p.Prime] [CharP k p] {χ : fixingGroupOverT s →* Multiplicative (ZMod p)}
    (hunr : IsUnramifiedCharacter χ) (σ : algClosureRatFunc k ≃ₐ[kerFixedField χ] algClosureRatFunc k) :
    ∃ n : fixingGroupOverT s, χ n = 1 ∧ ∀ x, n.1 x = σ x := by
  have := isGalois_kerFixedField χ
  obtain ⟨s', hsFinite, hs'⟩ := hunr.1
  let N' : Subgroup (algClosureRatFunc k ≃ₐ[kerFixedField χ] algClosureRatFunc k) := (χ.comp toG).ker
  have hfin : FiniteDimensional (kerFixedField χ) (IntermediateField.adjoin (kerFixedField χ) s') := by
    have : Finite s' := hsFinite.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : (IntermediateField.adjoin (kerFixedField χ) s').fixingSubgroup ≤ N' := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact hs' _ fun x hx => hτ x (IntermediateField.subset_adjoin _ _ hx)
  have hopen : IsOpen (N' : Set (algClosureRatFunc k ≃ₐ[kerFixedField χ] algClosureRatFunc k)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (N' : Set (algClosureRatFunc k ≃ₐ[kerFixedField χ] algClosureRatFunc k)) :=
    Subgroup.isClosed_of_isOpen N' hopen
  have hfix : (IntermediateField.fixedField N').fixingSubgroup = N' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N', hclosed⟩
  have hbot : IntermediateField.fixedField N' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ kerFixedField χ := mem_kerFixedField_iff.mpr fun n hn => by
      let sigmaFixed : algClosureRatFunc k ≃ₐ[kerFixedField χ] algClosureRatFunc k :=
        AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fun c => mem_kerFixedField_iff.mp c.2 n hn)
      have e : toG sigmaFixed = n := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      have : sigmaFixed ∈ N' := by
        simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply, e, hn]
      exact hx sigmaFixed this
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  rw [hbot, IntermediateField.fixingSubgroup_bot] at hfix
  have hσ : σ ∈ N' := hfix ▸ Subgroup.mem_top σ
  exact ⟨toG σ, hσ, fun x => rfl⟩

def powAct (τ : fixingGroupOverT s) (z : algClosureRatFunc k) (a : ZMod p) : algClosureRatFunc k := (τ ^ a.val : fixingGroupOverT s).1 z

lemma act2 [Fact p.Prime] {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} {τ : fixingGroupOverT s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : algClosureRatFunc k} (hz : z ∈ kerFixedField χ) (g : fixingGroupOverT s) :
    g.1 z = powAct τ z (Multiplicative.toAdd (χ g)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := (Multiplicative.toAdd (χ g)).val
  have hWitness : χ (τ ^ v) = χ g := by
    rw [map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hn : χ ((τ ^ v)⁻¹ * g) = 1 := by rw [map_mul, map_inv, hWitness, inv_mul_cancel]
  have h1 := mem_kerFixedField_iff.mp hz _ hn
  have : g = τ ^ v * ((τ ^ v)⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h1]; rfl

lemma apply_powAct_eq_add [Fact p.Prime] {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} {τ : fixingGroupOverT s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : algClosureRatFunc k} (hz : z ∈ kerFixedField χ) (g : fixingGroupOverT s)
    (a : ZMod p) : g.1 (powAct τ z a) = powAct τ z (Multiplicative.toAdd (χ g) + a) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := act2 hτ hz (g * τ ^ a.val)
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply] at this
  rw [powAct, this, map_mul, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

def powActRingHom {u : algClosureRatFunc k} (hu : u = rationalVariable k ∨ u = (rationalVariable k)⁻¹) (τ : fixingGroupOverT s) (a : ZMod p) :
    integralClosureOver u →+* integralClosureOver u where
  toFun x := ⟨powAct τ x.1 a, map_mem_integralClosure_of_fixed (map_coord_or_inv_eq_self hu (mem_galois_subgroup_spec (τ ^ a.val).2).1) x.2⟩
  map_one' := Subtype.ext (by simp [powAct])
  map_mul' x y := Subtype.ext (by simp [powAct])
  map_zero' := Subtype.ext (by simp [powAct])
  map_add' x y := Subtype.ext (by simp [powAct])

def invariantSubalgebra (s : Set (algClosureRatFunc k)) {u : algClosureRatFunc k} (hu : u = rationalVariable k ∨ u = (rationalVariable k)⁻¹) :
    Subalgebra (Algebra.adjoin k {u}) (integralClosureOver u) where
  carrier := {x | ∀ g : fixingGroupOverT s, g.1 x.1 = x.1}
  mul_mem' {a b} ha hb g := by simp [ha g, hb g]
  add_mem' {a b} ha hb g := by simp [ha g, hb g]
  algebraMap_mem' a g := map_adjoin_eq_self (map_coord_or_inv_eq_self hu (mem_galois_subgroup_spec g.2).1) a

def traceIdeal [Fact p.Prime] {u : algClosureRatFunc k} (hu : u = rationalVariable k ∨ u = (rationalVariable k)⁻¹)
    (χ : fixingGroupOverT s →* Multiplicative (ZMod p))
    (τ : fixingGroupOverT s) : Ideal (invariantSubalgebra s hu) where
  carrier := {r | ∃ z : integralClosureOver u, z.1 ∈ kerFixedField χ ∧ ∑ b : ZMod p, powActRingHom hu τ b z = r.1}
  add_mem' := by
    rintro r r' ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    refine ⟨z + z', add_mem hz hz', ?_⟩
    show _ = r.1 + r'.1
    rw [← hr, ← hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => RingHom.map_add _ _ _
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c r ⟨z, hz, hr⟩
    refine ⟨c.1 * z, mul_mem (mem_kerFixedField_of_fixed c.2) hz, ?_⟩
    have hc : ∀ b : ZMod p, powActRingHom hu τ b c.1 = c.1 := fun b => Subtype.ext (c.2 _)
    show _ = c.1 * r.1
    rw [← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [RingHom.map_mul, hc]

lemma not_trace_subset_maximal (hconj : GaloisActsTransitivelyOnLifts) (hloc : ValuationAtMaximalIdeal) [Fact p.Prime] [CharP k p]
    {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} {u : algClosureRatFunc k} (hu : u = rationalVariable k ∨ u = (rationalVariable k)⁻¹)
    (hunr : IsUnramifiedCharacter χ) {τ : fixingGroupOverT s} (hτ : χ τ = Multiplicative.ofAdd 1)
    (P : Ideal (integralClosureOver u)) [P.IsMaximal]
    (hP : ∀ z : integralClosureOver u, z.1 ∈ kerFixedField χ → ∑ b : ZMod p, powActRingHom hu τ b z ∈ P) : False := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hres, O, hO⟩ := hloc k u P hu inferInstance
  have hFixed : ∀ g : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k, g ∈ fixingGroupOverT s → ∀ x ∈ integralClosureOver u,
      g x ∈ integralClosureOver u := fun g hg x hx => map_mem_integralClosure_of_fixed (map_coord_or_inv_eq_self hu (mem_galois_subgroup_spec hg).1) hx
  have h1P : (1 : integralClosureOver u) ∉ P := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hA : ∃ a : ZMod p, a ≠ 0 ∧ ∀ x : integralClosureOver u, x.1 ∈ kerFixedField χ → powActRingHom hu τ a x - x ∈ P
  · obtain ⟨a, ha0, hA⟩ := hA
    have := isGalois_kerFixedField (s := s) χ
    let ι : (integralClosureOver u).toSubring →+* integralClosureOver u :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Field (integralClosureOver u ⧸ P) := Ideal.Quotient.field P
    let e : (integralClosureOver u).toSubring →+* integralClosureOver u ⧸ P := (Ideal.Quotient.mk P).comp ι
    let e' : (integralClosureOver u).toSubring →+* integralClosureOver u ⧸ P :=
      (Ideal.Quotient.mk P).comp ((powActRingHom hu τ a).comp ι)
    have hMem : rationalVariable k ∈ kerFixedField χ := mem_kerFixedField_of_fixed fun g => (mem_galois_subgroup_spec g.2).1
    have hh : ∀ σ : algClosureRatFunc k ≃ₐ[kerFixedField χ] algClosureRatFunc k, ∀ x ∈ (integralClosureOver u).toSubring,
        σ x ∈ (integralClosureOver u).toSubring :=
      fun σ x hx => map_mem_integralClosure_of_fixed (g := σ.restrictScalars k) (map_coord_or_inv_eq_self hu (σ.commutes ⟨rationalVariable k, hMem⟩)) hx
    obtain ⟨σ, hσ⟩ := hconj (kerFixedField χ) (algClosureRatFunc k) (integralClosureOver u ⧸ P) (integralClosureOver u).toSubring hh e e' (by
      intro x c hxc
      have hxL : x.1 ∈ kerFixedField χ := by rw [hxc]; exact c.2
      refine Ideal.Quotient.eq.mpr ?_
      have := P.neg_mem (hA (ι x) hxL)
      rwa [neg_sub] at this)
    obtain ⟨n, hn1, hnSpec⟩ := exists_ker_eq_aut hunr σ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : fixingGroupOverT s, ρ = τ ^ a.val * n⁻¹ := ⟨_, rfl⟩
    have hMemSub := hFixed ρ.1 ρ.2
    have hSubMem : ∀ x : integralClosureOver u, (⟨ρ.1 x, hMemSub x x.2⟩ : integralClosureOver u) - x ∈ P := by
      intro x
      have hx' : (n⁻¹ : fixingGroupOverT s).1 x.1 ∈ integralClosureOver u := hFixed _ (n⁻¹).2 _ x.2
      have h1 := Ideal.Quotient.eq.mp (hσ ⟨_, hx'⟩)
      have e1 : powActRingHom hu τ a (ι ⟨_, hx'⟩) = ⟨ρ.1 x, hMemSub x x.2⟩ :=
        Subtype.ext (by simp only [powActRingHom, powAct, ι, hρ, Subgroup.coe_mul, AlgEquiv.mul_apply]; rfl)
      have e2 : ι ⟨σ ((n⁻¹ : fixingGroupOverT s).1 x.1), hh σ _ hx'⟩ = x := Subtype.ext (by
        show σ _ = x.1
        rw [← hnSpec, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      have h2 : powActRingHom hu τ a (ι ⟨_, hx'⟩) - ι ⟨σ ((n⁻¹ : fixingGroupOverT s).1 x.1), hh σ _ hx'⟩ ∈ P := h1
      rwa [e1, e2] at h2
    have hcong := inertia_of_sub_mem_maximal P hO (g := ρ.1) hMemSub hSubMem
    have hAlgMapMem : ∀ c : k, algebraMap k (algClosureRatFunc k) c ∈ integralClosureOver u := fun c =>
      isIntegral_algebraMap (R := Algebra.adjoin k {u})
        (x := ⟨algebraMap k _ c, (Algebra.adjoin k {u}).algebraMap_mem c⟩)
    have hc : ∀ c : k, algebraMap k (algClosureRatFunc k) c ∈ O := fun c =>
      (hO.1 _).mpr ⟨⟨algebraMap k _ c, hAlgMapMem c⟩, 1, h1P, by simp⟩
    have h := hunr.2 ρ O hc hcong
    apply ha0
    rw [hρ, map_mul, map_inv, hn1, inv_one, mul_one, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val] at h
    simpa using h
  · have hB : ∀ a : ZMod p, ∃ x : integralClosureOver u, x.1 ∈ kerFixedField χ ∧ (a ≠ 0 → powActRingHom hu τ a x - x ∉ P) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, one_mem _, fun h => (h ha).elim⟩
      · by_contra hNonzero
        exact hA ⟨a, ha, fun x hx => by by_contra h; exact hNonzero ⟨x, hx, fun _ => h⟩⟩
    choose x hxL hxP using hB
    choose c hCastAlg hSubMem12 using fun a => hres (powActRingHom hu τ a (x a))
    obtain ⟨z, hz⟩ : ∃ z : integralClosureOver u, z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (x a - c a) :=
      ⟨_, rfl⟩
    have hFixedC : ∀ a b : ZMod p, powActRingHom hu τ b (c a) = c a := fun a b =>
      Subtype.ext ((mem_galois_subgroup_spec (τ ^ b.val).2).2.2 _ (hCastAlg a))
    have hcMem : ∀ a, (c a).1 ∈ kerFixedField χ := fun a => mem_kerFixedField_of_fixed fun g => (mem_galois_subgroup_spec g.2).2.2 _ (hCastAlg a)
    have hzMem37 : z.1 ∈ kerFixedField χ := by
      have hzEq : z.1 = ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((x a).1 - (c a).1) := by
        rw [hz]; exact map_prod (integralClosureOver u).val (fun a => x a - c a) _
      rw [hzEq]
      exact prod_mem fun a _ => sub_mem (hxL a) (hcMem a)
    have hsum := hP z hzMem37
    have hPowActMem : ∀ b ∈ Finset.univ.erase (0 : ZMod p), powActRingHom hu τ b z ∈ P := by
      intro b hb
      have ht : powActRingHom hu τ b z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (powActRingHom hu τ b (x a) - c a) := by
        rw [hz]
        exact (map_prod (powActRingHom hu τ b).toMonoidHom _ _).trans
          (Finset.prod_congr rfl fun a _ => by
            show powActRingHom hu τ b (x a - c a) = _
            rw [RingHom.map_sub, hFixedC])
      rw [ht, ← Finset.mul_prod_erase _ _ hb]
      exact P.mul_mem_right _ (hSubMem12 b)
    have h0 : powActRingHom hu τ 0 z = z := Subtype.ext (by
      show (τ ^ (0 : ZMod p).val : fixingGroupOverT s).1 z.1 = z.1
      rw [ZMod.val_zero, pow_zero]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0] at hsum
    have hzMem2 : z ∈ P := by
      have := P.sub_mem hsum (Ideal.sum_mem _ hPowActMem)
      rwa [add_sub_cancel_right] at this
    rw [hz] at hzMem2
    obtain ⟨a, ha, haMem⟩ := Ideal.IsPrime.prod_mem_iff.mp hzMem2
    apply hxP a (Finset.ne_of_mem_erase ha)
    have := P.sub_mem (hSubMem12 a) haMem
    rwa [sub_sub_sub_cancel_right] at this

lemma exists_integral_trace_one (hconj : GaloisActsTransitivelyOnLifts) (hloc : ValuationAtMaximalIdeal) [Fact p.Prime] [CharP k p]
    {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} {u : algClosureRatFunc k} (hu : u = rationalVariable k ∨ u = (rationalVariable k)⁻¹)
    (hunr : IsUnramifiedCharacter χ) {τ : fixingGroupOverT s} (hτ : χ τ = Multiplicative.ofAdd 1) :
    ∃ z ∈ integralClosureOver u, z ∈ kerFixedField χ ∧ ∑ a : ZMod p, powAct τ z a = 1 := by
  by_contra hNonzero
  have h1 : (1 : invariantSubalgebra s hu) ∉ traceIdeal hu χ τ := by
    intro h
    obtain ⟨z, hz, h⟩ : ∃ z : integralClosureOver u, z.1 ∈ kerFixedField χ ∧
        ∑ b : ZMod p, powActRingHom hu τ b z = (1 : invariantSubalgebra s hu).1 := h
    refine hNonzero ⟨z.1, z.2, hz, ?_⟩
    have := congrArg Subtype.val h
    simpa [powActRingHom] using this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
  have : Algebra.IsIntegral (invariantSubalgebra s hu) (integralClosureOver u) := by
    constructor; intro x
    obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {u}) x
    refine ⟨f.map (algebraMap (Algebra.adjoin k {u}) (invariantSubalgebra s hu)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hfx
  obtain ⟨P, hP, hComap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (fun r hr => by
      have : (r : integralClosureOver u) = 0 := hr
      rw [show r = 0 from Subtype.ext this]; exact zero_mem _)
  refine not_trace_subset_maximal hconj hloc hu hunr hτ P fun z hz => ?_
  have hr : ∀ g : fixingGroupOverT s,
      g.1 (∑ b : ZMod p, powActRingHom hu τ b z).1 = (∑ b : ZMod p, powActRingHom hu τ b z).1 := by
    intro g
    have hs : (∑ b : ZMod p, powActRingHom hu τ b z).1 = ∑ b : ZMod p, powAct τ z.1 b := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hs, map_sum]
    simp only [apply_powAct_eq_add hτ hz]
    exact Fintype.sum_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  have hmem : (⟨∑ b : ZMod p, powActRingHom hu τ b z, hr⟩ : invariantSubalgebra s hu) ∈ traceIdeal hu χ τ := ⟨z, hz, rfl⟩
  have := hIm hmem
  rw [← hComap] at this
  exact this

lemma exists_artin_schreier_integral_solution (hconj : GaloisActsTransitivelyOnLifts) (hloc : ValuationAtMaximalIdeal) [Fact p.Prime] [CharP k p]
    {χ : fixingGroupOverT s →* Multiplicative (ZMod p)} {u : algClosureRatFunc k} (hu : u = rationalVariable k ∨ u = (rationalVariable k)⁻¹)
    (hunr : IsUnramifiedCharacter χ) :
    ∃ y ∈ integralClosureOver u, ∀ σ : fixingGroupOverT s, σ.1 y - y = ((χ σ).toAdd.val : ℕ) := by
  have : CharP (algClosureRatFunc k) p := charP_of_injective_algebraMap (algebraMap k (algClosureRatFunc k)).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases hTrivial5 : ∀ g, χ g = 1
  · exact ⟨0, zero_mem _, fun σ => by simp [hTrivial5 σ]⟩
  simp only [not_forall] at hTrivial5
  obtain ⟨gen, hg0⟩ := hTrivial5
  have ha : Multiplicative.toAdd (χ gen) ≠ 0 := fun h =>
    hg0 (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨τ, hτ⟩ : ∃ τ, χ τ = Multiplicative.ofAdd 1 := by
    refine ⟨gen ^ (Multiplicative.toAdd (χ gen))⁻¹.val, ?_⟩
    rw [map_pow]
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd (χ gen))⁻¹.val • Multiplicative.toAdd (χ gen)) = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  obtain ⟨z, hzMem, hzMem37, hT⟩ := exists_integral_trace_one hconj hloc hu hunr hτ
  let c : ZMod p →+* algClosureRatFunc k := ZMod.castHom dvd_rfl (algClosureRatFunc k)
  refine ⟨-∑ a : ZMod p, c a * powAct τ z a, ?_, fun σ => ?_⟩
  · refine neg_mem (Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [ZMod.castHom_apply, ← ZMod.natCast_val]; exact Subalgebra.natCast_mem _ _
    · exact map_mem_integralClosure_of_fixed (map_coord_or_inv_eq_self hu (mem_galois_subgroup_spec (τ ^ a.val).2).1) hzMem
  · set j := Multiplicative.toAdd (χ σ)
    rw [map_neg, map_sum]
    simp only [map_mul, apply_powAct_eq_add hτ hzMem37]
    have hc : ∀ a, σ.1 (c a) = c a := fun a => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
    simp only [hc]
    have hSumShift : ∑ a : ZMod p, c a * powAct τ z (j + a) = ∑ b : ZMod p, c (b - j) * powAct τ z b :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => by simp)
    rw [hSumShift, ZMod.natCast_val]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    change _ = c j
    ring

end integral_artin_schreier

theorem integral_artin_schreier : ArtinSchreierLiftReduction := by
  intro hconj hloc k _ p _ _ s χ u hu hunr
  exact integral_artin_schreier.exists_artin_schreier_integral_solution hconj hloc hu hunr

end ArithmeticCore.AbelianHeights2.Semiabelian2
