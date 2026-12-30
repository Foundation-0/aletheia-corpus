import Mathlib

noncomputable section

open scoped NumberField NNReal Matrix MatrixGroups
open IsDedekindDomain

namespace MainClauses.ShtukasOverIntegers

universe u

abbrev Forms (K : Type*) [Field K] (n : ℕ) := Module.Dual K (Fin n → K)

structure JetFiltration (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  W : ℕ → Submodule K (Forms K n)
  antitone : Antitone W
  W_zero : W 0 = ⊤
  eventually_bot : ∃ N, ∀ j, N ≤ j → W j = ⊥

namespace JetFiltration

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem ext' {A B : JetFiltration K n} (h : ∀ j, A.W j = B.W j) : A = B := by
  cases A
  cases B
  congr 1
  exact funext h

def steps (U : Submodule K (Forms K n)) : ℕ → Submodule K (Forms K n)
  | 0 => ⊤
  | 1 => U
  | _ + 2 => ⊥

def ofSubspace (U : Submodule K (Forms K n)) : JetFiltration K n where
  W := steps U
  antitone := antitone_nat_of_succ_le fun j =>
    match j with
    | 0 => le_top
    | 1 => bot_le
    | _ + 2 => bot_le
  W_zero := rfl
  eventually_bot := ⟨2, fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl⟩

instance instZero : Zero (JetFiltration K n) := ⟨ofSubspace ⊥⟩

def c (A : JetFiltration K n) : ℕ := ∑ᶠ j : ℕ, Module.finrank K (A.W (j + 1))

def IsOrderOne (A : JetFiltration K n) : Prop := A.W 2 = ⊥

def extendForm (O : Type*) [CommRing O] [Algebra K O] (ℓ : Forms K n) : (Fin n → O) →ₗ[O] O :=
  ∑ i : Fin n, algebraMap K O (ℓ (Pi.single i 1)) • (LinearMap.proj i : (Fin n → O) →ₗ[O] O)

def reesLattice (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra K O]
    (A : JetFiltration K n) : Submodule O (Fin n → O) :=
  ⨅ j : ℕ, ⨅ ℓ ∈ A.W j, Submodule.comap (extendForm O ℓ) (IsLocalRing.maximalIdeal O ^ j : Ideal O)

def d (A B : JetFiltration K n) (i j : ℕ) : ℕ :=
  Module.finrank K (A.W i ⊓ B.W j : Submodule K (Forms K n))

def m (A B : JetFiltration K n) (i j : ℕ) : ℤ :=
  (d A B i j : ℤ) - d A B (i + 1) j - d A B i (j + 1) + d A B (i + 1) (j + 1)

def pos (A B : JetFiltration K n) : Multiset ℤ :=
  ∑ᶠ p : ℕ × ℕ, Multiset.replicate (m A B p.1 p.2).toNat ((p.2 : ℤ) - (p.1 : ℤ))

def comp (A : JetFiltration K n) (γ : (Fin n → K) ≃ₗ[K] (Fin n → K)) : JetFiltration K n where
  W j := (A.W j).map γ.dualMap.toLinearMap
  antitone _ _ h := Submodule.map_mono (A.antitone h)
  W_zero := by rw [A.W_zero, Submodule.map_top, LinearEquiv.range]
  eventually_bot := by
    obtain ⟨N, hN⟩ := A.eventually_bot
    exact ⟨N, fun j hj => by rw [hN j hj, Submodule.map_bot]⟩

theorem zero_comp (γ : (Fin n → K) ≃ₗ[K] (Fin n → K)) : (0 : JetFiltration K n).comp γ = 0 :=
  ext' fun j =>
    match j with
    | 0 => ((0 : JetFiltration K n).comp γ).W_zero
    | 1 => Submodule.map_bot _
    | _ + 2 => Submodule.map_bot _

end JetFiltration

def typeDeg (l : Multiset ℤ) : ℤ := l.sum

def toFrac (O B : Type*) [CommRing O] [Field B] [Algebra O B] {n : ℕ}
    (M : Submodule O (Fin n → O)) : Submodule O (Fin n → B) :=
  M.map ((Algebra.linearMap O B).compLeft (Fin n))

def IsInv (O B : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field B]
    [Algebra O B] [IsFractionRing O B] {n : ℕ} (M M' : Submodule O (Fin n → B))
    (l : Multiset ℤ) : Prop :=
  ∃ (t : O) (e : Module.Basis (Fin n) B (Fin n → B)) (a : Fin n → ℤ),
    Irreducible t ∧ Finset.univ.val.map a = l ∧ M = Submodule.span O (Set.range e) ∧
      M' = Submodule.span O (Set.range fun k => (algebraMap O B t ^ a k) • e k)

abbrev PositiveReals := {μ : ℝ // 0 < μ}

def lebesgue : MeasureTheory.Measure PositiveReals :=
  MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume

structure CutsIntoBands {X : Type*} [Zero X] (C : Finset PositiveReals) (T : PositiveReals → X) : Prop where
  const : ∀ μ ν, (∀ x ∈ C, x < μ ↔ x < ν) → T μ = T ν
  below : ∀ μ, (∀ x ∈ C, μ ≤ x) → T μ = 0
  above : ∀ μ, (∀ x ∈ C, x < μ) → T μ = 0

structure BandFunction (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  T : PositiveReals → JetFiltration K n
  bands : ∃ C, CutsIntoBands C T

namespace BandFunction

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

instance instZero : Zero (BandFunction K n) :=
  ⟨⟨fun _ => 0, ∅, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem existsUnique_right (T : BandFunction K n) (c : PositiveReals) :
    ∃! A : JetFiltration K n, ∃ c', c < c' ∧ ∀ μ, c < μ → μ ≤ c' → T.T μ = A := by
  obtain ⟨C, hC⟩ := T.bands
  have hgap : ∃ c', c < c' ∧ ∀ x ∈ C, c < x → c' ≤ x := by
    by_cases h : (C.filter fun x => c < x).Nonempty
    · obtain ⟨y, hy, hmin⟩ := (C.filter fun x => c < x).exists_min_image id h
      exact ⟨y, (Finset.mem_filter.1 hy).2, fun x hx hcx =>
        hmin x (Finset.mem_filter.2 ⟨hx, hcx⟩)⟩
    · refine ⟨⟨c.1 + 1, add_pos c.2 one_pos⟩, Subtype.coe_lt_coe.1 (lt_add_one c.1), ?_⟩
      exact fun x hx hcx => absurd ⟨x, Finset.mem_filter.2 ⟨hx, hcx⟩⟩ h
  obtain ⟨c', hcc', hc'⟩ := hgap
  have key : ∀ μ, c < μ → μ ≤ c' → T.T μ = T.T c' := fun μ h₁ h₂ =>
    hC.const μ c' fun x hx =>
      ⟨fun h => h.trans_le h₂, fun h => (not_lt.1 fun hcx => (hc' x hx hcx).not_gt h).trans_lt h₁⟩
  refine ⟨T.T c', ⟨c', hcc', key⟩, ?_⟩
  rintro A ⟨c'', hcc'', hA⟩
  have hm : c < min c' c'' := lt_min hcc' hcc''
  rw [← hA _ hm (min_le_right _ _), key _ hm (min_le_left _ _)]

def right (T : BandFunction K n) (c : PositiveReals) : JetFiltration K n :=
  (T.existsUnique_right c).exists.choose

def legs (T : BandFunction K n) : Set PositiveReals := {c | T.T c ≠ T.right c}

def type (T : BandFunction K n) (c : PositiveReals) : Multiset ℤ := (T.T c).pos (T.right c)

def rk (T : BandFunction K n) : ℝ := ∫ μ : PositiveReals, ((T.T μ).c : ℝ) / μ.1 ∂lebesgue

def wt (T : BandFunction K n) : ℝ := ∫ μ : PositiveReals, ((T.T μ).c : ℝ) ∂lebesgue

def dilateBandFunction (t : PositiveReals) (T : BandFunction K n) : BandFunction K n where
  T μ := T.T (μ / t)
  bands := by
    classical
    obtain ⟨C, hC⟩ := T.bands
    refine ⟨C.image (· * t), fun μ ν h => hC.const _ _ fun x hx => ?_,
      fun μ h => hC.below _ fun x hx => ?_, fun μ h => hC.above _ fun x hx => ?_⟩
    · rw [lt_div_iff_mul_lt, lt_div_iff_mul_lt]
      exact h _ (Finset.mem_image_of_mem _ hx)
    · rw [div_le_iff_le_mul]
      exact h _ (Finset.mem_image_of_mem _ hx)
    · rw [lt_div_iff_mul_lt]
      exact h _ (Finset.mem_image_of_mem _ hx)

open Classical in
def update (T : BandFunction K n) (b a : PositiveReals) (A : JetFiltration K n) : BandFunction K n where
  T μ := if b < μ ∧ ¬ a < μ then A else T.T μ
  bands := by
    obtain ⟨C, hC⟩ := T.bands
    have hb : b ∈ insert b (insert a C) := Finset.mem_insert_self _ _
    have ha : a ∈ insert b (insert a C) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hx : ∀ x ∈ C, x ∈ insert b (insert a C) := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    refine ⟨insert b (insert a C), fun μ ν h => ?_, fun μ h => ?_, fun μ h => ?_⟩
    · exact if_congr (and_congr (h b hb) (not_congr (h a ha))) rfl
        (hC.const μ ν fun x hxC => h x (hx x hxC))
    · exact (ite_eq_right fun h' => (h b hb).not_gt h'.1).trans
        (hC.below μ fun x hxC => h x (hx x hxC))
    · exact (ite_eq_right fun h' => h'.2 (h a ha)).trans (hC.above μ fun x hxC => h x (hx x hxC))

def CanMove (T : BandFunction K n) (c c' : PositiveReals) : Prop :=
  c ∈ T.legs ∧ ∀ x ∈ T.legs, (x < c → x < c') ∧ (c < x → c' < x)

def moveLeg (T : BandFunction K n) (c c' : PositiveReals) (_h : T.CanMove c c') : BandFunction K n :=
  (T.update c c' (T.T c)).update c' c (T.right c)

def comp (T : BandFunction K n) (γ : (Fin n → K) ≃ₗ[K] (Fin n → K)) : BandFunction K n where
  T μ := (T.T μ).comp γ
  bands := by
    obtain ⟨C, hC⟩ := T.bands
    refine ⟨C, fun μ ν h => ?_, fun μ h => ?_, fun μ h => ?_⟩
    · exact congrArg (fun A => JetFiltration.comp A γ) (hC.const μ ν h)
    · exact (congrArg (fun A => JetFiltration.comp A γ) (hC.below μ h)).trans
        (JetFiltration.zero_comp γ)
    · exact (congrArg (fun A => JetFiltration.comp A γ) (hC.above μ h)).trans
        (JetFiltration.zero_comp γ)

def IsOrderOne (T : BandFunction K n) : Prop := ∀ μ, (T.T μ).IsOrderOne

def IsSimple (T : BandFunction K n) : Prop :=
  ∃ b a : PositiveReals, b < a ∧ T.legs = {b, a} ∧ T.type b = 1 ::ₘ Multiset.replicate (n - 1) 0

def bar (α : Forms K n) (b a : PositiveReals) : BandFunction K n :=
  (0 : BandFunction K n).update b a (JetFiltration.ofSubspace (K ∙ α))

structure IsBars (T : BandFunction K n) {r : ℕ} (α : Fin r → Forms K n) (b a : Fin r → PositiveReals) :
    Prop where
  orderOne : T.IsOrderOne
  lt : ∀ l, b l < a l
  lower_leg : ∀ l, b l ∈ T.legs
  upper_leg : ∀ l, a l ∈ T.legs
  span : ∀ μ ν, μ ≤ ν →
    ⨅ ξ ∈ Set.Icc μ ν, (T.T ξ).W 1 = Submodule.span K (α '' {l | b l < μ ∧ ν ≤ a l})
  direct : ∀ μ ν, μ ≤ ν → LinearIndepOn K α {l | b l < μ ∧ ν ≤ a l}

def IsBarcode (T : BandFunction K n) (s : Multiset (PositiveReals × PositiveReals)) : Prop :=
  ∃ (r : ℕ) (α : Fin r → Forms K n) (b a : Fin r → PositiveReals),
    T.IsBars α b a ∧ Finset.univ.val.map (fun l => (b l, a l)) = s

end BandFunction

structure ShtukaCondition {K : Type*} [Field K] [CharZero K] {n m : ℕ} (𝒯 : Subgroup PositiveReals)
    (T : PositiveReals → JetFiltration K n) (a : Fin m → PositiveReals) (l : Fin m → Multiset ℤ) : Prop where
  dense : Dense (𝒯 : Set PositiveReals)
  compact : ∃ x y : PositiveReals, ∀ μ, μ ∉ Set.Icc x y → T μ = 0
  left_const : ∀ μ, ∃ ν, ν < μ ∧ ∀ ξ ∈ Set.Ioc ν μ, T ξ = T μ
  strictMono : StrictMono a
  type_ne : ∀ i, l i ≠ Multiset.replicate n 0
  modification : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ 𝒯, 1 < t.1 → t.1 < 1 + ε →
    (∀ μ, (∀ i, μ ∉ Set.Ioc (a i) (t * a i)) → T (μ / t) = T μ) ∧
      ∀ i, ∀ μ ∈ Set.Ioc (a i) (t * a i), (T (μ / t)).pos (T μ) = l i

abbrev Qbar := AlgebraicClosure ℚ

abbrev Adele := NumberField.AdeleRing (𝓞 ℚ) ℚ

abbrev FinAdele := FiniteAdeleRing (𝓞 ℚ) ℚ

def finPart : Adele →+* FinAdele := RingHom.snd (NumberField.InfiniteAdeleRing ℚ) FinAdele

def realPart : Adele →+* ℝ :=
  (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
    ((Pi.evalRingHom (fun v : NumberField.InfinitePlace ℚ => v.Completion) Rat.infinitePlace).comp
      (RingHom.fst (NumberField.InfiniteAdeleRing ℚ) FinAdele))

def ProfiniteIntegers : Subring FinAdele where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 ℚ), x v ∈ v.adicCompletionIntegers ℚ}
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  one_mem' v := one_mem (v.adicCompletionIntegers ℚ)
  add_mem' hx hy v := add_mem (hx v) (hy v)
  zero_mem' v := zero_mem (v.adicCompletionIntegers ℚ)
  neg_mem' hx v := neg_mem (hx v)

def ideleNorm (x : Adeleˣ) : ℝ := |realPart x| * ‖finPart x‖

variable {n : ℕ}

def StandardMaximalCompact (n : ℕ) : Subgroup (GL (Fin n) Adele) :=
  Subgroup.comap (Matrix.GeneralLinearGroup.map realPart)
      (Matrix.orthogonalGroup (Fin n) ℝ).units ⊓
    Subgroup.comap (Matrix.GeneralLinearGroup.map finPart)
      (Matrix.GeneralLinearGroup.map (n := Fin n) ProfiniteIntegers.subtype).range

def applyRat (g : GL (Fin n) Adele) : (Fin n → ℚ) →+ (Fin n → Adele) :=
  (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) Adele)).toAddMonoidHom.comp
    ((algebraMap ℚ Adele).toAddMonoidHom.compLeft (Fin n))

def lattice (g : GL (Fin n) Adele) : AddSubgroup (Fin n → ℚ) :=
  AddSubgroup.comap (applyRat g)
    (AddSubgroup.pi Set.univ fun _ => (ProfiniteIntegers.comap finPart).toAddSubgroup)

def box (g : GL (Fin n) Adele) : Set (Fin n → ℝ) :=
  {x | ∑ i, (((g : Matrix (Fin n) (Fin n) Adele).map realPart *ᵥ x) i) ^ 2 ≤ 1}

def density (g : GL (Fin n) Adele) : ℝ := (ideleNorm (Matrix.GeneralLinearGroup.det g))⁻¹

def ratAut (γ : GL (Fin n) ℚ) : (Fin n → Qbar) ≃ₗ[Qbar] (Fin n → Qbar) :=
  (Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.map (algebraMap ℚ Qbar) γ)).toLinearEquiv

structure FramedDatum (n : ℕ) where
  g : GL (Fin n) Adele
  T : BandFunction Qbar n

namespace FramedDatum

def mulRat (x : FramedDatum n) (γ : GL (Fin n) ℚ) : FramedDatum n :=
  ⟨x.g * Matrix.GeneralLinearGroup.map (algebraMap ℚ Adele) γ, x.T.comp (ratAut γ)⟩

def adelicMul (h : GL (Fin n) Adele) (x : FramedDatum n) : FramedDatum n := ⟨h * x.g, x.T⟩

def Iso (x y : FramedDatum n) : Prop := ∃ γ : GL (Fin n) ℚ, y = x.mulRat γ

def SameOrbit (U : Subgroup (GL (Fin n) Adele)) (x y : FramedDatum n) : Prop :=
  ∃ u ∈ U, ∃ γ : GL (Fin n) ℚ, y = adelicMul u (x.mulRat γ)

def deg (x : FramedDatum n) : ℝ := Real.log (density x.g) - x.T.rk

def dilateFramed (t : PositiveReals) (x : FramedDatum n) : FramedDatum n := ⟨x.g, x.T.dilateBandFunction t⟩

def IsSimple (x : FramedDatum n) : Prop := x.T.IsSimple

def simple (g : GL (Fin n) Adele) (α : Forms Qbar n) (b a : PositiveReals) (_hα : α ≠ 0) (_hba : b < a) :
    FramedDatum n :=
  ⟨g, BandFunction.bar α b a⟩

end FramedDatum

def IsoClass (n : ℕ) := Quot (FramedDatum.Iso (n := n))

def FramedDatumOrbit (n : ℕ) := Quot (FramedDatum.SameOrbit (StandardMaximalCompact n))

section NumberField

variable {F : Type*} [Field F] [NumberField F] (ρ : F →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ)

def linearFrames : Subgroup (GL (Fin n) Adele) :=
  (Submonoid.centralizer (Set.range fun x : F => (ρ x).map (algebraMap ℚ Adele))).units

def dualMult (x : F) : Module.End Qbar (Forms Qbar n) :=
  (Matrix.toLin' ((ρ x).map (algebraMap ℚ Qbar))).dualMap

def tauPart (τ : F →+* Qbar) : Submodule Qbar (Forms Qbar n) :=
  ⨅ x : F, (dualMult ρ x).eigenspace (τ x)

def JetFiltration.tauStep (A : JetFiltration Qbar n) (τ : F →+* Qbar) (j : ℕ) :
    Submodule Qbar (Forms Qbar n) :=
  A.W j ⊓ tauPart ρ τ

def FramedDatum.IsOver (x : FramedDatum n) : Prop :=
  x.g ∈ linearFrames ρ ∧ ∀ μ j (y : F), ∀ ℓ ∈ (x.T.T μ).W j, dualMult ρ y ℓ ∈ (x.T.T μ).W j

def BandFunction.D (T : BandFunction Qbar n) (τ : F →+* Qbar) (μ : PositiveReals) : ℕ :=
  sSup {j | JetFiltration.tauStep ρ (T.T μ) τ j ≠ ⊥}

variable (F) in
def integralAdeles : Subring (FiniteAdeleRing (𝓞 F) F) where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 F), x v ∈ v.adicCompletionIntegers F}
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  one_mem' v := one_mem (v.adicCompletionIntegers F)
  add_mem' hx hy v := add_mem (hx v) (hy v)
  zero_mem' v := zero_mem (v.adicCompletionIntegers F)
  neg_mem' hx v := neg_mem (hx v)

def archPart (v : NumberField.InfinitePlace F) : NumberField.AdeleRing (𝓞 F) F →+* ℂ :=
  (NumberField.InfinitePlace.Completion.extensionEmbedding v).comp
    ((Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) v).comp
      (RingHom.fst (NumberField.InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))

variable (F) in
def finitePart : NumberField.AdeleRing (𝓞 F) F →+* FiniteAdeleRing (𝓞 F) F :=
  RingHom.snd (NumberField.InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)

variable (F) in
def maximalCompact (k : ℕ) : Subgroup (GL (Fin k) (NumberField.AdeleRing (𝓞 F) F)) :=
  (⨅ v : NumberField.InfinitePlace F, Subgroup.comap (Matrix.GeneralLinearGroup.map (archPart v))
      (Matrix.unitaryGroup (Fin k) ℂ).units) ⊓
    Subgroup.comap (Matrix.GeneralLinearGroup.map (finitePart F))
      (Matrix.GeneralLinearGroup.map (n := Fin k) (integralAdeles F).subtype).range

end NumberField

structure Profiles (F V : Type*) [Field F] [CharZero F] [AddCommGroup V] [Module F V] where
  carrier : Set (V → ℝ≥0)
  sup_mem : ∀ φ ∈ carrier, ∀ ψ ∈ carrier, φ ⊔ ψ ∈ carrier
  add_mem : ∀ φ ∈ carrier, ∀ ψ ∈ carrier, φ + ψ ∈ carrier
  comp_mem : ∀ φ ∈ carrier, ∀ c : F, c ≠ 0 → (fun u => φ (c • u)) ∈ carrier
  mass : carrier → ℝ≥0

abbrev NonzeroForm (F : Type*) [Field F] (m : ℕ) := {ℓ : Fin m → F // ℓ ≠ 0}

structure DivisionRules {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    (Pr : Profiles F V) (𝓛 : ℕ → Type u) [∀ m, Lattice (𝓛 m)] [∀ m, OrderBot (𝓛 m)]
    [∀ m, IsModularLattice (𝓛 m)] where
  act : ∀ m, Equiv.Perm (Fin m) →* (𝓛 m ≃o 𝓛 m)
  P : ∀ {m}, Fin m → ℝ≥0 → 𝓛 m
  Fil : ∀ m, ℝ≥0 → 𝓛 m
  K : ∀ {m}, NonzeroForm F m → Pr.carrier → 𝓛 m
  P_mono : ∀ {m} (i : Fin m), Monotone (P i)
  Fil_mono : ∀ m, Monotone (Fil m)
  act_P : ∀ {m} (σ : Equiv.Perm (Fin m)) i v, act m σ (P i v) = P (σ i) v
  act_Fil : ∀ {m} (σ : Equiv.Perm (Fin m)) s, act m σ (Fil m s) = Fil m s
  act_K : ∀ {m} (σ : Equiv.Perm (Fin m)) (ℓ ℓ₁ : NonzeroForm F m) φ,
    ℓ₁.1 = ℓ.1 ∘ σ.symm → act m σ (K ℓ φ) = K ℓ₁ φ
  S0 : ∀ {m} (ℓ : NonzeroForm F m) (c : F) (hc : c ≠ 0) (φ : Pr.carrier),
    K ⟨c • ℓ.1, smul_ne_zero hc ℓ.2⟩ φ = K ℓ ⟨fun u => φ.1 (c • u), Pr.comp_mem _ φ.2 c hc⟩
  S1_inf : ∀ {m} (i : Fin m) (ℓ : NonzeroForm F m), ℓ.1 i ≠ 0 → ∀ φ s,
    P i (Pr.mass φ) ⊓ (K ℓ φ ⊓ Fil m s) = ⊥
  S1_sup : ∀ {m} (i : Fin m) (ℓ : NonzeroForm F m), ℓ.1 i ≠ 0 → ∀ φ s,
    (P i (Pr.mass φ) ⊓ Fil m s) ⊔ (K ℓ φ ⊓ Fil m s) = Fil m s
  S1_split : ∀ {m} (i : Fin m) (ℓ ℓ' : NonzeroForm F m), ℓ.1 i ≠ 0 → ℓ'.1 i = 0 → ∀ φ χ s,
    K ℓ' χ ⊓ Fil m s = (K ℓ' χ ⊓ P i (Pr.mass φ) ⊓ Fil m s) ⊔ (K ℓ' χ ⊓ K ℓ φ ⊓ Fil m s)
  S2 : ∀ {m} (ℓ : NonzeroForm F m) (φ ψ : Pr.carrier),
    K ℓ ⟨φ.1 ⊔ ψ.1, Pr.sup_mem _ φ.2 _ ψ.2⟩ = K ℓ φ ⊓ K ℓ ψ
  S3 : ∀ {m} (i : Fin m) (ℓ ℓ' ℓ₁ : NonzeroForm F m), ℓ.1 i ≠ 0 → ℓ'.1 i = 0 → ℓ₁.1 = ℓ.1 + ℓ'.1 →
    ∀ φ φ' ψ χ : Pr.carrier,
      (∀ u u', 0 < φ.1 u → 0 < φ'.1 u' → φ.1 u + φ'.1 u' ≤ ψ.1 (u + u')) → ∀ s,
        K ℓ₁ ψ ⊓ K ℓ' χ ⊓ Fil m s ≤
          (K ℓ φ ⊓ Fil m s) ⊔ (K ℓ' ⟨φ'.1 + χ.1, Pr.add_mem _ φ'.2 _ χ.2⟩ ⊓ Fil m s)

structure Sites (F V K : Type*) [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Field K] where
  τ : F →+* K
  α : V →ₛₗ[τ] K
  injective : Function.Injective α

section Polynomials

variable {F V K : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] [Field K] {m : ℕ}

def natMass (ν : V →₀ ℕ) : ℕ := ν.sum fun _ k => k

def Sites.omega (S : Sites F V K) (ℓ : NonzeroForm F m) (ν : V →₀ ℕ) : MvPolynomial (Fin m) K :=
  ν.prod fun t k =>
    (∑ i, MvPolynomial.C (S.τ (ℓ.1 i)) * MvPolynomial.X i - MvPolynomial.C (S.α t)) ^ k

def Sites.ideal (S : Sites F V K) (ℓ : NonzeroForm F m) (ν : V →₀ ℕ) :
    Submodule K (MvPolynomial (Fin m) K) :=
  (Ideal.span {S.omega ℓ ν}).restrictScalars K

variable (K) in
def degreeLT (i : Fin m) (v : ℝ≥0) : Submodule K (MvPolynomial (Fin m) K) :=
  MvPolynomial.restrictSupport K {e | (e i : ℝ≥0) < v}

variable (K m) in
def totalDegreeLT (s : ℝ≥0) : Submodule K (MvPolynomial (Fin m) K) :=
  MvPolynomial.restrictSupport K {e | ((∑ i, e i : ℕ) : ℝ≥0) < s}

end Polynomials

section FarPoint

variable (g : GL (Fin n) Adele) (α : Forms Qbar n) (b a : PositiveReals) (N : ℕ+) {m : ℕ}

def farSites (hα : Function.Injective fun t : Fin n → ℚ => α fun i => algebraMap ℚ Qbar (t i)) :
    Sites ℚ (Fin n → ℚ) Qbar where
  τ := algebraMap ℚ Qbar
  α :=
    { toFun := fun t => α fun i => algebraMap ℚ Qbar (t i)
      map_add' := fun s t => by
        rw [← map_add]
        congr 1
        funext i
        exact map_add (algebraMap ℚ Qbar) _ _
      map_smul' := fun c t => by
        rw [← map_smul]
        congr 1
        funext i
        exact map_mul (algebraMap ℚ Qbar) _ _ }
  injective := hα

def farMult (φ : (Fin n → Adele) → ℝ≥0) (t : Fin n → ℚ) : ℕ :=
  ⌊b.1 * (φ (applyRat g t) : ℝ) * ((N : ℕ) : ℝ)⌋₊

def farIdeal (hα : Function.Injective fun t : Fin n → ℚ => α fun i => algebraMap ℚ Qbar (t i))
    (ℓ : NonzeroForm ℚ m) (φ : (Fin n → Adele) → ℝ≥0)
    (hφ : (Function.support (farMult g b N φ)).Finite) :
    Submodule Qbar (MvPolynomial (Fin m) Qbar) :=
  (farSites α hα).ideal ℓ (Finsupp.ofSupportFinite _ hφ)

def farUnit : ℝ≥0 := a.1.toNNReal * ((N : ℕ) : ℝ≥0)

def farMass (φ : (Fin n → Adele) → ℝ≥0) (hφ : (Function.support (farMult g b N φ)).Finite) :
    ℝ≥0 :=
  (natMass (Finsupp.ofSupportFinite _ hφ) : ℝ≥0) / farUnit a N

def farDegreeLT (i : Fin m) (v : ℝ≥0) : Submodule Qbar (MvPolynomial (Fin m) Qbar) :=
  degreeLT Qbar i (v * farUnit a N)

def farTotalDegreeLT (m : ℕ) (s : ℝ≥0) : Submodule Qbar (MvPolynomial (Fin m) Qbar) :=
  totalDegreeLT Qbar m (s * farUnit a N)

end FarPoint

def uniformizerFiltration {O : Type*} (B : Type*) [CommRing O] [Field B] [Algebra O B] (t : O) (i : ℤ) :
    Submodule O B :=
  O ∙ (algebraMap O B t ^ i)

structure PeriodRing (K O B : Type*) [Field K] [CharZero K] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra K O] [Field B] [Algebra O B] [IsFractionRing O B] where
  t : O
  irreducible : Irreducible t
  Γ : Subgroup (O ≃ₐ[K] O)
  gr_ne : ∀ i : ℤ, i ≠ 0 → ∀ x ∈ uniformizerFiltration B t i,
    (∀ γ ∈ Γ, (IsFractionRing.ringEquivOfRingEquiv γ.toRingEquiv : B ≃+* B) x - x ∈
      uniformizerFiltration B t (i + 1)) → x ∈ uniformizerFiltration B t (i + 1)
  gr_zero : ∀ x : O, (∀ γ ∈ Γ, t ∣ γ x - x) → ∃ k : K, t ∣ x - algebraMap K O k

def PeriodRing.IsStableLattice {K O B : Type*} [Field K] [CharZero K] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra K O] [Field B] [Algebra O B] [IsFractionRing O B]
    (R : PeriodRing K O B) (M : Submodule O (Fin n → O)) : Prop :=
  Submodule.IsLattice B (toFrac O B M) ∧ ∀ γ ∈ R.Γ, ∀ e ∈ M, (fun i => γ (e i)) ∈ M

end MainClauses.ShtukasOverIntegers
