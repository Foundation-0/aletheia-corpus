import Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  (W : HeightedPlaceSystem) (V : I → GalRep R O) (tr : O →ₗ[R] R)

variable {W} in
def Equal (φ : W.Fibre I) (Y Y' : I → W.Boxes R M) : Prop :=
  ∀ n t : I → ℕ, I.Modulus n → t ≤ n → φ.Same (fun i => Y i (n i) (t i)) fun i => Y' i (n i) (t i)

variable (R O M) in
def mulL : O ⊗[R] (O ⊗[R] M) →ₗ[R] O ⊗[R] M := lift (LinearMap.rTensorHom M ∘ₗ LinearMap.mul R O)

variable (R O M) in
def mulR : O ⊗[R] (O ⊗[R] M) →ₗ[R] O ⊗[R] M := lift (LinearMap.rTensorHom M ∘ₗ (LinearMap.mul R O).flip)

omit [Adic R] in
@[simp] theorem mulL_tmul (x z : O) (y : M) : mulL R O M (x ⊗ₜ (z ⊗ₜ y)) = (x * z) ⊗ₜ y := rfl

omit [Adic R] in
@[simp] theorem mulR_tmul (x z : O) (y : M) : mulR R O M (x ⊗ₜ (z ⊗ₜ y)) = (z * x) ⊗ₜ y := rfl

section Coefficients
variable (s : I → ℝ) (Y : I → W.Boxes R M)

structure Core : Prop where
  low : W.LowLattice (tensor W V s Y) s
  spread (e : ℕ) (g : I → Fin (Module.finrank R O) → GalQ) (x s' : I → ℝ) : (∀ᶠ i in I.𝒰, (V i).IsFrame e (g i)) →
    I.Admissible x → I.HasSize (s' / s) 0 →
    Equal (W.generic I) (fun i n t => (V i).spread W (⋃ j, (V i).cls e (g i j)) (x i) (s' i) (Y i n t)) (tensor W V s Y)
  scale (s' : I → ℝ) : I.HasSize (s' / s) 0 → Equal (W.generic I) (tensor W V s' Y) (tensor W V s Y)
  trace : (W.generic I).Bdd (tensor W V s Y) Y (fun _ => contr M tr) 0
  form (l : O →ₗ[R] R) (p j : I → ℕ) (x Δ : I → ℝ) (a : ℝ) : Good V p → I.Moderate (fun i => (p i : ℝ) ^ j i) →
    I.Admissible x → 0 ≤ a → SmallOn V l (fun i => (p i : ℝ) ^ j i * x i) a → I.Negligible (Δ / s) →
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) Y
      (fun i => contr M (formAt l ((V i).ρ (W.frob (ω i)) ^ j i))) a
  right (p : I → ℕ) (Δ : I → ℝ) : Good V p → I.Negligible (fun i => p i) → I.Negligible (Δ / s) →
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) (tensor W V s Y)
      (fun i => (LinearMap.mulRight R ((V i).ρ (W.frob (ω i)))).rTensor M) 0
  mor_of_frame {X : I → Type} [∀ i, AddCommGroup (X i)] (Y' : ∀ i, W.Flag (X i)) (D : ∀ i, AddSubgroup (X i))
      (n t : I → ℕ) (f : ∀ i, X i →+ Res R (O ⊗[R] M) (n i)) (e : ℕ) (v : Fin (Module.finrank R O) → I → AlgebraicPrime) (Δ : I → ℝ) :
    (W.generic I).Box Y' D → W.Low Y' s → I.Modulus n → t ≤ n → I.HasSize (Δ / s) 0 →
    (∀ᶠ i in I.𝒰, (V i).IsFrame e fun j => (v j i).frob) → (∀ j, Good V fun i => (v j i).p) →
    (∀ j, I.Negligible fun i => (v j i).p) →
    (∀ j, HoldsAtPlacesOverPrimeSequence W V (fun i => (v j i).p) fun ω => ∀ σ, Anchored W V (v j) σ ω →
      (W.fibre I ω Δ).Mor Y' (fun i => Y i (n i) (t i))
        fun i => (Res.map (n i) (contr M (formAt tr ((V i).ρ (W.frob (ω i)))))).comp (f i)) →
    (W.generic I).Mor Y' (fun i => tensor W V s Y i (n i) (t i)) f
  map {M' : Type} [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M'] {Y' : I → W.Boxes R M'}
      {f : I → M →ₗ[R] M'} {a : ℝ} : W.LowLattice Y' s → (W.generic I).Bdd Y Y' f a →
    (W.generic I).Bdd (tensor W V s Y) (tensor W V s Y') (fun i => (f i).lTensor O) a

def Out : Prop := ∀ {M' : Type} [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
    {Y' : I → W.Boxes R M'} {f : I → O ⊗[R] M →ₗ[R] M'} {a : ℝ} {Δ : I → ℝ}, W.LowLattice Y' s → I.HasSize (Δ / s) 0 →
  (AtWindow W V fun ω => (W.fibre I ω Δ).Bdd Y Y' (fun i => f i ∘ₗ TensorProduct.mk R O M ((V i).ρ (W.frob (ω i)))) a) →
  (W.generic I).Bdd (tensor W V s Y) Y' f a

def Local : Prop := ∀ {M' : Type} [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
    {Y' : I → W.Boxes R M'} {p : I → ℕ} {Δ : I → ℝ}, W.LowLattice Y' s → Good V p → I.HasSize (Δ / s) 0 →
  ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ (f : I → M →ₗ[R] M') (a : ℝ), (W.fibre I ω Δ).Bdd Y Y' f a →
    (W.fibre I ω Δ).Bdd (tensor W V s Y) (tensor W V s Y') (fun i => (f i).lTensor O) a

def Shifts (ω : I → W.Place) (j : I → ℕ) (Δ : I → ℝ) : Prop :=
  let s' i := (W.char (ω i) : ℝ) ^ j i * s i
  (W.fibre I ω Δ).Bdd (tensor W V s' Y) (tensor W V s Y) (fun i => ((V i).conj (W.frob (ω i) ^ j i)).rTensor M) 0 ∧
  (W.fibre I ω Δ).Bdd (tensor W V s Y) (tensor W V s' Y) (fun i => ((V i).conj (W.frob (ω i) ^ j i)⁻¹).rTensor M) 0

structure Facts : Prop extends Core W V tr s Y where
  frob {p : I → ℕ} {Δ : I → ℝ} {θ a : ℝ} : Good V p → I.SizeLE (fun i => p i) a → 0 ≤ θ → I.Negligible (Δ / s) →
    (∃ C : ℝ, ∀ᶠ i in I.𝒰, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ (V i).S → v.frob ∈ (V i).G →
      ∃ u : ℤ, tr ((V i).ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * (v.p : ℝ) ^ θ) →
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i))))) (θ * a)
  frob_zero {p : I → ℕ} {Δ : I → ℝ} : Good V p → I.Negligible (fun i => p i) → I.Negligible (Δ / s) →
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i))))) 0
  into {M' : Type} [AddCommGroup M'] [Module R M'] {Y' : I → W.Boxes R M'} {f : I → M' →ₗ[R] O ⊗[R] M} {a : ℝ}
      {Δ : I → ℝ} : W.LowLattice Y' s → I.HasSize (Δ / s) 0 →
    (AtWindow W V fun ω => (W.fibre I ω Δ).Bdd Y' Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i)))) ∘ₗ f i) a) →
    (W.generic I).Bdd Y' (tensor W V s Y) f a
  into_of_frame {M' : Type} [AddCommGroup M'] [Module R M'] {Y' : I → W.Boxes R M'} {f : I → M' →ₗ[R] O ⊗[R] M} {a : ℝ}
      {Δ : I → ℝ} (e : ℕ) (v : Fin (Module.finrank R O) → I → AlgebraicPrime) : W.LowLattice Y' s → I.HasSize (Δ / s) 0 →
    (∀ᶠ i in I.𝒰, (V i).IsFrame e fun j => (v j i).frob) → (∀ j, Good V fun i => (v j i).p) →
    (∀ j, I.Negligible fun i => (v j i).p) →
    (∀ j, HoldsAtPlacesOverPrimeSequence W V (fun i => (v j i).p) fun ω => ∀ σ, Anchored W V (v j) σ ω →
      (W.fibre I ω Δ).Bdd Y' Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i)))) ∘ₗ f i) a) →
    (W.generic I).Bdd Y' (tensor W V s Y) f a
  out : Out W V s Y
  loc : Local W V s Y
  shifts {p : I → ℕ} (j : I → ℕ) {Δ : I → ℝ} : Good V p → I.Negligible (Δ / s) → HoldsAtPlacesOverPrimeSequence W V p fun ω => Shifts W V s Y ω j Δ
  unit : (W.generic I).Bdd Y (tensor W V s Y) (fun _ => TensorProduct.mk R O M 1) 0
  mulL : (W.generic I).Bdd (tensor W V s (tensor W V s Y)) (tensor W V s Y) (fun _ => mulL R O M) 0
  mulR : (W.generic I).Bdd (tensor W V s (tensor W V s Y)) (tensor W V s Y) (fun _ => mulR R O M) 0
  casimir (c : O ⊗[R] O) (m : ℤ) : (∀ z, contr O (formAt tr z) c = m • z) →
    (W.generic I).Bdd Y (tensor W V s (tensor W V s Y))
      (fun _ => (TensorProduct.assoc R O O M).toLinearMap ∘ₗ TensorProduct.mk R (O ⊗[R] O) M c) 0
  tfae {p : I → ℕ} {Δ : I → ℝ} : Good V p → I.HasSize (Δ / s) 0 →
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ (z : I → O) (a : ℝ), List.TFAE [
      (W.fibre I ω Δ).Bdd Y (tensor W V s Y) (fun i => TensorProduct.mk R O M (z i)) a,
      (W.fibre I ω Δ).Bdd (tensor W V s Y) (tensor W V s Y) (fun i => (LinearMap.mulLeft R (z i)).rTensor M) a,
      (W.fibre I ω Δ).Bdd (tensor W V s Y) (tensor W V s Y) (fun i => (LinearMap.mulRight R (z i)).rTensor M) a,
      (W.fibre I ω Δ).Bdd (tensor W V s Y) Y (fun i => contr M (formAt tr (z i))) a]

end Coefficients

structure IsShtuka (Z : (I → ℝ) → I → W.Boxes R O) : Prop where
  low {s : I → ℝ} : (∀ i, 0 < s i) → W.LowLattice (Z s) s
  scale {s s' : I → ℝ} : (∀ i, 0 < s i) → I.HasSize (s' / s) 0 → Equal (W.generic I) (Z s') (Z s)
  lattice {s : I → ℝ} {ω : I → W.Place} (Δ : I → ℝ) : (∀ i, 0 < s i) → GoodPlace W V ω → (W.fibre I ω Δ).IsLattice (Z s)
  frob {s Δ : I → ℝ} {ω : I → W.Place} (j : I → ℕ) : (∀ i, 0 < s i) → GoodPlace W V ω → I.Negligible (Δ / s) →
    let s' i := (W.char (ω i) : ℝ) ^ j i * s i
    (W.fibre I ω Δ).Bdd (Z s') (Z s) (fun i => (V i).conj (W.frob (ω i) ^ j i)) 0 ∧
    (W.fibre I ω Δ).Bdd (Z s) (Z s') (fun i => (V i).conj (W.frob (ω i) ^ j i)⁻¹) 0

structure ZFacts : Prop extends IsShtuka W V (Z W V) where
  continuous {n t : I → ℕ} : I.Modulus n → t ≤ n → ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in I.𝒰, ∀ u u' : ℝ, |u - u'| ≤ δ * I.U i →
    dist ((V i).shtuka W (Real.exp u) (n i) (t i)) ((V i).shtuka W (Real.exp u') (n i) (t i)) ≤ ε * √(I.U i)
  average {n t : I → ℕ} : I.Modulus n → t ≤ n → ∃ (w : I → Weight) (g : I → AlgebraicPrime → O),
    (∀ i, AlgebraicPrime.LocConst (g i)) ∧ (∀ i v, IsUnit (g i v)) ∧ ∀ s : I → ℝ, (∀ i, 0 < s i) →
    (W.generic I).Same (fun i => Z W V s i (n i) (t i)) fun i => W.avg (w i) (s i) fun v =>
      ((Module.finrank R O : ℝ) • W.along (Res.map (n i) (.toSpanSingleton R O (g i v))) (W.β R (n i) (t i)))
  vector {v : I → AlgebraicPrime} {σ σ' : I → GalQ} {ω ω' : I → W.Place} {z : I → O} {n t t' : I → ℕ} :
    Anchored W V v σ ω → Anchored W V v σ' ω' → (∀ᶠ i in I.𝒰, Commute ((V i).ρ (v i).frob) (z i)) →
    I.Modulus n → t ≤ n → t' ≤ n →
    (∀ s : I → ℝ, (∀ i, 0 < s i) → (W.fibre I ω 0).Mor (fun i => W.β R (n i) (t i)) (fun i => Z W V s i (n i) (t' i))
      fun i => Res.map (n i) (.toSpanSingleton R O ((V i).conj (σ i) (z i)))) →
    ∀ s Δ : I → ℝ, (∀ i, 0 < s i) → I.Negligible (Δ / s) →
      (W.fibre I ω' Δ).Mor (fun i => W.β R (n i) (t i)) (fun i => Z W V s i (n i) (t' i))
        fun i => Res.map (n i) (.toSpanSingleton R O ((V i).conj (σ' i) (z i)))
  rank {v : I → AlgebraicPrime} {σ σ' : I → GalQ} {ω ω' : I → W.Place} {n t : I → ℕ} {X : I → Type} [∀ i, AddCommGroup (X i)]
      {f : ∀ i, Res R O (n i) →+ X i} {d : ℝ} : Anchored W V v σ ω → Anchored W V v σ' ω' → I.Modulus n → t ≤ n →
    (∀ᶠ i in I.𝒰, ∀ x, f i x = 0 → f i (Res.map (n i) ((V i).conj (v i).frob) x) = 0) →
    let rk (σ : I → GalQ) (ω : I → W.Place) (s : I → ℝ) := (W.fibre I ω 0).rk (fun i => Z W V s i (n i) (t i))
      fun i => (f i).comp (Res.map (n i) ((V i).conj (σ i)⁻¹))
    (∀ s : I → ℝ, (∀ i, 0 < s i) → d ≤ rk σ ω s) → (∀ s : I → ℝ, (∀ i, 0 < s i) → rk σ' ω' s ≤ d) →
    ∀ s : I → ℝ, (∀ i, 0 < s i) → rk σ' ω' s = d

structure Changes : Prop where
  map {I : Index} {R O O' M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Ring O'] [Algebra R O']
      [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {V' : I → GalRep R O'}
      {tr tr'} {s : I → ℝ} {Y : I → W.Boxes R M} (f : O →ₗ[R] O') (m : ℤ) :
    Small V tr → Small V' tr' → (∀ i, 0 < s i) → W.LowLattice Y s →
    (∀ᶠ i in I.𝒰, ∀ g ∈ (V' i).G, g ∈ (V i).G ∧ ∀ z, tr' (f z * (V' i).ρ g) = m * tr (z * (V i).ρ g)) →
    (W.generic I).Bdd (tensor W V s Y) (tensor W V' s Y) (fun _ => f.rTensor M) 0
  restrict {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
      [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {V V' : I → GalRep R O}
      {tr} {s : I → ℝ} {Y : I → W.Boxes R M} : Small V tr → Small V' tr → (∀ i, 0 < s i) → W.LowLattice Y s →
    (∀ᶠ i in I.𝒰, ∀ g ∈ (V' i).G, g ∈ (V i).G ∧ (V' i).ρ g = (V i).ρ g) →
    Equal (W.generic I) (tensor W V s Y) (tensor W V' s Y)
  project {I : Index} {R R' O O' : Type} [CommRing R] [Adic R] [CommRing R'] [Adic R'] [Ring O] [Algebra R O]
      [Ring O'] [Algebra R' O'] {V : I → GalRep R O} {V' : I → GalRep R' O'} {tr tr'} {s Δ : I → ℝ}
      {ω : I → W.Place} {x : I → O} {a : ℝ} (π : R →+* R') (f : O →+* O') :
    Small V tr → Small V' tr' → Adic.L R' ∣ Adic.L R → (∀ (c : R) z, f (c • z) = π c • f z) → (∀ z, tr' (f z) = π (tr z)) →
    (∀ᶠ i in I.𝒰, ∀ g ∈ (V' i).G, g ∈ (V i).G ∧ (V' i).ρ g = f ((V i).ρ g)) → (∀ i, 0 < s i) →
    GoodPlace W V ω → GoodPlace W V' ω → (W.fibre I ω Δ).Vec (Z W V s) x a →
    (W.fibre I ω Δ).Vec (Z W V' s) (fun i => f (x i)) a
  product {I : Index} {R O₁ O₂ M : Type} [CommRing R] [Adic R] [Ring O₁] [Algebra R O₁] [Ring O₂] [Algebra R O₂]
      [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {V₁ : I → GalRep R O₁} {V₂ : I → GalRep R O₂}
      {V : I → GalRep R (O₁ ⊗[R] O₂)} {tr₁ tr₂ tr} {s : I → ℝ} {Y : I → W.Boxes R M} :
    Small V₁ tr₁ → Small V₂ tr₂ → Small V tr → (∀ x y, tr (x ⊗ₜ y) = tr₁ x * tr₂ y) → (∀ i, 0 < s i) → W.LowLattice Y s →
    (∀ᶠ i in I.𝒰, ∀ g ∈ (V i).G, g ∈ (V₁ i).G ∧ g ∈ (V₂ i).G ∧ (V i).ρ g = (V₁ i).ρ g ⊗ₜ (V₂ i).ρ g) →
    (W.generic I).Bdd (tensor W V s Y) (tensor W V₁ s (tensor W V₂ s Y))
      (fun _ => (TensorProduct.assoc R O₁ O₂ M).toLinearMap) 0 ∧
    (W.generic I).Bdd (tensor W V₁ s (tensor W V₂ s Y)) (tensor W V s Y)
      (fun _ => (TensorProduct.assoc R O₁ O₂ M).symm.toLinearMap) 0

end Shtuka

open Shtuka in
class HeightedPlaceSystem.HasShtukas (W : HeightedPlaceSystem) : Prop where
  facts {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr} {s : I → ℝ} {Y : I → W.Boxes R M} :
    Shtuka.Small V tr → (∀ i, 0 < s i) → W.LowLattice Y s → Facts W V tr s Y
  zFacts {I : Index} {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] {V : I → GalRep R O} {tr} :
    Shtuka.Small V tr → ZFacts W V
  changes : Changes W

end ShtukaTheory
