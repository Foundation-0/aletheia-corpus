module

public import AbcConjecture.Foundations.HadamardValuedLattices.MatrixAction

@[expose] public section

open Matrix
noncomputable section
namespace AbcFoundations.GenericModule

variable {R T : Type} [CommRing R] [Preorder T]

def Respects {ν ν' : Type} (a' : ν' → T) (a : ν → T) (θ : Matrix ν' ν R) : Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'

structure IsGeneric {W : Type} [AddCommGroup W] [Module R W] (U : T → Submodule R W) {ν μ : Type} [Fintype ν]
    [Fintype μ] (a : ν → T) (k : Matrix μ ν R) (y : ν → W) : Prop where
  mem : ∀ j, y j ∈ U (a j)
  ker : act W k y = 0
  lift : ∀ {ν' : Type} [Fintype ν'] (a' : ν' → T) (z : ν' → W), (∀ j, z j ∈ U (a' j)) →
    ∃ θ : Matrix ν' ν R, Respects a' a θ ∧ ∀ {σ : Type} (s : Matrix σ ν' R) (c : Matrix σ ν R),
      act W s z = act W c y → ∃ l : Matrix σ μ R, s * θ = c + l * k

variable (R T) in
abbrev Gen : Type := ∀ x : (ℕ → T) × Submodule R (ℕ → R), (ℕ → R) ⧸ x.2

def below {ν : Type} (a : ν → T) (t : T) : Submodule R (ν → R) where
  carrier := {u | ∀ n, ¬a n ≤ t → u n = 0}
  add_mem' hu hv n h := by simp [hu n h, hv n h]
  zero_mem' _ _ := rfl
  smul_mem' c u hu n h := by simp [hu n h]

variable (R) in
def taggedSubmodule (t : T) : Submodule R (Gen R T) := Submodule.pi Set.univ fun x => (below x.1 t).map x.2.mkQ

theorem mem_taggedSubmodule {t : T} {w : Gen R T} : w ∈ taggedSubmodule R t ↔ ∀ x, ∃ u ∈ below (R := R) x.1 t, x.2.mkQ u = w x := by
  simp only [taggedSubmodule, Submodule.mem_pi, Set.mem_univ, forall_const, Submodule.mem_map]

theorem taggedSubmodule_mono : Monotone (taggedSubmodule R : T → Submodule R (Gen R T)) := fun _ _ h _ hw =>
  mem_taggedSubmodule.2 fun x =>
    let ⟨u, hu, e⟩ := mem_taggedSubmodule.1 hw x
    ⟨u, fun n hn => hu n fun h' => hn (h'.trans h), e⟩

theorem taggedSubmodule_top [OrderTop T] : taggedSubmodule R (⊤ : T) = ⊤ := top_unique fun w _ =>
  mem_taggedSubmodule.2 fun x =>
    let ⟨u, e⟩ := x.2.mkQ_surjective (w x)
    ⟨u, fun _ hn => absurd le_top hn, e⟩

theorem isGeneric_of_map {W : Type} [AddCommGroup W] [Module R W] {U : T → Submodule R W} {ν μ : Type}
    [Fintype ν] [Fintype μ] [DecidableEq ν] {a : ν → T} {k : Matrix μ ν R} {y : ν → W} (hy : ∀ j, y j ∈ U (a j))
    (hk : act W k y = 0) (φ : W →ₗ[R] (ν → R) ⧸ LinearMap.range k.vecMulLinear)
    (hφ : ∀ j, φ (y j) = Submodule.mkQ _ (Pi.single j 1))
    (hU : ∀ t, ∀ w ∈ U t, ∃ u ∈ below (R := R) a t, Submodule.mkQ _ u = φ w) : IsGeneric U a k y := by
  refine ⟨hy, hk, fun a' z hz => ?_⟩
  choose θ hθ eθ using fun j => hU _ _ (hz j)
  refine ⟨of θ, fun j' j h => of_not_not fun h' => h (hθ j' j h'), fun {σ} s c h => ?_⟩
  have hrow : ∀ m, (s * of θ) m - c m ∈ LinearMap.range k.vecMulLinear := fun m => by
    have e := congrArg φ (congrFun h m)
    simp only [act_apply, map_sum, map_smul, ← eθ, hφ] at e
    simp only [← map_smul, ← map_sum] at e
    have e₁ : (s * of θ) m = ∑ j', s m j' • θ j' := by
      ext j
      simp [mul_apply]
    have e₂ : c m = ∑ j, c m j • Pi.single j 1 := by
      ext j
      simp [Pi.single_apply]
    rw [← Submodule.Quotient.eq, e₁, e₂]
    exact e
  choose l hl using hrow
  refine ⟨of l, Matrix.ext fun m j => ?_⟩
  have e := congrFun (hl m) j
  rw [Pi.sub_apply, eq_sub_iff_add_eq] at e
  rw [← e, add_comm]
  rfl

theorem exists_generic [OrderTop T] {ν μ : Type} [Fintype ν] [Fintype μ] (a : ν → T) (k : Matrix μ ν R) :
    ∃ y, IsGeneric (taggedSubmodule R) a k y := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ν
  let S : Submodule R (ℕ → R) := (LinearMap.range k.vecMulLinear).comap (LinearMap.funLeft R R e)
  let x : (ℕ → T) × Submodule R (ℕ → R) := (Function.extend e a fun _ => ⊤, S)
  let inc : (ℕ → R) →ₗ[R] Gen R T := LinearMap.single R (fun x : (ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) x ∘ₗ
    S.mkQ
  have hinc : ∀ u, inc u x = S.mkQ u := fun u => Pi.single_eq_same x _
  have hinc' : ∀ u, ∀ x' ≠ x, inc u x' = 0 := fun u x' h =>
    Pi.single_eq_of_ne (M := fun x : (ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) h _
  have htag : ∀ j, x.1 (e j) = a j := he.extend_apply a fun _ => ⊤
  have hbasis : ∀ j, LinearMap.funLeft R R e (Pi.single (e j) 1) = Pi.single j 1 := fun j => by
    ext i
    simp [LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  refine ⟨fun j => inc (Pi.single (e j) 1), isGeneric_of_map (fun j => mem_taggedSubmodule.2 fun x' => ?_) ?_
    (S.mapQ _ (LinearMap.funLeft R R e) le_rfl ∘ₗ LinearMap.proj x) (fun j => ?_) fun t w hw => ?_⟩
  · by_cases h : x' = x
    · subst h
      refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, (hinc _).symm⟩
      rintro rfl
      exact hn (htag j).le
    · exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (hinc' _ _ h).symm⟩
  · funext m
    have hm : ∑ j, k m j • (Pi.single (e j) 1 : ℕ → R) ∈ S := by
      refine ⟨Pi.single m 1, ?_⟩
      simp only [map_sum, map_smul, hbasis]
      ext j
      simp [Pi.single_apply]
    simp only [act_apply, ← map_smul, ← map_sum, Pi.zero_apply]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hm, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, hinc, ← hbasis]
    rfl
  · obtain ⟨u, hu, eu⟩ := mem_taggedSubmodule.1 hw x
    refine ⟨u ∘ e, fun j hj => hu (e j) ?_, ?_⟩
    · rwa [htag]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, ← eu]
      rfl

end AbcFoundations.GenericModule
