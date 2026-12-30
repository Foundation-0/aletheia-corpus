module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus
public import AbcConjecture.Foundations.HadamardValuedLattices.GenericModule.Construction

@[expose] public section

open Matrix
noncomputable section
namespace AbcFoundations.GenericModule

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def sol (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (act W k)).map (act W p)

variable {U}

theorem mem_sol {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ sol U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ act W k y = 0 ∧ act W p y = x := by
  simp only [sol, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem act_fromRows_eq_zero {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    act W (fromRows k k') y = 0 ↔ act W k y = 0 ∧ act W k' y = 0 := by
  simp only [act_fromRows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem act_diag_eq_zero {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    act W (fromBlocks k 0 0 k') y = 0 ↔ act W k (fun j => y (.inl j)) = 0 ∧ act W k' (fun j => y (.inr j)) = 0 := by
  simp only [act_fromBlocks, act_zero, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem mem_sol_sum {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ sol U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      act W k (Sum.elim y z) = 0 ∧ act W p (Sum.elim y z) = x := by
  rw [mem_sol]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem sol_zero (a : ν → T) (k : Matrix μ ν R) : sol U a k (0 : Matrix ι ν R) = ⊥ := by simp [sol]

theorem sol_map [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (sol U a k p).map (act W t) = sol U a k (t * p) := by
  rw [sol, sol, act_mul_eq, Submodule.map_comp]

theorem sol_inf_ker [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    sol U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (act W t) = sol U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, mem_sol, act_fromRows_eq_zero, act_mul]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem sol_sup (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    sol U a k p ⊔ sol U a' k' p' = sol U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, mem_sol_sum, act_diag_eq_zero, act_fromCols, Sum.elim_inl, Sum.elim_inr]
  simp only [mem_sol]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem sol_inf (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : sol U a k p ⊓ sol U a' k' p' =
      sol U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, mem_sol_sum, act_fromRows_eq_zero, act_diag_eq_zero, act_fromCols, Sum.elim_inl,
    Sum.elim_inr, act_neg, act_zero, add_zero, add_neg_eq_zero]
  simp only [mem_sol]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem sol_comap [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (sol U a k p).comap (act W t) =
      sol U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, mem_sol_sum, act_fromRows_eq_zero, act_fromCols, Sum.elim_inl,
    Sum.elim_inr, act_neg, act_zero, act_one, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [mem_sol]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

structure Pres (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [finν : Fintype ν]
  [finμ : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] Pres.finν Pres.finμ

variable (U) in
def Pres.val (w : Pres R T ι) : Submodule R (ι → W) := sol U w.a w.k w.p

theorem isDefinableSystem_presented {t₀ : T} (h₀ : U t₀ = ⊤) : IsPositivePrimitiveSystem R W fun ι => Set.range (Pres.val U : Pres R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, sol_zero _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (sol_inf w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (sol_sup w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (sol_map w.a w.k w.p t).symm⟩
  comap_mem := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (sol_comap h₀ w.a w.k w.p t).symm⟩

theorem sol_cols (a : ν → T) (t : Matrix κ ν R) : sol U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := mem_sol.1 hx
    have : act W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [act_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_sol.2 ⟨Pi.single i u, fun j => ?_, act_zero _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [act_apply, Pi.single_apply]

end AbcFoundations.GenericModule
