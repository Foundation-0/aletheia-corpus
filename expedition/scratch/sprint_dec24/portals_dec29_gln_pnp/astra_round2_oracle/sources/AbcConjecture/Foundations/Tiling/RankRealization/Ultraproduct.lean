module

public import AbcConjecture.Foundations.Tiling.RankRealization.ColumnSums

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.RankRealization
open PP PP.Sub

section prod
variable {I : Type} {M : I → PP.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def prodSub (S : ∀ i, (M i).Sub ι) : (PP.pi M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem mem_prodSub (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (prodSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem act_pi (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => act (∀ i, (M i).W) t x k i) = act (M i).W t fun k => x k i := by
  funext k
  simp [act_apply]

theorem prodSub_bot : prodSub (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot.2 (funext₂ fun k i => congrFun (mem_bot.1 ((mem_prodSub _ x).1 hx i)) k)

theorem prodSub_top : prodSub (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (mem_prodSub _ x).2 fun _ => mem_top _

theorem prodSub_inf (S T : ∀ i, (M i).Sub ι) : prodSub (fun i => S i ⊓ T i) = prodSub S ⊓ prodSub T :=
  ext_mem fun x => (mem_prodSub _ x).trans <|
    forall_and.trans (and_congr (mem_prodSub S x).symm (mem_prodSub T x).symm)

theorem prodSub_sup (S T : ∀ i, (M i).Sub ι) : prodSub (fun i => S i ⊔ T i) = prodSub S ⊔ prodSub T := by
  refine ext_mem fun x => (mem_prodSub _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ mem_sup.symm)
  · choose y hy z hz e using fun i => mem_sup.1 (h i)
    exact ⟨fun k i => y i k, (mem_prodSub _ _).2 hy, fun k i => z i k, (mem_prodSub _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact mem_sup.2 ⟨_, (mem_prodSub _ _).1 hy i, _, (mem_prodSub _ _).1 hz i, rfl⟩

theorem prodSub_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    prodSub (fun i => (S i).map t) = (prodSub S).map t := by
  refine ext_mem fun x => (mem_prodSub _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => mem_map.1 (h i)
    exact ⟨fun k i => y i k, (mem_prodSub _ _).2 hy,
      funext₂ fun k i => congrFun ((act_pi t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (mem_prodSub _ _).1 hy i, (act_pi t y i).symm⟩

theorem prodSub_comap (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    prodSub (fun i => (S i).comap t) = (prodSub S).comap t :=
  ext_mem fun x => (mem_prodSub _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [act_pi t x i]; exact mem_comap) (mem_prodSub S (act _ t x)).symm

theorem prodSub_cols (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    prodSub (fun i => cols q fun j => U j i) = cols q fun j => prodSub (U j) := by
  classical
  unfold cols
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact prodSub_bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [prodSub_sup, ih]
    exact congrArg (· ⊔ _) (prodSub_map _ _)

theorem prodSub_rows (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    prodSub (fun i => rows p fun j => K j i) = rows p fun j => prodSub (K j) := by
  classical
  unfold rows
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact prodSub_top
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [prodSub_inf, ih]
    exact congrArg (· ⊓ _) (prodSub_comap _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : TwoSided C R)

theorem windowRealization_of_eventually {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → PreLen.{0} ℚ) (U : C → ∀ i, (M i).toPP.Sub Unit) (K : R → ∀ i, (M i).toPP.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (cols q fun j => U (a j) i) (rows p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (LengthRealization r) := by
  obtain ⟨N, φ, -, hφ⟩ := FiniteLengthSystem.exists_ultra_pre 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toPP.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (prodSub S)) (φ.app ι (prodSub T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (mem_prodSub S) (mem_prodSub T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (prodSub (U a)), fun b => φ.app Unit (prodSub (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).rel_of_le)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).rel_of_le)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [prodSub_cols, prodSub_rows, app_cols, app_rows] at this

def incl (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem windowRealization_of_finite (h : ∀ (s : Finset C) (t : Finset R), Nonempty (LengthRealization (r.pull (incl s) (incl t)))) :
    Nonempty (LengthRealization r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, LengthRealization (r.pull (incl i.1) (incl i.2.1)) := fun i => (h i.1 i.2.1).some
  refine windowRealization_of_eventually r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toPreLen)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monoU e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monoK e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end AbcFoundations.Tiling.RankRealization
