module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.PositivePrimitiveRelations
open PP
universe u
variable {R : Type} [CommRing R] {M N : PP.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def IsGraph (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem IsGraph.sub_eq {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (h' : IsGraph Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem IsGraph.map_eq {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : IsGraph Γ f) (h' : IsGraph Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem IsGraph.total {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) : Γ.map (sel R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.mem_map_selection_iff.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem IsGraph.single {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) :
    Γ ⊓ Sub.comap (sel R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.mem_comap_selection_iff.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem exists_isGraph {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (sel R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.comap (sel R Sum.inl) ⊥ = ⊥) : ∃ f, IsGraph Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.mem_comap_selection_iff.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (sel R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.mem_map_selection_iff.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem IsGraph.app {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (φ : M.Hom N) : ∃ g, IsGraph (φ.app _ Γ) g :=
  exists_isGraph (by rw [← φ.app_map, h.total, φ.app_top])
    (by rw [← φ.app_bot, ← φ.app_comap, ← φ.app_inf, h.single, φ.app_bot])

def pair (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.comap (sel R (Sum.elim (fun _ => a) fun _ => b))

theorem IsGraph.mem_pair {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) {a b : μ} {x} :
    x ∈ (pair Γ a b).1 ↔ x b = f (x a) := Sub.mem_comap_selection_iff.trans (h _)

theorem app_pair (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (pair Γ a b) = pair (φ.app _ Γ) a b := φ.app_comap _ Γ

def relSmul (M : PP.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.comap (sel R Sum.inr - r • sel R Sum.inl) (⊥ : M.Sub Unit)

theorem isGraph_relSmul (r : R) : IsGraph (relSmul M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [relSmul, Sub.mem_comap, act_sub, act_smul, act_sel_apply_eq_comp, act_sel_apply_eq_comp, Sub.coe_bot, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem app_relSmul (φ : M.Hom N) (r : R) : φ.app _ (relSmul M r) = relSmul N r := by
  rw [relSmul, φ.app_comap, φ.app_bot, relSmul]

def relMul (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair Δ (0 : Fin 3) 1 ⊓ pair Γ 1 2).map (sel R (Sum.elim (fun _ => 0) fun _ => 2))

theorem IsGraph.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f) (hg : IsGraph Δ g) :
    IsGraph (relMul Γ Δ) (f * g) := fun x => Sub.mem_map_selection_iff.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.mem_pair.1 h₂).trans (congrArg f (hg.mem_pair.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.mem_pair.2 rfl, hf.mem_pair.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem app_relMul (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (relMul Γ Δ) = relMul (φ.app _ Γ) (φ.app _ Δ) := by
  rw [relMul, φ.app_map, φ.app_inf, app_pair, app_pair, relMul]

def relAdd (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair Γ (0 : Fin 3) 1 ⊓ pair Δ 0 2).map
    (Matrix.fromRows (sel R fun _ => 0) (sel R (fun _ => 1) + sel R fun _ => 2))

theorem IsGraph.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f) (hg : IsGraph Δ g) :
    IsGraph (relAdd Γ Δ) (f + g) := fun x => Sub.mem_map.trans <| by
  simp only [act_fromRows, act_add, act_sel_apply_eq_comp]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.mem_pair.1 h₁) (hg.mem_pair.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.mem_pair.2 rfl, hg.mem_pair.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem app_relAdd (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (relAdd Γ Δ) = relAdd (φ.app _ Γ) (φ.app _ Δ) := by
  rw [relAdd, φ.app_map, φ.app_inf, app_pair, app_pair, relAdd]

def relImage (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.comap (sel R Sum.inl)).map (sel R Sum.inr)
def relPreimage (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.comap (sel R Sum.inr)).map (sel R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem coe_relImage (A : M.Sub ι) : (relImage G A).1 = A.1.map F := Submodule.ext fun y => Sub.mem_map_selection_iff.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.mem_comap_selection_iff.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.mem_comap_selection_iff.2 hx⟩, rfl⟩⟩

theorem coe_relPreimage (B : M.Sub κ) : (relPreimage G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.mem_map_selection_iff.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.mem_comap_selection_iff.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.mem_comap_selection_iff.2 hy⟩, rfl⟩⟩
end

theorem app_relImage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (relImage G A) = relImage (φ.app _ G) (φ.app ι A) := by
  rw [relImage, φ.app_map, φ.app_inf, φ.app_comap, relImage]

theorem app_relPreimage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (relPreimage G B) = relPreimage (φ.app _ G) (φ.app κ B) := by
  rw [relPreimage, φ.app_map, φ.app_inf, φ.app_comap, relPreimage]

def relDiag (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => pair Γ (.inl i) (.inr i)

theorem IsGraph.mem_relDiag {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (x) :
    x ∈ (relDiag ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [relDiag, Sub.coe_finsetInf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.mem_pair]
  exact funext_iff.symm

theorem app_relDiag (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (relDiag ι Γ) = relDiag ι (φ.app _ Γ) := by
  simp only [relDiag, φ.app_finsetInf, app_pair]

def relMatrix (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => pair (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (sel R Sum.inl) (Matrix.fromCols 0 (sel R Prod.fst).transpose))

theorem mem_relMatrix {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, IsGraph (Γ k i) (f k i)) (x) :
    x ∈ (relMatrix Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, act M.W (sel R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [act_apply, sel, Fintype.sum_prod_type_right]
  simp only [relMatrix, Sub.mem_map, Sub.coe_finsetInf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).mem_pair, act_fromRows, act_fromCols, act_zero, zero_add, act_sel_apply_eq_comp]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem exists_projection {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    IsGraph Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.comap (sel R Sum.inr) ⊓ B.comap (sel R Sum.inl - sel R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.mem_comap_selection_iff (by rw [SetLike.mem_coe, Sub.mem_comap, act_sub, act_sel_apply_eq_comp, act_sel_apply_eq_comp])
  have total : Γ.map (sel R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.mem_map_selection_iff.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.comap (sel R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.mem_comap_selection_iff.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := exists_isGraph total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end AbcFoundations.PositivePrimitiveRelations
