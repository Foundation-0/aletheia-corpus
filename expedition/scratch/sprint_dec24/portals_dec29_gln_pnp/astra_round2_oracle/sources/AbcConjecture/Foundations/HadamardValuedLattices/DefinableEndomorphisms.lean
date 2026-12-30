module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus
import AbcConjecture.Foundations.HadamardValuedLattices.PositivePrimitiveCalculus.DefinableRelations
import AbcConjecture.Foundations.HadamardValuedLattices.PositivePrimitiveCalculus.SubquotientLift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def IsDef (M : PP.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem isDef_iff {f : M.W →ₗ[R] M.W} : M.IsDef f ↔ ∃ Γ, PositivePrimitiveRelations.IsGraph Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem IsDef.mul {f g : Module.End R M.W} (hf : M.IsDef f) (hg : M.IsDef g) : M.IsDef (f * g) := by
  obtain ⟨Γ, hΓ⟩ := isDef_iff.1 hf
  obtain ⟨Δ, hΔ⟩ := isDef_iff.1 hg
  exact isDef_iff.2 ⟨_, hΓ.mul hΔ⟩
theorem IsDef.add {f g : Module.End R M.W} (hf : M.IsDef f) (hg : M.IsDef g) : M.IsDef (f + g) := by
  obtain ⟨Γ, hΓ⟩ := isDef_iff.1 hf
  obtain ⟨Δ, hΔ⟩ := isDef_iff.1 hg
  exact isDef_iff.2 ⟨_, hΓ.add hΔ⟩
theorem isDef_algebraMap (r : R) : M.IsDef (algebraMap R (Module.End R M.W) r) :=
  isDef_iff.2 ⟨_, PositivePrimitiveRelations.isGraph_relSmul r⟩
def defEnd (M : PP.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.IsDef f}
  mul_mem' := IsDef.mul
  add_mem' := IsDef.add
  algebraMap_mem' := isDef_algebraMap
theorem mapEnd_mem (f : M.defEnd) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := isDef_iff.1 f.2
  exact PositivePrimitiveRelations.coe_relImage hΓ.mem_relDiag A ▸ Subtype.prop _
def Sub.mapEnd (f : M.defEnd) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), mapEnd_mem f A⟩
theorem comapEnd_mem (f : M.defEnd) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := isDef_iff.1 f.2
  exact PositivePrimitiveRelations.coe_relPreimage hΓ.mem_relDiag A ▸ Subtype.prop _
def Sub.comapEnd (f : M.defEnd) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comapEnd_mem f A⟩
theorem Sub.mem_mapEnd {f : M.defEnd} {A : M.Sub ι} {y} :
    y ∈ (A.mapEnd f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_comapEnd {f : M.defEnd} {A : M.Sub ι} {x} :
    x ∈ (A.comapEnd f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.gc_mapEnd (f : M.defEnd) : GaloisConnection (Sub.mapEnd (ι := ι) f) (Sub.comapEnd f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mapEnd_mul (f g : M.defEnd) (A : M.Sub ι) : A.mapEnd (f * g) = (A.mapEnd g).mapEnd f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.mapEnd_one (A : M.Sub ι) : A.mapEnd 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.mapEnd_zero (A : M.Sub ι) : A.mapEnd 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.mapEnd_add_le (f g : M.defEnd) (A : M.Sub ι) : A.mapEnd (f + g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.mapEnd_map (f : M.defEnd) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).mapEnd f = (A.mapEnd f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← PositivePrimitiveRelations.act_compLeft, Submodule.map_comp]
theorem Sub.mapEnd_pow (f : M.defEnd) (U : M.Sub Unit) : (U.pow ι).mapEnd f = (U.mapEnd f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.mem_pow.2 fun i => ⟨_, Sub.mem_pow.1 hx i, rfl⟩
  · choose x hx e using Sub.mem_pow.1 hy
    exact ⟨fun i => x i (), Sub.mem_pow.2 hx, funext fun i => congrFun (e i) ()⟩
def actEnd (t : Matrix κ ι M.defEnd) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem actEnd_apply (t : Matrix κ ι M.defEnd) (x : ι → M.W) (k : κ) : actEnd t x k = ∑ i, (t k i).1 (x i) := by
  simp [actEnd]
theorem graph_mem (t : Matrix κ ι M.defEnd) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = actEnd t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => isDef_iff.1 (t k i).2
  refine ⟨_, (PositivePrimitiveRelations.relMatrix Γ).2, fun x => (PositivePrimitiveRelations.mem_relMatrix hΓ x).trans ?_⟩
  simp only [funext_iff, actEnd_apply]
theorem map_actEnd_mem (t : Matrix κ ι M.defEnd) (A : M.Sub ι) : A.1.map (actEnd t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := graph_mem t
  exact PositivePrimitiveRelations.coe_relImage (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comap_actEnd_mem (t : Matrix κ ι M.defEnd) (B : M.Sub κ) : B.1.comap (actEnd t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := graph_mem t
  exact PositivePrimitiveRelations.coe_relPreimage (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.mapMat (t : Matrix κ ι M.defEnd) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (actEnd t), map_actEnd_mem t A⟩
def Sub.comapMat (t : Matrix κ ι M.defEnd) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (actEnd t), comap_actEnd_mem t B⟩
def graph (f : M.defEnd) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_graph {f : M.defEnd} {x} : x ∈ (graph f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem exists_idem_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.defEnd, e * e = e ∧ Sub.mapEnd e ⊤ = A ∧ Sub.mapEnd (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := PositivePrimitiveRelations.exists_projection h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, isDef_iff.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem idem_apply {e : M.defEnd} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem idem_unique {e e' : M.defEnd} (he : e * e = e) (he' : e' * e' = e')
    (h₁ : Sub.mapEnd e (⊤ : M.Sub Unit) = Sub.mapEnd e' ⊤)
    (h₂ : Sub.mapEnd (1 - e) (⊤ : M.Sub Unit) = Sub.mapEnd (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.mem_mapEnd.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.mem_mapEnd.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, idem_apply he']
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, idem_apply he', sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem mapEnd_le_iff {e : M.defEnd} (he : e * e = e) (S : M.Sub ι) :
    S.mapEnd e ≤ S ↔ S = S ⊓ Sub.mapEnd e ⊤ ⊔ S ⊓ Sub.mapEnd (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem_apply he]) hy
private theorem Sub.mapEnd_unit (f : M.defEndˣ) (A : M.Sub ι) : A.mapEnd f.1 = A.comapEnd f⁻¹.1 := by
  refine le_antisymm ((Sub.gc_mapEnd _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.comapEnd_comap (f : M.defEnd) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.comap t).comapEnd f = (B.comapEnd f).comap t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, PositivePrimitiveRelations.act_compLeft, Submodule.comap_comp]
theorem exists_unitHom (f : M.defEndˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.mapEnd f.1, fun _ _ => (Sub.gc_mapEnd _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.gc_mapEnd _).l_bot⟩, fun t A => Sub.mapEnd_map _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.mapEnd_unit]
    exact (Sub.gc_mapEnd _).u_inf
  · exact (Sub.mapEnd_unit f ⊤).trans (Sub.gc_mapEnd _).u_top
  · change (B.comap t).mapEnd f.1 = (B.mapEnd f.1).comap t
    simp only [Sub.mapEnd_unit, Sub.comapEnd_comap]
private theorem isGraph_graph (f : M.defEnd) : PositivePrimitiveRelations.IsGraph (graph f) f.1 := fun _ => mem_graph
private theorem mapEnd_eq (f : M.defEnd) (A : M.Sub ι) : A.mapEnd f = PositivePrimitiveRelations.relImage (PositivePrimitiveRelations.relDiag ι (graph f)) A :=
  Subtype.ext (PositivePrimitiveRelations.coe_relImage (isGraph_graph f).mem_relDiag A).symm
private theorem comapEnd_eq (f : M.defEnd) (A : M.Sub ι) :
    A.comapEnd f = PositivePrimitiveRelations.relPreimage (PositivePrimitiveRelations.relDiag ι (graph f)) A :=
  Subtype.ext (PositivePrimitiveRelations.coe_relPreimage (isGraph_graph f).mem_relDiag A).symm
theorem Hom.exists_mapEnd {N : PP.{u} R} (φ : M.Hom N) : ∃ ψ : M.defEnd →ₐ[R] N.defEnd,
    (∀ f, φ.app _ (graph f) = graph (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.mapEnd f) = (φ.app ι A).mapEnd (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.comapEnd f) = (φ.app ι A).comapEnd (ψ f) := by
  choose g hg using fun f : M.defEnd => (isGraph_graph f).app φ
  let ψ : M.defEnd → N.defEnd := fun f => ⟨g f, isDef_iff.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.defEnd} {f' : N.defEnd} {Γ}, PositivePrimitiveRelations.IsGraph Γ f.1 → PositivePrimitiveRelations.IsGraph (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).map_eq ((isGraph_graph _).sub_eq hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (PositivePrimitiveRelations.isGraph_relSmul r) (PositivePrimitiveRelations.app_relSmul φ r ▸ PositivePrimitiveRelations.isGraph_relSmul r)
  have app_graph : ∀ f, φ.app _ (graph f) = graph (ψ f) := fun f => (hg f).sub_eq (isGraph_graph (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((isGraph_graph f).mul (isGraph_graph f'))
              (PositivePrimitiveRelations.app_relMul φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((isGraph_graph f).add (isGraph_graph f'))
              (PositivePrimitiveRelations.app_relAdd φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, app_graph, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [mapEnd_eq, mapEnd_eq, PositivePrimitiveRelations.app_relImage, PositivePrimitiveRelations.app_relDiag, app_graph]
    rfl
  · rw [comapEnd_eq, comapEnd_eq, PositivePrimitiveRelations.app_relPreimage, PositivePrimitiveRelations.app_relDiag, app_graph]
    rfl
end PP

end AbcFoundations
