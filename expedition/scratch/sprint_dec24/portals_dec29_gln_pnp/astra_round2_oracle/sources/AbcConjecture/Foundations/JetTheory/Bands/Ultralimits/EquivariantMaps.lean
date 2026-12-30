module

public import AbcConjecture.Foundations.JetTheory.Bands.Ultraproducts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Ultralimits
open HCone Hadamard
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem cls_eq {N : I → FiniteLengthSystem.{0} K} {Ω : FiniteLengthSystem.{0} K} (U : UP 𝒰 N Ω) (h : ∀ i, (N i).mass = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_isUltra h
  rw [← cls, ← cls]
  exact V.cls_congr e

structure EquivariantUltraproduct (𝒰 : Ultrafilter I) (O : I → Obj K G) (P : Obj K G) extends UP 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem exists_equivariantUltraproduct (𝒰 : Ultrafilter I) (O : I → Obj K G) : ∃ P, Nonempty (EquivariantUltraproduct 𝒰 O P) := by
  have one : ∀ i, (O i).M.mass = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_UP 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.exists_act one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.mass one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem exists_extend {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace EquivariantUltraproduct
variable {O : I → Obj K G} {P : Obj K G} (U : EquivariantUltraproduct 𝒰 O P)

theorem cls_congr {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := cls_eq U.toUP (fun i => (O i).one) e

theorem equivariant_of_class_equivariant {Q : Obj K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := exists_extend (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem exists_equivariant_degen_ultraproduct {Q : Obj K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, EDegen Q.a (O i).a) :
    ∃ D : EDegen Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).fil x) →
      Tight 𝒰 y ∧ D.fil x = U.lim y := by
  obtain ⟨D, gr, fil⟩ := U.toUP.exists_degen (fun i => (O i).one) s hs fun i hi => (d i hi).toDegen
  exact ⟨⟨D, fun g ι _ => U.equivariant_of_class_equivariant (fun i hi => (d i hi).gr ι) (D.gr ι) (gr ι) g
    fun i hi => (d i hi).equi g ι⟩, fil⟩
end EquivariantUltraproduct

theorem exists_hom_fil {M Ω : FiniteLengthSystem.{0} K} {N : I → FiniteLengthSystem.{0} K} (U : UP 𝒰 N Ω) (h : ∀ i, (N i).mass = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toPP.Hom (N i).toPP)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := N i) ((φ i hi).app ι S) = FiniteLengthSystem.lg S) :
    ∃ (Φ : M.toPP.Hom Ω.toPP) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := Ω) (Φ.app ι S) = FiniteLengthSystem.lg S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = FiniteLengthSystem.mapFiltration₂ (φ i hi) (hφ i hi Unit) x) →
        Tight 𝒰 y ∧ FiniteLengthSystem.mapFiltration₂ Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.exists_hom h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have tight : Tight 𝒰 y := Fil.UniformlySquareIntegrable.of_const_law (μ := x.law) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, FiniteLengthSystem.law_mapFiltration])
  refine ⟨tight, Fil.ext (funext fun t => ?_)⟩
  rw [U.lim_step y tight, Fil.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem EquivariantUltraproduct.exists_equivariantHom_ultraproduct {O : I → Obj K G} {P Q : Obj K G} (U : EquivariantUltraproduct 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, EquivariantHom Q.a (O i).a) : ∃ J : EquivariantHom Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).fil x) →
        Tight 𝒰 y ∧ J.fil x = U.lim y := by
  obtain ⟨Φ, lg, app, fil⟩ := exists_hom_fil U.toUP (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).lg
  exact ⟨⟨Φ, lg, fun g ι _ => U.equivariant_of_class_equivariant (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).equi g ι⟩, app, fil⟩

theorem exists_moved {O P : Obj K G} (U : EquivariantUltraproduct 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : EquivariantHom O.a (P.a.comp ρ), ∀ x, Tight 𝒰 (N := fun _ => O.M) (fun n => O.a.fil (c n) x) ∧
      j.fil x = U.lim fun n => O.a.fil (c n) x := by
  obtain ⟨Φ, lg, app, fil⟩ := exists_hom_fil U.toUP (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.lg (c n)
  refine ⟨⟨Φ, lg, fun g ι _ A => ?_⟩, fun x => fil x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.cls_congr ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end AbcFoundations.JetTheory.Ultralimits
