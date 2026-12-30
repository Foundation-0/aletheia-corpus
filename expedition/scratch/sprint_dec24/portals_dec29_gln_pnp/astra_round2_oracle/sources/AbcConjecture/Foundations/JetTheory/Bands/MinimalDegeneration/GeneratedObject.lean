module

public import AbcConjecture.Foundations.JetTheory.Bands.MinimalDegeneration.RowColumnBarycenters
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : FiniteLengthSystem.{0} K}

theorem exists_hom_lift (j : N.toPP.Hom M.toPP) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toPP.Hom M.toPP) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toPP.Hom N.toPP, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.app_sup, hf, hf, hf, φ.app_sup]
  · exact (hf ι _).trans (by rw [j.app_inf, φ.app_inf]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.app_top, φ.app_top])
  · exact (hf ι _).trans (by rw [j.app_bot, φ.app_bot])
  · exact (hf _ _).trans (by rw [j.app_map, φ.app_map]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.app_comap, φ.app_comap]; exact congrArg _ (hf _ A).symm)

theorem exists_act_gen (a : Act G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : Act G (M.gen 𝒰)) (j : EquivariantHom a₀ a), j.hom = M.genIncl 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.genIncl 𝒰).app ι) :=
    fun ι _ => FiniteLengthSystem.hom_injective _ (M.length_genIncl 𝒰)
  choose ψ hψ using fun g => exists_hom_lift (M.genIncl 𝒰) inj ((a.hom g).comp (M.genIncl 𝒰)) fun ι _ A =>
    (M.mem_range_genIncl 𝒰).2 (FiniteLengthSystem.app_mem_cl (a.lg g ι) (h g) ((M.mem_range_genIncl 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.genIncl 𝒰, fun ι _ => M.length_genIncl 𝒰, hψ⟩, rfl⟩
  · rw [hψ, PP.Hom.comp_app, a.one]
  · rw [hψ, hψ, PP.Hom.comp_app, PP.Hom.comp_app, hψ, PP.Hom.comp_app, a.mul]
  · rw [← M.length_genIncl 𝒰, hψ, PP.Hom.comp_app, a.lg, M.length_genIncl]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
open Member

theorem Member.exists_lift (j : EquivariantHom b a) (X : Member a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.fil)
    (hH : ∀ φ, FinForm p φ → X.H φ ∈ Set.range j.fil) : ∃ Y : Member b, Eqv (Y.mapH j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.fil := (isometry_mapFiltration₃ _ _).injective
  have eF : ∀ {v}, v ≠ 0 → j.fil (Function.invFun j.fil (X.F v)) = X.F v :=
    fun hv => Function.invFun_eq (hF _ hv)
  have eH : ∀ {φ}, FinForm p φ → j.fil (Function.invFun j.fil (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.fil (x ⊞₂ y) = j.fil x ⊞₂ j.fil y := mapFiltration_box₂ _ _
  have ipj : ∀ x y, ip x y = ip (j.fil x) (j.fil y) := fun x y => (inner_mapFiltration₂ _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (eStar p 0) h
  have s₀₁ : FinForm p (eStar p 0 + eStar p 1) := by
    rw [← toForm_e, ← toForm_e, ← toForm_add]
    exact finForm_toForm e₀₁
  refine ⟨{ F v := Function.invFun j.fil (X.F v)
            H φ := Function.invFun j.fil (X.H φ)
            F_g g d hd := inj ?_
            H_g g φ hφ := inj ?_
            F_smul c d hc := by rw [X.F_smul c d hc]
            H_smul c φ hc := by rw [X.H_smul c φ hc]
            mean := ?_
            opp := (opp_mapFiltration_iff j.hom (j.lg Unit)).1 ?_
            inner_F_F_eq_zero := ?_
            inner_F_H_eq_zero := ?_
            inner_H_H_eq_zero := ?_
            flatF := inj ?_
            flatH := inj ?_ }, eF (e_ne_zero 0), eH (finForm_eStar 0)⟩
  · rw [j.fil_act, eF hd, eF (g.1.map_ne_zero_iff.2 hd), X.F_g g d hd]
  · rw [j.fil_act, eH hφ, eH (hφ.coact g), X.H_g g φ hφ]
  · exact (mean_mapFiltration₂ j.hom (j.lg Unit) _).symm.trans ((congrArg Fil.mean (eF (e_ne_zero 0))).trans X.mean)
  · exact (congrArg₂ Fil.Opp (eF (e_ne_zero 0)) (eH (finForm_eStar 0))).mpr X.opp
  · rw [ipj, eF (e_ne_zero 0), eF (e_ne_zero 1), X.inner_F_F_eq_zero]
  · rw [ipj, eF (e_ne_zero 0), eH (finForm_eStar 1), X.inner_F_H_eq_zero]
  · rw [ipj, eH (finForm_eStar 0), eH (finForm_eStar 1), X.inner_H_H_eq_zero]
  · rw [box, box, eF e₀₁, eF (e_ne_zero 0), eF (e_ne_zero 1), X.flatF]
  · rw [box, box, eH s₀₁, eH (finForm_eStar 0), eH (finForm_eStar 1), X.flatH]

variable {ι : Type}
def steps (𝒢 : ι → Member a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, FinForm p φ ∧ S = ((𝒢 i).H φ).step t}

theorem steps_act (𝒢 : ι → Member a) (g : FinitaryGL p) : ∀ U ∈ steps 𝒢, (a.hom g).app Unit U ∈ steps 𝒢 := by
  rintro _ ⟨i, t, ⟨v, hv, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 hv, by rw [← (𝒢 i).F_g g v hv]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.coact g, by rw [← (𝒢 i).H_g g φ hφ]; rfl⟩⟩

theorem exists_gen_obj (O : Obj K (FinitaryGL p)) (𝒢 : ι → Member O.a) :
    ∃ (O₀ : Obj K (FinitaryGL p)) (j : EquivariantHom O₀.a O.a) (𝒢₀ : ι → Member O₀.a), (∀ i, Eqv ((𝒢₀ i).mapH j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.WordClosure (steps 𝒢) Unit) ∧
      ∀ κ [Fintype κ], O₀.M.WordClosure {S | j.hom.app Unit S ∈ steps 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := exists_act_gen O.a (steps 𝒢) (steps_act 𝒢)
  have mem : ∀ U ∈ steps 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (FiniteLengthSystem.mem_range_genIncl _ _).2 (FiniteLengthSystem.word_mem_cl (.gen hU))
  choose 𝒢₀ h𝒢₀ using fun i => (𝒢 i).exists_lift j
    (fun v hv => FiniteLengthSystem.exists_mapFiltration_eq _ _ fun t => mem _ ⟨i, t, .inl ⟨v, hv, rfl⟩⟩)
    fun φ hφ => FiniteLengthSystem.exists_mapFiltration_eq _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, 𝒢₀, h𝒢₀, fun S => ?_, fun κ _ => FiniteLengthSystem.cl_gen fun U hU => ?_⟩
  · rw [hj]
    exact (FiniteLengthSystem.mem_range_genIncl _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem word_eventually {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : PP.Word 𝒰 κ B) :
    ∀ᶠ n in l, PP.Word (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → Member a} {Y : Member a} (h : ∀ i, Compat (𝒢 i) Y)
include h

theorem steps_kept_far : ∀ U ∈ steps 𝒢, ∀ᶠ n in atTop, Fil.KeepsSub (Y.f n) (Y.h n) U := by
  have one : ∀ n, eStar p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, hv, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have far : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact far.mono fun n hn => (h i).keepsF (finForm_eStar n) (one n) hv (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).keepsH (finForm_eStar n) (one n) hφ (.inl hn) t

theorem keepsSub_of_fixed {S : M.Sub Unit} (hS : S ∈ M.WordClosure (steps 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    Fil.KeepsSub (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.fil g (Fil.ind S) = Fil.ind S := fun g => (mapFiltration_ind _ _ S).trans (by rw [fix])
  refine (isClosed_par _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (word_eventually (𝒱 := fun n => {U | Fil.KeepsSub (Y.f n) (Y.h n) U}) (steps_kept_far h) hB).exists
  have kept : Fil.KeepsSub (Y.f n) (Y.h n) B := FiniteLengthSystem.keepsSub_of_mem_cl (Y.opp' (finForm_eStar n) (by simp))
    (Y.mean_F (e_ne_zero n)) (fun _ hU => hU) (FiniteLengthSystem.word_mem_cl hn)
  refine ⟨a.fil (finitarySwap p 0 n)⁻¹ (Fil.ind B), ?_, ?_⟩
  · have back : a.fil (finitarySwap p 0 n) (a.fil (finitarySwap p 0 n)⁻¹ (Fil.ind B)) = Fil.ind B := by
      rw [← Act.fil_mul, mul_inv_cancel, Act.fil_one]
    rwa [Set.mem_ofPred_eq, Par, ← a.inner_fil_act_invariant (finitarySwap p 0 n), ← a.inner_fil_act_invariant (finitarySwap p 0 n) _ (Y.h 0), back, Y.swap_f,
      Y.swap_h]
  · rw [← Fil.dist_ind_sq] at hd
    rw [← fix' (finitarySwap p 0 n)⁻¹]
    exact ((isometry_mapFiltration₃ _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end AbcFoundations.JetTheory
