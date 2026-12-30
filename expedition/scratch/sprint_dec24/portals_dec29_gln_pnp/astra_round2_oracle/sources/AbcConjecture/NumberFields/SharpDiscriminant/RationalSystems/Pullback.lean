module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

def varMap {σ ι : Type} (n : ℕ) (e : σ → ι) (v : Var fun _ : σ => n) : Var fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem varMap_injective {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (varMap n e) := by
  intro v w h
  have h₁ := congrArg (fun u : Var fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : Var fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem deg_mapDomain_varMap (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ) (a : Mon fun _ : σ => n) :
    deg p ω (Finsupp.mapDomain (varMap n e) a) = deg p (ω ∘ e) a := by
  simp only [deg, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : Var fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * dv p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem exists_of_mem_support_rename {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (Var fun _ : σ => n) R} {b : Mon fun _ : ι => n}
    (hb : b ∈ (rename (varMap n e) A).support) : ∃ a ∈ A.support, b = Finsupp.mapDomain (varMap n e) a := by
  classical
  rw [support_rename_of_injective (varMap_injective he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_mem_dLe {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : Jet K n σ}
    (hA : A ∈ weightedDegreeLE p _ K (ω ∘ e) γ) : rename (varMap n e) A ∈ weightedDegreeLE p _ K ω γ := by
  refine mem_dLe.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_support_rename he hb
  rw [deg_mapDomain_varMap]
  exact mem_dLe.1 hA a ha

theorem rename_mem_dGe {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : Jet K n σ}
    (hA : A ∈ weightedDegreeGE p _ K (ω ∘ e) γ) : rename (varMap n e) A ∈ weightedDegreeGE p _ K ω γ := by
  refine mem_dGe.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_support_rename he hb
  rw [deg_mapDomain_varMap]
  exact mem_dGe.1 hA a ha

omit [Fact p.Prime] in
theorem rename_uni_coeff {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (varMap n e) ((uni p (fun _ : σ => n) R s).coeff j) = (uni p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [uni, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [uni, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem map_uni_coeff {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((uni p (fun _ : σ => n) R s).coeff j) = (uni p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [uni, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [uni, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem pull_eq_rename (e : σ → ι) : pull p K n e = rename (varMap n e) := by
  refine algHom_ext fun v => ?_
  have hv : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [uni, WittVector.coeff_mk, hv, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : Pt p ι S) (A : Jet K n σ) :
    ev K _ x (rename (varMap n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem pull_ev {κ : Type} (e : σ → ι) (r : Pt p κ (Jet K n σ)) (F : Jet K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i => WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def renameBoth (e : σ → ι) : O (Jet K n σ) (fun _ : σ => n) →+* O (Jet K n ι) (fun _ : ι => n) :=
  (rename (R := Jet K n ι) (varMap n e)).toRingHom.comp (MvPolynomial.map (rename (R := K) (varMap n e)).toRingHom)

theorem cop_rename (e : σ → ι) (A : Jet K n σ) :
    cop p _ K (rename (varMap n e) A) = renameBoth K e (cop p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (renameBoth K e) (Pt.map (C : Jet K n σ →+* O (Jet K n σ) (fun _ : σ => n))
      (uni p (fun _ : σ => n) K) s) = Pt.map (C : Jet K n ι →+* O (Jet K n ι) (fun _ : ι => n))
      (uni p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [Pt.map, WittVector.map_coeff, renameBoth, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, rename_uni_coeff]
  have h₂ : ∀ s : σ, WittVector.map (renameBoth K e) (uni p (fun _ : σ => n) (Jet K n σ) s) =
      uni p (fun _ : ι => n) (Jet K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, renameBoth, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_uni_coeff, rename_uni_coeff]
  have key : (cop p (fun _ : ι => n) K).toRingHom.comp (rename (varMap n e)).toRingHom =
      (renameBoth K e).comp (cop p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameBoth, cop, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, cop, ev, aeval_X]
      rw [← WittVector.map_coeff (renameBoth K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem pull_D {e : σ → ι} (he : Function.Injective e) (I : Mon fun _ : σ => n) (A : Jet K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (varMap n e) I) (pull p K n e A) := by
  rw [pull_eq_rename]
  show rename (varMap n e) ((cop p _ K A).coeff I) = (cop p _ K (rename (varMap n e) A)).coeff _
  rw [cop_rename]
  simp only [renameBoth, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (varMap_injective he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem pull_bar [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (bar p _ K h) = bar p _ K (rename e h) := by
  rw [pull_eq_rename]
  have key : (rename (varMap n e)).comp (bar p (fun _ : σ => n) K) = (bar p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, bar, aeval_X, rename_X, map_pow, rename_uni_coeff]
  exact DFunLike.congr_fun key h

theorem map_null₀_pull {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : Pt p κ (Jet K n σ))
    (r' : Pt p κ' (Jet K n ι)) (k : ℕ) (he' : Function.Injective e')
    (hr : ∀ i, AbcNumberFields.SharpDiscriminant.Core.Eqn n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (AbcNumberFields.null₀ p K n k r).map (pull p K n e).toLinearMap ≤ AbcNumberFields.null₀ p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (varMap n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_mem_dGe p K he' 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact rename_mem_dLe p K he' 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename, pull_ev]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end AbcNumberFields.SharpDiscriminant.RationalSystems

theorem AbcNumberFields.SharpDiscriminant.RationalSystems.pullFacts : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    AbcNumberFields.SharpDiscriminant.Rat.PullFacts p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (varMap n e) I, ?_, fun A => pull_D p K he I A⟩,
    fun S _ _ x A => by rw [pull_eq_rename]; exact ev_rename p K e x A, fun h => pull_bar p K e h,
    fun e' r r' k he' hr => map_null₀_pull p K e e' r r' k he' hr⟩
  · rw [pull_eq_rename]
    exact rename_mem_dLe p K he τ γ hA
  · rw [deg_mapDomain_varMap, Pi.one_comp]
