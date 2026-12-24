/- Reading edition
Constructs disjointly supported renamed copies and shows how to match prescribed
nondegenerate coordinates while preserving mutual independence and independence from
another variable.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.AuxiliaryBounds.I.IndependenceOfCoordinateFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

namespace CoordinateRenaming

theorem exists_disjoint_renamed_supports {D Γ : Type} [DecidableEq D] {V : SampleDomain → Γ} (hV : Loc V) (J : Finset CoordSlot)
    (s : Finset D) : ∃ (h : D → RenamingGroup) (I : D → Finset CoordSlot), (∀ j ∈ s, DependsOn (rename2 (h j) V) (I j : Set CoordSlot)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := exists_rename_depends_on_disjoint hV (J ∪ s.biUnion I)
    have hDisjointJIPrime : Disjoint J I' := (Finset.disjoint_union_left.1 hd).1
    have hs : ∀ j ∈ s, Disjoint (I j) I' := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    have hMemNeA : ∀ j ∈ s, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hg
      · simp only [Function.update_of_ne (hMemNeA j hj)]
        exact h1 j hj
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hDisjointJIPrime
      · simp only [Function.update_of_ne (hMemNeA j hj)]
        exact h2 j hj
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hia | his
      · subst hia
        rcases Finset.mem_insert.1 hj with hjEq3 | hjs
        · exact absurd hjEq3.symm hij
        · simp only [Function.update_self, Function.update_of_ne (hMemNeA j hjs)]
          exact (hs j hjs).symm
      · rcases Finset.mem_insert.1 hj with hjEq3 | hjs
        · subst hjEq3
          simp only [Function.update_self, Function.update_of_ne (hMemNeA i his)]
          exact hs i his
        · simp only [Function.update_of_ne (hMemNeA i his), Function.update_of_ne (hMemNeA j hjs)]
          exact h3 i his j hjs hij

theorem depends_on_pi_bi_union {D : Type} [Fintype D] {Γ : D → Type} {Y : ∀ j, SampleDomain → Γ j} {I : D → Finset CoordSlot}
    (h : ∀ j, DependsOn (Y j) (I j : Set CoordSlot)) :
    DependsOn (fun ω j => Y j ω) ((Finset.univ.biUnion I : Finset CoordSlot) : Set CoordSlot) := by
  intro x y hxy
  funext j
  exact h j fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩))

theorem mutuallyIndep_rename {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z) (g : RenamingGroup) :
    mutuallyIndep fun α => rename2 g (Z α) := by
  refine ⟨fun α => (h.1 α).rename2 g, fun c => ?_⟩
  have hl : Loc fun ω => ∀ α, Z α ω = c α := (Loc.stack h.1).comp (fun z => ∀ α, z α = c α)
  rw [show (fun ω => ∀ α, rename2 g (Z α) ω = c α) = rename2 g (fun ω => ∀ α, Z α ω = c α) from rfl, prob_rename g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hl' : Loc fun ω => Z α ω = c α := (h.1 α).comp (fun z => z = c α)
  rw [show (fun ω => rename2 g (Z α) ω = c α) = rename2 g (fun ω => Z α ω = c α) from rfl, prob_rename g hl']

end CoordinateRenaming

theorem indep_families_of_indep_pairs {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, SampleDomain → Γ α} {B : ∀ α, SampleDomain → Δ α}
    (h : mutuallyIndep fun α => pair2 (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  classical
  haveI : ∀ α, Fintype (Set.range (pair2 (A α) (B α))) := fun α => (h.1 α).finite_range2.fintype
  let T : ∀ α, SampleDomain → Set.range (pair2 (A α) (B α)) := fun α ω => ⟨pair2 (A α) (B α) ω, ω, rfl⟩
  have hT : mutuallyIndep T := by
    refine ⟨fun α => (h.1 α).of_determined fun ω ω' e => Subtype.ext e, fun c => ?_⟩
    have e1 : prob (fun ω => ∀ α, T α ω = c α) = prob (fun ω => ∀ α, pair2 (A α) (B α) ω = (c α).1) :=
      prob_congr fun ω => forall_congr' fun α => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [e1, h.2 fun α => (c α).1]
    exact Finset.prod_congr rfl fun α _ => prob_congr fun ω => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  exact ZeroEstimates.indep_families_of_coordinatewise hT (A := A) (B := B) (fun α ω ω' e => congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e => congrArg Prod.snd (congrArg Subtype.val e)) h'

theorem exists_indep_renamings_matching {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → SampleDomain → Γ}
    (hL : Uniform2 fun ω j => L j ω) {Z : SampleDomain → Θ} (hi : Indep (fun ω j => L j ω) Z) {ℓ : SampleDomain → Γ} (hℓ : Uniform2 ℓ)
    {W : SampleDomain → Δ} (hW : Loc W) :
    ∃ g : D → RenamingGroup, (∀ j, rename2 (g j) ℓ = L j) ∧ mutuallyIndep (fun j => pair2 (L j) (rename2 (g j) W)) ∧
      Indep (fun ω j => (L j ω, rename2 (g j) W ω)) Z := by
  obtain ⟨hJ, hZDependsOnJ⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := CoordinateRenaming.exists_disjoint_renamed_supports (hℓ.1.pair2 hW) hJ (Finset.univ : Finset D)
  let C : D → SampleDomain → Γ × Δ := fun j => rename2 (h j) (pair2 ℓ W)
  have hCDependsOn : ∀ j, DependsOn (C j) (I j : Set CoordSlot) := fun j => h1 j (Finset.mem_univ _)
  have hPairwiseDisjoint : Pairwise fun i j => Disjoint (I i) (I j) := fun i j hij =>
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) hJ :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => (h2 j (Finset.mem_univ _)).symm
  have hRenameDependsOn : ∀ j, DependsOn (rename2 (h j) ℓ) (I j : Set CoordSlot) := fun j =>
    dependsOn_of_determined (hCDependsOn j) fun ω ω' e => congrArg Prod.fst e
  have hRenameFamilyNondeg : Uniform2 fun ω j => rename2 (h j) ℓ ω :=
    nondegenerate_family_iff.2 ⟨fun j => hℓ.rename2 (h j), joint_indep_of_disjoint_supports hRenameDependsOn hPairwiseDisjoint⟩
  have hRenameFamilyIndepZ : Indep (fun ω j => rename2 (h j) ℓ ω) Z := indep_of_disjoint_supports (CoordinateRenaming.depends_on_pi_bi_union hRenameDependsOn) hZDependsOnJ hdis
  obtain ⟨k, hOneLeK, hConjPair⟩ := conj_pair (hRenameFamilyIndepZ.1.pair2 hRenameFamilyIndepZ.2.1) (hi.1.pair2 hi.2.1)
    (same_law_pair_of_indep hRenameFamilyIndepZ hi (same_law_of_nondegenerate hRenameFamilyNondeg hL) fun _ => rfl)
  have c1 : ∀ j, rename2 (k * h j) ℓ = L j := by
    intro j
    rw [rename_mul]
    funext ω
    exact congrFun (congrFun hOneLeK ω) j
  have c2 : ∀ j, pair2 (L j) (rename2 (k * h j) W) = rename2 k (C j) := by
    intro j
    rw [← c1 j, rename_mul, rename_mul]
    rfl
  refine ⟨fun j => k * h j, c1, ?_, ?_⟩
  · rw [show (fun j => pair2 (L j) (rename2 (k * h j) W)) = fun j => rename2 k (C j) from funext c2]
    exact CoordinateRenaming.mutuallyIndep_rename (joint_indep_of_disjoint_supports hCDependsOn hPairwiseDisjoint) k
  · have e : (fun ω j => (L j ω, rename2 (k * h j) W ω)) = rename2 k (fun ω j => C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have hCFamilyIndepZ : Indep (fun ω j => C j ω) Z := indep_of_disjoint_supports (CoordinateRenaming.depends_on_pi_bi_union hCDependsOn) hZDependsOnJ hdis
    have := hCFamilyIndepZ.rename2 k
    rw [hConjPair] at this
    rw [e]
    exact this

end ZeroEstimates.Field
