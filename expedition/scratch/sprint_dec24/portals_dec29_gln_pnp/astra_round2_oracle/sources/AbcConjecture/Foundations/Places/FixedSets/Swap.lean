module

public import AbcConjecture.Foundations.Places.Groups

@[expose] public section

noncomputable section
namespace AbcFoundations
namespace NameSwap

theorem apply_of_notMem {g : Equiv.Perm (Omega Name)} {S : Finset Name} (hg : Renaming g S) (ω : Omega Name)
    {n : Name} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem fine_of_disjoint {g : Equiv.Perm (Omega Name)} {S I : Finset Name} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : Omega Name) : fine I (g ω) ω :=
  funext fun n => apply_of_notMem hg ω (Finset.disjoint_right.1 hd n.2)

private theorem comm_apply {g h : Equiv.Perm (Omega Name)} {S T : Finset Name} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : Omega Name) {n : Name} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [apply_of_notMem hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (fine_of_disjoint hh hd.symm ω)) ⟨n, hS⟩
  · rw [apply_of_notMem hg _ hS, apply_of_notMem hg _ hS, apply_of_notMem hh _ hn]

theorem commute_of_disjoint {g h : Equiv.Perm (Omega Name)} {S T : Finset Name} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (comm_apply hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact comm_apply hg hh hd ω hn

theorem renaming_conj {s g : Equiv.Perm (Omega Name)} {T T' : Finset Name} (hg : Renaming g T)
    (hfine : (fine T).move s = fine T') (hoff : (off T).move s = off T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← hfine, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change off T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change fine T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem fine_anti {I J : Finset Name} (h : I ⊆ J) : fine J ≤ fine I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem stab_mono {Z Z' : Var Name} (h : Z ≤ Z') : stab Z ≤ stab Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset Name)

def keep (S : Finset Name) : Subgroup (GG Name) :=
  stab (fine (I ∩ I')) ⊓ (symOn (S \ (I \ I'))).subgroupOf (GG Name)

variable {I I'}

theorem mem_keep {S : Finset Name} {g : GG Name} :
    g ∈ keep I I' S ↔ g ∈ stab (fine (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem keep_mono : Monotone (keep I I') := fun _ _ h _ hg =>
  mem_keep.2 ⟨hg.1, (mem_keep.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem keep_le (S : Finset Name) : keep I I' S ≤ stab (fine I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, hren⟩ := mem_keep.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact apply_of_notMem hren ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem exists_swap_conj (S : Finset Name) {g : GG Name} (hg : g ∈ stab (fine (I ∩ I'))) :
    ∃ s : GG Name, s ∈ stab (fine I') ∧ (∀ h ∈ keep I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ keep I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, invol, fresh, supp⟩ := exists_swap (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, hmove⟩ := exists_renaming_of_perm σ (fun n => congrArg (· + 2) (size n)) _ supp
  have fresh' : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    fresh.mono_right (hB.trans Finset.subset_union_left)
  have keeps : (⟨s, _, hs⟩ : GG Name) ∈ stab (fine I') := fine_of_disjoint hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      fresh' (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, keeps, fun h hh => Subtype.ext ?_, T.image σ, mem_keep.2 ⟨?_, ?_⟩⟩
  · refine commute_of_disjoint hs (mem_keep.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, fresh' ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have keeps' := stab_mono (fine_anti (Finset.inter_subset_right (s₁ := I))) keeps
    exact mul_mem (mul_mem keeps' hg) (inv_mem keeps')
  · have off_J : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn hJ => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm Name => τ t) invol
      exact Finset.disjoint_left.1 (fresh' Finset.subset_union_right) (Finset.mem_image.2 ⟨_, hJ, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint off_J]
    exact renaming_conj hT (hmove T).1 (hmove T).2

end NameSwap
end AbcFoundations
