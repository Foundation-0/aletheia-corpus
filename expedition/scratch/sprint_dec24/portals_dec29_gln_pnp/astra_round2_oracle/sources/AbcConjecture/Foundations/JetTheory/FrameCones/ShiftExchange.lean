module

public import AbcConjecture.Foundations.JetTheory.FrameCones.Defs
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FrameCones
variable {q : ℕ} {Γ Δ : Type}

theorem varMove_mul_apply (g g' : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ (g * g') Z = variableMap₂ g (variableMap₂ g' Z) := rfl

theorem name_inj₂ {a b : ℕ} : nm q a = nm q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem ιE_ne_ιO (a b : ℕ) : ιE a ≠ ιO b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem mem_initialNames {ι : ℕ ↪ ℕ} {d : ℕ} {n : Name} : n ∈ nms q ι d ↔ ∃ l < d, nm q (ι l) = n := by
  simp [nms]
theorem oddName_notMem_evenNames (d l : ℕ) : nm q (ιO l) ∉ nms q ιE d := fun h =>
  let ⟨m, _, e⟩ := mem_initialNames.1 h
  ιE_ne_ιO m l (name_inj₂.1 e)
theorem disjoint_initialNames {ι : ℕ ↪ ℕ} {I : Finset Name} (h : ∀ l, nm q (ι l) ∉ I) (d : ℕ) : Disjoint I (nms q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := mem_initialNames.1 hn; e ▸ h l
theorem disjoint_evenNames_oddNames (d d' : ℕ) : Disjoint (nms q ιE d) (nms q ιO d') := disjoint_initialNames (oddName_notMem_evenNames d) d'

theorem coord_dependsOn {I : Finset Name} {l : ℕ} (h : nm q l ∈ I) : DependsOn (coord q l) (I : Set Name) :=
  fun _ _ e => by rw [coord, coord, e _ h]

theorem renaming_ext_coord (hq : 2 ≤ q) {g g' : Ren} {I : Finset Name} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, nm q l = n ∧ variableMap₂ g (coord q l) = variableMap₂ g' (coord q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have same : Setoid.ker (coord q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [is_coord hq l] at same
    exact Supp.fine_iff.1 same _ (Finset.mem_singleton_self _)
  · exact (Supp.off_iff.1 (hg.inv.1 ω) n hn).trans (Supp.off_iff.1 (hg'.inv.1 ω) n hn).symm

theorem renameVar_form {ι : ℕ ↪ ℕ} {g : Ren} {a : ℕ →₀ ZMod q} {f : ℕ → NameSampleSpace → ZMod q}
    (h : ∀ l ∈ a.support, variableMap₂ g (coord q (ι l)) = f l) :
    variableMap₂ g (form q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem unif_swap [Fintype Γ] [Fintype Δ] {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} (h : Unif (pair A B)) : Unif (pair B A) :=
  let ⟨hA, hB, hi⟩ := unif_pair_iff.1 h
  unif_pair_iff.2 ⟨hB, hA, hi.symm⟩
theorem unif_shear [Fintype Γ] [AddCommGroup Γ] {A B : NameSampleSpace → Γ} (h : Unif (pair A B)) :
    Unif (pair (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := unif_pair_iff.1 h
  let ⟨hA', hi'⟩ := hi.shear hA Equiv.addRight
  unif_pair_iff.2 ⟨hA', hB, hi'⟩
theorem sameLaw_of_unif [Fintype Γ] {A B : NameSampleSpace → Γ} (hA : Unif A) (hB : Unif B) : SameLaw A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset Name := (s.image fun l => nm q (ιE l)) ∪ s.image fun l => nm q (ιO l)
theorem mem_both {s : Finset ℕ} {n : Name} : n ∈ both q s ↔ ∃ l ∈ s, nm q (ιE l) = n ∨ nm q (ιO l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem renameVar_coord_of_notMem {g : Ren} {I : Finset Name} (hg : Renaming g.1 I) {l : ℕ} (h : nm q l ∉ I) :
    variableMap₂ g (coord q l) = coord q l :=
  Renaming.varMove_eq_of_disjoint hg (Finset.disjoint_singleton_right.2 h) (coord_dependsOn (Finset.mem_singleton_self _))

def ShiftOn (q : ℕ) (s : Finset ℕ) (σ : Ren) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  variableMap₂ σ (coord q (ιE l)) = (fun ω => coord q (ιE l) ω + coord q (ιO l) ω) ∧ variableMap₂ σ (coord q (ιO l)) = coord q (ιO l)
theorem isShift_iff {p j d : ℕ} {σ : Ren} : IsShift p j d σ ↔ ShiftOn (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [IsShift, ShiftOn, Finset.mem_range]
  rfl

theorem uniform_pair_even_odd_coords [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    Unif (pair (fun ω (l : s) => coord q (ιE l) ω) fun ω (l : s) => coord q (ιO l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => coord q (ι l) ω)
      ((s.image fun l => nm q (ι l) : Finset Name) : Set Name) := fun ι _ _ e =>
    funext fun l => coord_dependsOn (Finset.mem_image_of_mem (fun l => nm q (ι l)) l.2) e
  refine unif_pair_iff.2 ⟨unif_coord hq ((Function.Embedding.subtype _).trans ιE),
    unif_coord hq ((Function.Embedding.subtype _).trans ιO), indep_of_disjoint (dep ιE) (dep ιO) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact ιE_ne_ιO a b (name_inj₂.1 e).symm

theorem exists_shiftOn [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, ShiftOn q s σ := by
  have E : ∀ l : s, DependsOn (coord q (ιE l)) (both q s : Set Name) := fun l =>
    coord_dependsOn (mem_both.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (coord q (ιO l)) (both q s : Set Name) := fun l =>
    coord_dependsOn (mem_both.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (sameLaw_of_unif (uniform_pair_even_odd_coords hq s) (unif_shear (uniform_pair_even_odd_coords hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace ShiftOn
variable {s t : Finset ℕ} {σ σ' : Ren}

theorem varMove_shift_form_even (h : ShiftOn q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    variableMap₂ σ (form q ιE a) = fun ω => form q ιE a ω + form q ιO a ω := by
  rw [renameVar_form fun l hl => (h.2 l (ha hl)).1]
  simp only [form, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem varMove_shift_form_odd (h : ShiftOn q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : variableMap₂ σ (form q ιO a) = form q ιO a :=
  renameVar_form fun l hl => (h.2 l (ha hl)).2
end ShiftOn

theorem rho_coord (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : FinitaryGLRing (ZMod q)) (l : ℕ) :
    variableMap₂ (rho q ι g) (coord q (ι l)) = form q ι (g.1 (Finsupp.single l 1)) := by
  rw [← form_single, rho_form ι hq]

theorem ShiftOn.comm (hq : 2 ≤ q) {d : ℕ} {σ : Ren} (h : ShiftOn q (Finset.range d) σ) {g : FinitaryGLRing (ZMod q)}
    (hg : FinitaryGLRing.MemFiniteLevel g d) : σ * (rho q ιE g * rho q ιO g) = rho q ιE g * rho q ιO g * σ := by
  have rE := rho_renaming ιE hq hg
  have rO := rho_renaming ιO hq hg
  have r : Renaming (rho q ιE g * rho q ιO g).1 (both q (Finset.range d)) :=
    (rE.mono Finset.subset_union_left).mul (rO.mono Finset.subset_union_right)
  have moveE : ∀ l < d, variableMap₂ (rho q ιE g * rho q ιO g) (coord q (ιE l)) = form q ιE (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [varMove_mul_apply, Renaming.varMove_eq_of_disjoint rO (disjoint_evenNames_oddNames d d).symm (coord_dependsOn (mem_initialNames.2 ⟨l, hl, rfl⟩)),
        rho_coord hq]
  have moveO : ∀ l < d, variableMap₂ (rho q ιE g * rho q ιO g) (coord q (ιO l)) = form q ιO (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [varMove_mul_apply, rho_coord hq, Renaming.varMove_eq_of_disjoint rE (disjoint_evenNames_oddNames d d) (form_dependsOn ιO (hg.2 l hl))]
  refine renaming_ext_coord hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := mem_both.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [varMove_mul_apply, moveE l hl', h.varMove_shift_form_even (hg.2 l hl'), varMove_mul_apply _ σ, (h.2 l hl).1, ← moveE l hl', ← moveO l hl']
    rfl
  · rw [varMove_mul_apply, moveO l hl', h.varMove_shift_form_odd (hg.2 l hl'), varMove_mul_apply _ σ, (h.2 l hl).2, moveO l hl']

def flip (q d : ℕ) (n : Name) : Name :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem flip_E {d l : ℕ} (h : l < d) : flip q d (nm q (ιE l)) = nm q (ιO l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem flip_O {d l : ℕ} (h : l < d) : flip q d (nm q (ιO l)) = nm q (ιE l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem flip_size (d : ℕ) (n : Name) : (flip q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show flip q d n = _ from ite_eq_left h]
  · rw [show flip q d n = _ from ite_eq_right h]
theorem flip_of_notMem {d : ℕ} {n : Name} (h : n ∉ both q (Finset.range d)) : flip q d n = n := by
  refine ite_eq_right fun hn => h (mem_both.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem flip_involutive (q d : ℕ) : Function.Involutive (flip q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := mem_both.1 hn <;> rw [Finset.mem_range] at hl
    · rw [flip_E hl, flip_O hl]
    · rw [flip_O hl, flip_E hl]
  · rw [flip_of_notMem hn, flip_of_notMem hn]

theorem exists_flip (hq : 2 ≤ q) (d : ℕ) : ∃ τ : Ren,
    (∀ g : FinitaryGLRing (ZMod q), FinitaryGLRing.MemFiniteLevel g d → τ * rho q ιE g = rho q ιO g * τ) ∧ ∀ l < d,
      (fine {nm q (ιE l)}).move τ.1 = fine {nm q (ιO l)} ∧ (off {nm q (ιE l)}).move τ.1 = off {nm q (ιO l)} := by
  obtain ⟨t, ht, letter, move⟩ := exists_renaming_of_perm (flip_involutive q d).toPerm
    (fun n => congrArg (· + 2) (flip_size d n)) _ fun _ => flip_of_notMem
  let τ : Ren := ⟨t, _, ht⟩
  have co : ∀ {a b}, flip q d (nm q a) = nm q b → variableMap₂ τ (coord q a) = coord q b := fun {a b} e => funext fun ω => by
    have := letter (t.symm ω) (nm q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have rE := rho_renaming ιE hq hg
    have rO := rho_renaming ιO hq hg
    refine renaming_ext_coord hq (ht.mul (rE.mono Finset.subset_union_left)) ((rO.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := mem_both.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [varMove_mul_apply, varMove_mul_apply, co (flip_E hl), rho_coord hq, rho_coord hq]
      exact renameVar_form fun m hm => co (flip_E (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [varMove_mul_apply, varMove_mul_apply, renameVar_coord_of_notMem rE (oddName_notMem_evenNames d l), co (flip_O hl),
        Renaming.varMove_eq_of_disjoint rO (disjoint_evenNames_oddNames d d).symm (coord_dependsOn (mem_initialNames.2 ⟨l, hl, rfl⟩))]
  · have := move {nm q (ιE l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, flip_E hl] at this

end AbcFoundations.JetTheory.FrameCones
