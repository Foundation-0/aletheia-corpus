module

public import AbcConjecture.Foundations.JetTheory.Variables

@[expose] public section

open Finsupp
noncomputable section
namespace AbcFoundations.JetTheory.LinearForms
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem name_inj₃ {l l' : ℕ} : nm q l = nm q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem coord_eq_iff (hq : 2 ≤ q) {l : ℕ} {ω ω' : NameSampleSpace} : coord q l ω = coord q l ω' ↔ ω (nm q l) = ω' (nm q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [coord, coord, h]⟩
  have lt : ∀ ω : NameSampleSpace, (ω (nm q l) : ℕ) < q := fun ω => (ω (nm q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : NameSampleSpace) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => coord q (ι l) ω
theorem ev_single (ω : NameSampleSpace) (l : ℕ) : ev q ι ω (single l 1) = coord q (ι l) ω := by simp [ev]
theorem ev_congr {ω ω' : NameSampleSpace} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (nm q (ι l)) = ω' (nm q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [coord, h l hl]

open Classical in
def put (ω : NameSampleSpace) (x : ℕ → ZMod q) : NameSampleSpace := fun n =>
  if h : ∃ l, nm q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem put_apply_of_ne (ω : NameSampleSpace) (x : ℕ → ZMod q) {n : Name} (h : ∀ l, nm q (ι l) ≠ n) : put ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem coord_updateCoords (hq : 2 ≤ q) (ω : NameSampleSpace) (x : ℕ → ZMod q) (l : ℕ) : coord q (ι l) (put ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', nm q (ι l') = nm q (ι l) := ⟨l, rfl⟩
  have size : Alphabet.size (nm q (ι l)) = q := Nat.sub_add_cancel hq
  rw [coord, put, dite_eq_left h, ι.injective (name_inj₃.1 h.choose_spec), Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem sample_ext (hq : 2 ≤ q) {ω ω' : NameSampleSpace} (h : ∀ l, coord q (ι l) ω = coord q (ι l) ω')
    (h' : ∀ n, (∀ l, nm q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, nm q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (coord_eq_iff hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : NameSampleSpace) : NameSampleSpace := put ι ω fun l => ev q ι ω (f (single l 1))
theorem ev_pull (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : NameSampleSpace) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [ev_single, pull, coord_updateCoords ι hq]
theorem pull_one (hq : 2 ≤ q) (ω : NameSampleSpace) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  sample_ext ι hq (fun l => by rw [← ev_single, ev_pull ι hq, Module.End.one_apply, ev_single]) fun _ => put_apply_of_ne ι _ _
theorem pull_mul (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : NameSampleSpace) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine sample_ext ι hq (fun l => ?_) fun n hn => ?_
  · rw [← ev_single, ← ev_single, ev_pull ι hq, ev_pull ι hq, ev_pull ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, put_apply_of_ne ι _ _ hn, put_apply_of_ne ι _ _ hn, put_apply_of_ne ι _ _ hn]

def act (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm NameSampleSpace where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_one ι hq ω
      right_inv ω := by rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_one ι hq ω }
  map_one' := Equiv.ext (pull_one ι hq)
  map_mul' g h := Equiv.ext (pull_mul ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem ev_act_symm (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : NameSampleSpace) (a : ℕ →₀ ZMod q) :
    ev q ι ((act ι hq g).symm ω) a = ev q ι ω (g a) := ev_pull ι hq _ ω a
theorem act_symm_off (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : NameSampleSpace) {n : Name}
    (h : ∀ l, nm q (ι l) ≠ n) : (act ι hq g).symm ω n = ω n :=
  put_apply_of_ne ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem renaming_of_forms (hq : 2 ≤ q) {π : Equiv.Perm NameSampleSpace} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (forms : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, nm q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (far : ∀ l ∉ T, g (single l 1) = single l 1) (near : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => nm q (ι l)) := by
  refine Renaming.inv (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, nm q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (coord_eq_iff hq).1 ?_
      rw [← ev_single, forms, far l fun hl => hn (Finset.mem_image_of_mem _ hl), ev_single]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (coord_eq_iff hq).1 ?_
    rw [← ev_single, ← ev_single, forms, forms]
    exact ev_congr ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (near l hl hk)⟩

end AbcFoundations.JetTheory.LinearForms
