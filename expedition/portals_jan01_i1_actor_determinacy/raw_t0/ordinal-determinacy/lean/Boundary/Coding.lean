import Boundary.Category

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Classical

def unpack (a : Z) := omegaZ.sep (fun i => insert i i ∈ a)

theorem unpack_real (m : ModelsZF D) (a : x ∈ Cantor D) : unpack x ∈ Cantor D := by
  have h := (mem_powers.mp a).1
  exact mem_powers.mpr ⟨Rel.sep m m.omega_mem (by uniform),sep_subset⟩

theorem two_codes (m : ModelsZF D) (a : x ∈ Cantor D) :
    (∃ y ∈ Cantor D, unpack y = x ∧ ∅ ∈ y) ∧
    (∃ y ∈ Cantor D, unpack y = x ∧ ∅ ∉ y) := by
  have w := m.omega_mem
  have h := (mem_powers.mp a).1
  have s := (mem_powers.mp a).2
  let y := omegaZ.sep fun j => ∃ i ∈ x, j = insert i i
  have b : y ∈ Cantor D := mem_powers.mpr ⟨Rel.sep m w (by uniform),sep_subset⟩
  have ne (i : Z) : insert i i ≠ (∅ : Z) :=
    fun t => notMem_empty i (t ▸ mem_insert i i)
  have l : (∅ : Z) ∉ y := fun k => by
    obtain ⟨_,i,_,e⟩ := mem_sep.mp k
    exact ne i e.symm
  have z : insert (∅ : Z) y ∈ Cantor D := by
    refine mem_powers.mpr ⟨m.adjoin m.empty (mem_powers.mp b).1,?_⟩
    intro i hi
    rcases mem_insert_iff.mp hi with rfl|v
    · simpa [natZ] using natZ_in_omega 0
    exact (mem_powers.mp b).2 v
  have t : unpack y = x := by
    apply real_ext (unpack_real m b) a
    intro n
    rw [unpack,mem_sep,and_iff_right (natZ_in_omega _),← natZ_step]
    constructor
    · intro v
      obtain ⟨_,i,hi,k⟩ := mem_sep.mp v
      obtain ⟨j,rfl⟩ := omegaZ_cases (s hi)
      rw [← natZ_step] at k
      exact Nat.succ.inj (natZ_inj.mp k) ▸ hi
    · exact fun v => mem_sep.mpr ⟨natZ_in_omega _,_,v,natZ_step _⟩
  refine ⟨⟨_,z,?_,mem_insert _ _⟩,_,b,t,l⟩
  apply Eq.trans _ t
  ext i
  simp only [unpack,mem_sep,mem_insert_iff,ne i,false_or]

def rowCode (F a i : Z) := omegaZ.sep fun j => ∃ n ∈ a, pair n (pair i j) ∈ F

theorem row_real (m : ModelsZF D) (hf : F ∈ D) (a : x ∈ Cantor D) (b : i ∈ omegaZ) :
    rowCode F x i ∈ Cantor D := by
  have h := (mem_powers.mp a).1
  have e := m.trans _ m.omega_mem b
  exact mem_powers.mpr ⟨Rel.sep m m.omega_mem (by model),sep_subset⟩

theorem countable_image (m : ModelsZF D) :
    ImageOf D (Cantor D) (CountableIn D (Cantor D)) := by
  obtain ⟨F,hf,u,c⟩ := Limit.Packing.square (γ := Ordinal.omega0) m m.omega_mem le_rfl
  have w := m.omega_mem
  have e := m.empty
  let decode := fun y => if (∅ : Z) ∈ y then im omegaZ (rowCode F (unpack y)) else ∅
  have old : Fn D decode := by unfold decode rowCode unpack; uniform
  apply image_fn m (cantor_mem m) old
  · intro y a
    unfold decode
    split
    · have q := unpack_real m a
      have t := (mem_powers.mp q).1
      have z := im_count (s := omegaZ) m (omega_small m (X := omegaZ) (fun _ k => k))
        (f := rowCode F (unpack y)) (by unfold rowCode; model)
      apply subset_count m z (countable_parts z).1 (fun _ k => k)
      intro x k
      obtain ⟨i,b,rfl⟩ := im_iff.mp k
      exact row_real m hf q b
    · exact empty_small m
  intro s a
  have r := (countable_parts a).2
  rcases (mem_sep.mp a).2 with no|⟨g,hg,fn,t⟩
  · have b : s = ∅ := by
      ext x
      exact iff_of_false (fun h => no ⟨_,h,rfl⟩) (notMem_empty _)
    refine ⟨∅,mem_powers.mpr ⟨m.empty,fun _ h => (notMem_empty _ h).elim⟩,?_⟩
    simp only [decode,notMem_empty,ite_false,b]
  let x := omegaZ.sep fun n => ∃ i ∈ omegaZ, ∃ j ∈ omegaZ,
    pair n (pair i j) ∈ F ∧ j ∈ ev g i
  have hx : x ∈ Cantor D := mem_powers.mpr ⟨Rel.sep m w (by model),sep_subset⟩
  have eq (i : Z) (a : i ∈ omegaZ) : rowCode F x i = ev g i := by
    ext j
    rw [rowCode,mem_sep]
    constructor
    · rintro ⟨_,n,b,k⟩
      obtain ⟨_,_,_,_,_,l,z⟩ := mem_sep.mp b
      obtain ⟨rfl,rfl⟩ := pair_inj.mp (u k l)
      exact z
    · intro z
      have b := (mem_powers.mp (r (value fn a))).2 z
      obtain ⟨n,hn,k⟩ := c _ (pair_mem_prod.mpr ⟨a,b⟩)
      exact ⟨b,n,mem_sep.mpr ⟨hn,_,a,_,b,k,z⟩,k⟩
  obtain ⟨y,hy,v,b⟩ := (two_codes m hx).1
  refine ⟨_,hy,?_⟩
  unfold decode
  rw [ite_eq_left b,v]
  ext z
  rw [im_iff]
  constructor
  · rintro ⟨i,k,rfl⟩
    rw [eq _ k]
    exact value fn k
  · intro hz
    obtain ⟨i,k,l⟩ := t z hz
    exact ⟨_,k,(eq _ k).trans (ev_eq (isFunc_iff.mp fn).2.1 l)⟩


end
end UniversalDet.Boundary

