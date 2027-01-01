import UniversalDet.SearchCollapse

/-! Finite-support permutations of the natural-number coordinate of
the full Lévy collapse. Swapping two equal blocks suffices. -/
namespace UniversalDet.Search.Code.Collapse
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M p q x y b z : Z} {δ : Ord}

def flipRow (k n : ℕ) := if n < k then n+k else if n < 2*k then n-k else n

theorem flipRow_inv (k n : ℕ) : flipRow k (flipRow k n) = n := by
  unfold flipRow
  split_ifs <;> omega

theorem flipRow_inj (k : ℕ) : Function.Injective (flipRow k) :=
  Function.LeftInverse.injective (flipRow_inv k)

def rowGraph (k : ℕ) : Z :=
  ZFSet.range fun i : Fin (2*k) => P₂ (natZ i.val) (natZ (flipRow k i.val))

theorem rowGraph_in (m : ModelsZF M) (k : ℕ) : rowGraph k ∈ M := by
  let f := fun i : Fin (2*k) => P₂ (natZ i.val) (natZ (flipRow k i.val))
  apply Forcing.finite_mem m
  · exact ⟨List.ofFn f,fun z => by simp [rowGraph,f]⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact m.ordered (natZ_mem m _) (natZ_mem m _)

def Switch (k G i j : Z) := (i ∈ k ∧ P₂ i j ∈ G) ∨ (i ∉ k ∧ i = j)

theorem switch_iff (k n : ℕ) : Switch (natZ (2*k)) (rowGraph k) (natZ n) y ↔
    natZ (flipRow k n) = y := by
  unfold Switch
  rw [natZ_lt]
  constructor
  · rintro (⟨_,e⟩|⟨h,rfl⟩)
    · obtain ⟨i,h⟩ := mem_range.mp e
      obtain ⟨hi,hy⟩ := pair_inj.mp h
      rw [← natZ_inj.mp hi]
      exact hy
    · rw [flipRow,ite_eq_right (by omega),ite_eq_right h]
  · rintro rfl
    by_cases h : n < 2*k
    · exact .inl ⟨h,mem_range.mpr ⟨⟨n,h⟩,rfl⟩⟩
    · exact .inr ⟨h,by rw [flipRow,ite_eq_right (by omega),ite_eq_right h]⟩

def cell (i : ℕ) (b z : Z) := P₂ (P₂ (natZ i) b) z

theorem cell_inj {i j : ℕ} :
    cell i b x = cell j y z ↔ i = j ∧ b = y ∧ x = z := by
  simp [cell,pair_inj,natZ_inj,and_assoc]

def coords (t : Z) (a : ℕ × Z × Z) := t = cell a.1 a.2.1 a.2.2

open Classical in
def parse (t : Z) : ℕ × Z × Z := if h : ∃ a, coords t a then h.choose else (0,∅,∅)

theorem parse_cell (i : ℕ) (b z : Z) : parse (cell i b z) = (i,b,z) := by
  have h : ∃ a, coords (cell i b z) a := ⟨(i,b,z),rfl⟩
  rw [parse,dite_eq_left h]
  obtain ⟨hi,hb,hz⟩ := cell_inj.mp h.choose_spec
  exact Prod.ext hi.symm (Prod.ext hb.symm hz.symm)

def shift (k : ℕ) (t : Z) := cell (flipRow k (parse t).1) (parse t).2.1 (parse t).2.2
def act (k : ℕ) (p : Z) := ZFSet.range (fun a : p => shift k a.val)

theorem shift_cell (k i : ℕ) (b z : Z) :
    shift k (cell i b z) = cell (flipRow k i) b z := by rw [shift,parse_cell]

theorem act_mem {k : ℕ} : z ∈ act k p ↔ ∃ y ∈ p, shift k y = z := by
  rw [act,mem_range]
  exact ⟨fun ⟨a,e⟩ => ⟨_,a.property,e⟩,fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,e⟩⟩

theorem act_mono {k : ℕ} (h : p ⊆ q) : act k p ⊆ act k q := by
  intro z hz
  obtain ⟨y,hy,e⟩ := act_mem.mp hz
  exact act_mem.mpr ⟨_,h hy,e⟩

theorem as_cell (h : LevyCondition δ p) (hz : z ∈ p) :
    ∃ i : ℕ, ∃ b ∈ δ.toZFSet, ∃ y ∈ b, z = cell i b y := by
  obtain ⟨a,ha,b,hb,y,hy,rfl⟩ := h.2.2 z hz
  obtain ⟨n,rfl⟩ := omegaZ_cases ha
  exact ⟨n,b,hb,y,hy,rfl⟩

theorem shifted (h : LevyCondition δ p) (k : ℕ) (hz : z ∈ act k p) :
    ∃ i : ℕ, ∃ b ∈ δ.toZFSet, ∃ y ∈ b, cell i b y ∈ p ∧ z = cell (flipRow k i) b y := by
  obtain ⟨a,ha,rfl⟩ := act_mem.mp hz
  obtain ⟨i,b,hb,y,hy,rfl⟩ := as_cell h ha
  exact ⟨i,b,hb,y,hy,ha,shift_cell k i b y⟩

theorem act_valid (h : LevyCondition δ p) (k : ℕ) : LevyCondition δ (act k p) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨l,hl⟩ := h.1
    exact ⟨l.map (shift k),fun z => by simp only [act_mem,List.mem_map,hl]⟩
  · intro a x y hx hy
    obtain ⟨i,b,_,z,_,h1,e1⟩ := shifted h k hx
    obtain ⟨j,c,_,w,_,h2,e2⟩ := shifted h k hy
    obtain ⟨ha,rfl⟩ := pair_inj.mp e1
    obtain ⟨hb,rfl⟩ := pair_inj.mp e2
    obtain ⟨hi,rfl⟩ := pair_inj.mp (ha.symm.trans hb)
    obtain rfl := flipRow_inj k (natZ_inj.mp hi)
    exact h.2.1 h1 h2
  · intro a ha
    obtain ⟨i,b,hb,z,hz,_,e⟩ := shifted h k ha
    exact ⟨_,natZ_in_omega (flipRow k i),b,hb,z,hz,e⟩

theorem act_inv (h : LevyCondition δ p) (k : ℕ) : act k (act k p) = p := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := act_mem.mp hz
    obtain ⟨i,b,_,y,_,hy,rfl⟩ := shifted h k ha
    rw [shift_cell,flipRow_inv]
    exact hy
  · intro hz
    obtain ⟨i,b,_,y,_,rfl⟩ := as_cell h hz
    exact act_mem.mpr ⟨_,act_mem.mpr ⟨_,hz,rfl⟩,
      by rw [shift_cell,shift_cell,flipRow_inv]⟩

theorem act_cell (h : LevyCondition δ p) (k n : ℕ) :
    cell (flipRow k n) b z ∈ act k p ↔ cell n b z ∈ p := by
  constructor
  · intro hz
    have hh := (act_mem (k := k)).mpr ⟨_,hz,rfl⟩
    rw [act_inv h,shift_cell,flipRow_inv] at hh
    exact hh
  · exact fun hz => act_mem.mpr ⟨_,hz,shift_cell k n b z⟩

end
end UniversalDet.Search.Code.Collapse
