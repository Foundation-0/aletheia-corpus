import SmallRange.TuplePair

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

namespace Bits

def Bit (D w C z s k : Z) :=
  ∃ i ∈ w, ∃ y ∈ C, pair i y ∈ s ∧ ∃ j ∈ w,
    Index D w z i j k ∧ (j = z ∨ ∃ n ∈ y, Next n j)

theorem bit_code (w c z s k : ι) :
    Expressible (fun M v => Bit M (v w) (v c) (v z) (v s) (v k)) := by
  unfold Bit
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj (index_code _ _ _ _ _)
  unfold Next
  firstOrder

def word (D s : Z) := omegaZ.sep (Bit D omegaZ (Cantor D) (natZ 0) s)

theorem word_fn (d : ModelsZF D) : Fn D (word D) := by
  unfold word
  apply Tm.sep d (Tm.const d.omega_mem)
  let f : Fin 5 → (Option Unit → Z) → Z :=
    ![fun _ => omegaZ,fun _ => Cantor D,fun _ => natZ 0,fun v => v (some ()),fun v => v none]
  have h (i) : Tm D (f i) := by
    fin_cases i
    · exact Tm.const d.omega_mem
    · exact Tm.const (cantor_mem d)
    · exact Tm.const (natZ_mem d 0)
    · exact Tm.var (some ())
    exact Tm.var none
  exact dynamic d (bit_code (0 : Fin 5) 1 2 3 4) f h

theorem word_mem (d : ModelsZF D) (a : s ∈ D) : word D s ∈ Cantor D :=
  mem_powers.mpr ⟨(word_fn d).val a,sep_subset⟩

theorem word_iff (d : ModelsZF D) (a : x ∈ omegaZ) (b : y ∈ omegaZ) :
    num D x y ∈ word D s ↔
      ∃ r ∈ Cantor D, pair x r ∈ s ∧ (y = natZ 0 ∨ ∃ n ∈ r, Next n y) := by
  rw [word,mem_sep,and_iff_right (num_mem d a b)]
  constructor
  · rintro ⟨i,c,r,v,u,j,l,h,z⟩
    obtain ⟨rfl,rfl⟩ := (num_inj d a b c l).mp ((index_iff d c l).mp h)
    exact ⟨_,v,u,z⟩
  rintro ⟨r,v,u,h⟩
  exact ⟨_,a,_,v,u,_,b,(index_iff d a b).mpr rfl,h⟩

theorem read (d : ModelsZF D) (a : x ∈ omegaZ) (h : y ∈ Cantor D)
    (l : pair x y ∈ s) (b : Tuple D s) (i : ℕ) :
    num D x (natZ (i+1)) ∈ word D s ↔ natZ i ∈ y := by
  rw [word_iff d a (natZ_in_omega _)]
  constructor
  · rintro ⟨r,_,e,g|⟨n,k,v⟩⟩
    · exact (Nat.succ_ne_zero _ (natZ_inj.mp g)).elim
    rw [b.uni e l] at k
    have p : n = natZ i := by
      have q := ((mem_powers.mp h).2 k)
      obtain ⟨j,rfl⟩ := omegaZ_cases q
      exact congrArg natZ (Nat.succ.inj (natZ_inj.mp
        ((natZ_step _).trans (next_iff.mp v).symm)))
    rwa [←p]
  exact fun k => ⟨_,h,l,.inr ⟨_,k,step _⟩⟩

theorem recover_sub (d : ModelsZF D) (a : Tuple D s) (b : Tuple D t)
    (e : word D s = word D t) : s ⊆ t := by
  intro z h
  obtain ⟨_,l,f⟩ := a.2
  obtain ⟨i,r,y,u,rfl⟩ := mem_prod.mp (f.1 h)
  have k := (isOrdinal_toZFSet Ordinal.omega0).mem_trans r l
  have p := (word_iff d k (natZ_in_omega 0) (s := s)).mpr ⟨y,u,h,.inl rfl⟩
  rw [e] at p
  obtain ⟨x,v,j,_⟩ := (word_iff d k (natZ_in_omega _)).mp p
  have eq : y = x := by
    ext n
    by_cases g : n ∈ omegaZ
    · obtain ⟨m,rfl⟩ := omegaZ_cases g
      rw [←read d k u h a m,e,read d k v j b]
    exact iff_of_false (fun r => g ((mem_powers.mp u).2 r)) (fun r => g ((mem_powers.mp v).2 r))
  rwa [eq]

end Bits
end
end VerificationMaster.SmallRange.Prefix
