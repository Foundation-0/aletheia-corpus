import Foundations.JoinCode

/-! Decoding in any transitive ZF model containing the list, the
alphabet and the subset of positions. -/
namespace UniversalDet.Foundations.Join
noncomputable section
open ZFSet Search.Code Iteration
variable {M V K D F C T x : Z} {v : ℕ → Z}

def Read (F T n x : Z) := ∃ i ∈ T, pair i (pair n x) ∈ F

theorem read_code {ι : Type} (f t n x : ι) :
    Expressible (fun _ r => Read (r f) (r t) (r n) (r x)) := by
  unfold Read
  apply Expressible.bounded
  apply Construct.triple_code

theorem read_pack (m : ModelsZF M) (hf : F ∈ M) (hp : seqZ v ∈ M)
    (big : omegaZ ⊆ K) (u : UniqueValues F) (cover : Covers D (prod K K) F)
    (n : ℕ) (hx : x ∈ K) : Read F (pack M K D F (seqZ v)) (natZ n) x ↔ x ∈ v n := by
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨a,_,k,j,_,z,_,eq,S,_,r,h⟩ := (mem_sep.mp hi).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((u e k).trans eq)
    rwa [(seqZ_apply _ _ _).mp r]
  intro h
  obtain ⟨i,hi,e⟩ := cover _ (pair_mem_prod.mpr ⟨big (natZ_in_omega n),hx⟩)
  have t := (seqZ_apply v n _).mpr rfl
  exact ⟨_,mem_sep.mpr ⟨hi,_,snd_in m.trans (m.trans _ hf e),e,_,natZ_in_omega n,
    _,hx,rfl,_,snd_in m.trans (m.trans _ hp t),t,h⟩,e⟩

theorem decode (m : ModelsZF V) (hk : K ∈ V) (hf : F ∈ V) (hc : C ∈ V) (ht : T ∈ V)
    (sub : ∀ S ∈ C, S ⊆ K) (hv : ∀ n, v n ∈ C)
    (r : ∀ n : ℕ, ∀ x ∈ K, Read F T (natZ n) x ↔ x ∈ v n) :
    seqZ v ∈ V := by
  have c : Expressible (fun _ (w : Option (Fin 5) → Z) =>
      ∃ n ∈ w (some 0), ∃ S ∈ w (some 1), w none = pair n S ∧
        ∀ x ∈ w (some 2), x ∈ S ↔ Read (w (some 3)) (w (some 4)) n x) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply Expressible.boundedAll
    apply Expressible.iff
    · firstOrder
    apply read_code
  have hm := c.sep m (m.product m.omega_mem hc) ![omegaZ,C,K,F,T]
    (by intro i; fin_cases i; exact m.omega_mem; exact hc; exact hk; exact hf; exact ht)
  suffices seqZ v = (prod omegaZ C).sep (fun z =>
      ∃ n ∈ omegaZ, ∃ S ∈ C, z = pair n S ∧ ∀ x ∈ K, x ∈ S ↔ Read F T n x) by
    rw [this]
    exact hm
  ext z
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := mem_range.mp h
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,hv n⟩,_,natZ_in_omega n,_,hv n,
      rfl,fun x hx => (r n x hx).symm⟩
  intro h
  obtain ⟨j,hj,S,hs,rfl,k⟩ := (mem_sep.mp h).2
  obtain ⟨n,rfl⟩ := omegaZ_cases hj
  apply (seqZ_apply _ _ _).mpr
  ext x
  exact ⟨fun a => (k _ (sub _ (hv n) a)).mpr ((r _ _ (sub _ (hv n) a)).mpr a),
    fun a => (r _ _ (sub _ hs a)).mp ((k _ (sub _ hs a)).mp a)⟩

end
end UniversalDet.Foundations.Join
