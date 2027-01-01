import Foundations.PairImages

/-! Encode an ω-sequence of subsets of K by the positions of its
entries in an ordered list of the square of K. -/
namespace UniversalDet.Foundations.Join
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Iteration
variable {M K D F C p i x : Z} {δ : Ord} {s : OrdinaryTower M δ} {ι : Type}

def Bit (M w K F p i : Z) :=
  ∃ a ∈ M, pair i a ∈ F ∧ ∃ n ∈ w, ∃ x ∈ K, a = pair n x ∧
    ∃ S ∈ M, pair n S ∈ p ∧ x ∈ S

def pack (M K D F p : Z) := D.sep (Bit M omegaZ K F p)

theorem bit_code (w k f p i : ι) :
    Expressible (fun M v => Bit M (v w) (v k) (v f) (v p) (v i)) := by
  unfold Bit
  firstOrder

theorem pack_mem (m : ModelsZF M) (hk : K ∈ M) (hd : D ∈ M) (hf : F ∈ M) (hp : p ∈ M) :
    pack M K D F p ∈ M :=
  (bit_code (ι := Option (Fin 4)) (some 0) (some 1) (some 2) (some 3) none).sep m hd
    ![omegaZ,K,F,p] (by intro j; fin_cases j; exact m.omega_mem; exact hk; exact hf; exact hp)

theorem bit_abs {V : Z} (_m : M.IsTransitive) (n : V.IsTransitive) (hf : F ∈ V) (hp : p ∈ V)
    (k : Bit M omegaZ K F p i) : Bit V omegaZ K F p i := by
  obtain ⟨a,_,e,j,hj,x,hx,r,S,_,d,l⟩ := k
  exact ⟨_,snd_in n (n _ hf e),e,_,hj,_,hx,r,_,snd_in n (n _ hp d),d,l⟩

theorem pack_image (m : ModelsZF M) (j : Image M) (hk : K ∈ M)
    (hd : D ∈ M) (hf : F ∈ M) (hp : p ∈ M) :
    j.map (pack M K D F p) = pack j.target (j.map K) (j.map D) (j.map F) (j.map p) := by
  have code : Expressible (fun W (v : Fin 6 → Z) =>
      ∀ i ∈ W, i ∈ v 5 ↔ i ∈ v 2 ∧ Bit W (v 0) (v 1) (v 3) (v 4) i) := by
    unfold Bit
    firstOrder
  have hm := pack_mem m hk hd hf hp
  have e : ∀ i ∈ j.target, i ∈ j.map (pack M K D F p) ↔
      i ∈ j.map D ∧ Bit j.target (j.map omegaZ) (j.map K) (j.map F) (j.map p) i :=
    (code.transfer j.elem m.trans j.trans ![omegaZ,K,D,F,p,pack M K D F p]
      (by intro u; fin_cases u; exact m.omega_mem; exact hk; exact hd; exact hf; exact hp; exact hm)).mp
        (fun _ _ => mem_sep)
  rw [j.omega] at e
  ext a
  exact ⟨fun h => mem_sep.mpr ((e _ (j.trans _ (j.elem.maps hm) h)).mp h),
    fun h => (e _ (j.trans _ (j.elem.maps hd) (mem_sep.mp h).1)).mpr (mem_sep.mp h)⟩

theorem pack_fixed (m : ModelsZF M) (hk : K ∈ M) (hd : D ∈ M) (hf : F ∈ M) (hp : p ∈ M)
    (k : Fixed s K) (d : Fixed s D) (f : Fixed s F) (r : Fixed s p) :
    Fixed s (pack M K D F p) := by
  suffices a : ∀ i l, (s.images i).map (pack M K D F p) ⊆
      (s.images l).map (pack M K D F p) from
    fun i l => ZFSet.ext (fun _ => ⟨fun h => a i l h,fun h => a l i h⟩)
  intro i l
  rw [pack_image m _ hk hd hf hp,pack_image m _ hk hd hf hp,
    k i l,d i l,f i l,r i l]
  intro z h
  obtain ⟨hz,b⟩ := mem_sep.mp h
  exact mem_sep.mpr ⟨hz,bit_abs (s.images i).trans (s.images l).trans ((s.images l).elem.maps hf)
    ((s.images l).elem.maps hp) b⟩

theorem seq_image (m : ModelsZF M) (j : Image M) {v : ℕ → Z} (hc : C ∈ M)
    (hv : ∀ n, v n ∈ C) (hp : seqZ v ∈ M) : j.map (seqZ v) = seqZ (j.map ∘ v) := by
  have c : Expressible (fun _ (r : Fin 3 → Z) => IsFunc (r 0) (r 1) (r 2)) := by firstOrder
  have h : IsFunc omegaZ C (seqZ v) := play_isFunc (fun n => ⟨v n,hv n⟩ : Play (Letter C))
  have u : IsFunc (j.map omegaZ) (j.map C) (j.map (seqZ v)) :=
    (c.transfer j.elem m.trans j.trans ![omegaZ,C,seqZ v]
      (by intro i; fin_cases i; exact m.omega_mem; exact hc; exact hp)).mp h
  rw [j.omega] at u
  have step (n : ℕ) : pair (natZ n) (j.map (v n)) ∈ j.map (seqZ v) := by
    have a := j.elem.entry m.trans j.trans hp ((seqZ_apply v n _).mpr rfl)
    rwa [j.nat] at a
  ext z
  constructor
  · intro t
    obtain ⟨i,l,y,_,rfl⟩ := mem_prod.mp (u.1 t)
    obtain ⟨n,rfl⟩ := omegaZ_cases l
    exact (seqZ_apply _ n _).mpr (isFunc_unique u (step n) t)
  intro t
  obtain ⟨n,rfl⟩ := mem_range.mp t
  exact step n

end
end UniversalDet.Foundations.Join
