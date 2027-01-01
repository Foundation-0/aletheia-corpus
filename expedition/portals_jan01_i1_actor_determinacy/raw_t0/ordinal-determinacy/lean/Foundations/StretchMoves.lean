import Foundations.StretchTrace

/-! The relation available for auxiliary moves looks only inside K.
Every member of a set with the indicated code is a possible demand. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {w u v p q : Z}

def Presents (K w u z : Z) :=
  ∃ J ∈ K, ∃ B ∈ K, Level w J ∧ Codes K w J u B ∧ z ∈ B

theorem presents_code (w u z : ι) :
    Expressible (fun K v => Presents K (v w) (v u) (v z)) := by
  unfold Presents
  iterate 2 apply Expressible.bound
  apply Expressible.conj (level_code _ _)
  apply Expressible.conj (codes_code _ _ _ _)
  firstOrder

theorem realize (m : ModelsZF M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (b : B ∈ M) (h : Codes M omegaZ (rankIn M δ) u B) (r : z ∈ B) :
    Presents (rankIn M δ) omegaZ u z := by
  obtain ⟨I,i,A,a,e,t,d⟩ := h
  have s : B ⊆ rankIn M δ := fun _ q => d.2.2.1 _ q
  have v := max_lt sc.1 (max_lt (rankIn_iff.mp i).2
    (max_lt (rankIn_iff.mp a).2 (rankIn_iff.mp (s r)).2))
  obtain ⟨α,p,_,l,q⟩ := factor m unb sc i a b d v
  obtain ⟨ha,y⟩ := max_lt_iff.mp p
  obtain ⟨ii,y⟩ := max_lt_iff.mp y
  obtain ⟨aa,zz⟩ := max_lt_iff.mp y
  have k := Magidor.cut m sc
  have c := m.intersection b (Preserve.low q.1)
  have g := Cross.subset_in q.1 c
    (show B ∩ rankIn M α ⊆ rankIn M α from fun _ j => (mem_inter.mp j).2)
  exact ⟨_,q.1,_,g,level_of_map m k c b (m.rank_mem sc.2.1.1) q.1 q ha,
    ⟨_,rankIn_iff.mpr ⟨Preserve.low i,ii⟩,_,rankIn_iff.mpr ⟨Preserve.low a,aa⟩,e,t,l⟩,
    mem_inter.mpr ⟨r,rankIn_iff.mpr ⟨m.trans _ b r,zz⟩⟩⟩

def moves (K : Z) := filterPairs (prod K K) (Presents K omegaZ)

theorem moves_mem (m : ModelsZF M) (k : ModelsZF K) (hk : K ∈ M) : moves K ∈ M := by
  obtain ⟨φ,e⟩ := presents_code (0 : Fin 3) 1 2
  let v := ![K,omegaZ]
  have hv : InModel M v := by intro i; fin_cases i; exact hk; exact m.omega_mem
  let f : Fin 3 → Option (Option (Option (Fin 2))) :=
    ![some (some (some 1)),some none,none]
  let i : Option (Option (Option (Fin 2))) := some (some (some 0))
  let Q := fun (_W : Z) (u : Option (Option (Option (Fin 2))) → Z) =>
    u (some none) ∈ u i ∧ u none ∈ u i ∧ Holds (u i) φ (u ∘ f)
  have code : Expressible Q := by
    unfold Q
    apply Expressible.conj (by firstOrder)
    apply Expressible.conj (by firstOrder)
    exact ⟨Limit.relativize i f φ,fun _ t S r h =>
      Limit.sat_relativize_pred S (fun _ a => t _ (h i) a) φ i f r rfl⟩
  apply Tower.table_mem m (m.product hk hk) v hv _ Q code
  intro x hx y hy z hz
  change x ∈ K ∧ y ∈ K ∧ Holds K φ _ ↔ Presents K omegaZ x y
  have eq : bindVar y (bindVar x (bindVar z v)) ∘ f = ![omegaZ,x,y] := by
    funext j; fin_cases j <;> rfl
  rw [eq]
  constructor
  · rintro ⟨a,b,h⟩
    exact (e K k.trans (fun _ => False) ![omegaZ,x,y]
      (by intro j; fin_cases j; exact k.omega_mem; exact a; exact b)).mp
        h
  intro h
  obtain ⟨J,i,B,b,t,⟨I,l,A,a,r,_,_⟩,q⟩ := id h
  have u : x ∈ K := r.symm ▸ k.ordered (k.trans _ i l) (k.trans _ i a)
  have w := k.trans _ b q
  refine ⟨u,w,?_⟩
  have res := (e K k.trans (fun _ => False) ![omegaZ,x,y]
    (by intro j; fin_cases j; exact k.omega_mem; exact u; exact w)).mpr h
  exact res

end
end UniversalDet.Foundations.Stretch
