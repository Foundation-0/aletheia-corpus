import UniversalDet.LimitPackingFinite
import UniversalDet.SearchOrder

/-!
# A canonical least pair in the square of an ordinal

First minimize the maximum coordinate, then the first coordinate,
then the second. Use this actual internal selection function with
Listing.max_portion, which requires only a selection for the set
being listed.
-/
namespace UniversalDet.Limit.Packing
noncomputable section
open ZFSet Iteration Search.Code

variable {M K A B p q a b c d : Z}

def Le (a b : Z) := a ∈ b ∨ a = b

theorem Le.anti (h : Le a b) (k : Le b a) : a = b := by
  rcases h with t|t
  · exact (k.resolve_left (ZFSet.mem_asymm t)).symm
  · exact t

theorem minimal (o : K.IsOrdinal) (P : Z → Prop) (ne : ∃ t ∈ K, P t) :
    ∃ t ∈ K, P t ∧ ∀ u ∈ K, P u → Le t u := by
  obtain ⟨t,⟨a,b⟩,c⟩ := ZFSet.mem_wf.has_min {t | t ∈ K ∧ P t} ne
  exact ⟨t,a,b,fun u d e => ((o.mem a).mem_trichotomous (o.mem d)).elim
    Or.inl (fun k => Or.inr (k.resolve_right (c u ⟨d,e⟩)))⟩

def Below (K A t : Z) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, pair a b ∈ A ∧ Le a t ∧ Le b t

def Row (K A t a : Z) : Prop :=
  ∃ b ∈ K, pair a b ∈ A ∧ Le a t ∧ Le b t

def Best (K A p : Z) : Prop :=
  ∃ t ∈ K, (∀ u ∈ K, Below K A u → Le t u) ∧
    ∃ a ∈ K, (∀ c ∈ K, Row K A t c → Le a c) ∧
      ∃ b ∈ K, p = pair a b ∧ pair a b ∈ A ∧ Le a t ∧ Le b t ∧
        ∀ d ∈ K, pair a d ∈ A → Le d t → Le b d

theorem best_unique (h : Best K A p) (k : Best K A q) : p = q := by
  obtain ⟨t,ht,lt,a,ha,la,b,hb,rfl,ab,at',bt,lb⟩ := h
  obtain ⟨u,hu,lu,c,hc,lc,d,hd,rfl,cd,cu,du,ld⟩ := k
  obtain rfl := (lt _ hu ⟨c,hc,d,hd,cd,cu,du⟩).anti (lu _ ht ⟨a,ha,b,hb,ab,at',bt⟩)
  obtain rfl := (la _ hc ⟨d,hd,cd,cu,du⟩).anti (lc _ ha ⟨b,hb,ab,at',bt⟩)
  exact pair_inj.mpr ⟨rfl,(lb _ hd cd du).anti (ld _ hb ab bt)⟩

theorem has_bound (o : K.IsOrdinal) (ha : a ∈ K) (hb : b ∈ K) :
    ∃ t ∈ K, Le a t ∧ Le b t := by
  rcases (o.mem ha).mem_trichotomous (o.mem hb) with t|t|t
  · exact ⟨b,hb,.inl t,.inr rfl⟩
  · exact ⟨b,hb,.inr t,.inr rfl⟩
  · exact ⟨a,ha,.inr rfl,.inl t⟩

theorem best (o : K.IsOrdinal) (sub : A ⊆ prod K K) (ne : A.Nonempty) :
    ∃ p ∈ A, Best K A p := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp (sub hp)
  obtain ⟨t,ht,u,v⟩ := has_bound o ha hb
  obtain ⟨r,hr,⟨x,hx,y,hy,hxy,e,f⟩,l⟩ :=
    minimal o (Below K A) ⟨t,ht,a,ha,b,hb,hp,u,v⟩
  obtain ⟨i,hi,⟨z,hz,iz,ir,zr⟩,s⟩ :=
    minimal o (Row K A r) ⟨x,hx,y,hy,hxy,e,f⟩
  obtain ⟨j,hj,⟨ij,jr⟩,m⟩ :=
    minimal o (fun j => pair i j ∈ A ∧ Le j r) ⟨z,hz,iz,zr⟩
  exact ⟨_,ij,r,hr,l,i,hi,s,j,hj,rfl,ij,ir,jr,fun _ h g k => m _ h ⟨g,k⟩⟩

theorem within (o : K.IsOrdinal) (h : Best K A p) (hB : A ⊆ prod K K)
    {t : Z} (ht : t ∈ K) (ha : Le a t) (hb : Le b t) (k : pair a b ∈ A) :
    p ∈ prod (insert t t) (insert t t) := by
  obtain ⟨u,hu,l,x,_,_,y,_,rfl,_,xu,yu,_⟩ := h
  obtain ⟨ak,bk⟩ := pair_mem_prod.mp (hB k)
  have ut := l _ ht ⟨a,ak,b,bk,k,ha,hb⟩
  have low (z : Z) (p : Le z u) : z ∈ insert t t := by
    rcases ut with r|r
    · exact mem_insert_of_mem _ (p.elim (fun e => (o.mem ht).mem_trans e r)
        (fun e => e.symm ▸ r))
    · subst u
      exact mem_insert_iff.mpr (Or.symm p)
  exact pair_mem_prod.mpr ⟨low x xu,low y yu⟩

def picks (M K : Z) :=
  filterPairs (prod ((prod K K).powerset ∩ M) (prod K K)) (Best K)

theorem picks_mem (m : ModelsZF M) (hk : K ∈ M) : picks M K ∈ M := by
  let c : Option (Option (Option (Fin 1))) := some (some (some 0))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 1))) → Z) =>
      Best (v c) (v (some none)) (v none)) := by
    unfold Best Row Below Le
    firstOrder
  obtain ⟨p,hp⟩ := e
  have bound := m.product (m.power _ (m.product hk hk)) (m.product hk hk)
  have hv : InModel M ![K] := by intro n; fin_cases n; exact hk
  apply m.filter bound _ _ hv p
  intro x a y h z d
  exact hp M m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![K])))
    (((hv.cons (m.trans _ bound d)).cons a).cons h)

def selector (m : ModelsZF M) (hk : K ∈ M) (o : K.IsOrdinal) :
    Selection M (prod K K) where
  graph := picks M K
  member := picks_mem m hk
  picks A ha s ne := by
    obtain ⟨p,hp,h⟩ := best o s ne
    have hA := mem_inter.mpr ⟨mem_powerset.mpr s,ha⟩
    exact ⟨p,hp,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hA,s hp⟩,h⟩,
      fun _ k => best_unique (pair_filterPairs.mp k).2 h⟩

end
end UniversalDet.Limit.Packing
