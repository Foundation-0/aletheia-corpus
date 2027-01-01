import H92Num
namespace CameronH92
open Finset
structure CyclicIncidence (V:Type*) [Fintype V] [DecidableEq V] where
  e:V
  C:V→Finset V
  self_mem:∀ x,x∈C x
  identity_mem:∀ x,e∈C x
  identity_singleton:C e={e}
  mem_iff_subset:∀ x y,y∈C x↔C y⊆C x
  subset_divides:∀ x y,C x⊆C y→(C x).card∣(C y).card
  divisor_realized:∀ x d,0<d→d∣(C x).card→∃ y∈C x,(C y).card=d
  unique_order_inside:∀ x y z,y∈C x→z∈C x→(C y).card=(C z).card→C y=C z
  generator_count:∀ x,((univ:Finset V).filter (fun y=>C y=C x)).card=Nat.totient (C x).card
variable {V:Type*} [Fintype V] [DecidableEq V] (P:CyclicIncidence V)
def ord (x:V):ℕ:=(P.C x).card
def Adj (x y:V):Prop:=P.C x⊆P.C y∨P.C y⊆P.C x
def Twin (x y:V):Prop:=∀ z:V,Adj P x z↔Adj P y z
def Universal (x:V):Prop:=∀ z:V,Adj P x z
def UniqueUniversal:Prop:=∀ x,Universal P x→x=P.e
noncomputable def TClass (x:V):Finset V:=open Classical in univ.filter (fun y=>Twin P x y)
def GClass (x:V):Finset V:=univ.filter (fun y=>P.C y=P.C x)
noncomputable def Double (x:V):Finset V:=open Classical in univ.filter (fun z=>∀ w,Adj P x w→Adj P z w)
theorem ord_pos (x:V):0<ord P x:=Finset.card_pos.mpr ⟨x,P.self_mem x⟩
theorem ord_identity:ord P P.e=1:=by simp [ord,P.identity_singleton]
theorem ord_one_iff (x:V):ord P x=1↔x=P.e := by
  constructor
  · intro h
    have H:({P.e}:Finset V)⊆P.C x:=singleton_subset_iff.mpr (P.identity_mem x)
    have he:({P.e}:Finset V)=P.C x:=Finset.eq_of_subset_of_card_le H (by simpa [ord] using h.le)
    have hx:=P.self_mem x
    rw [←he] at hx
    simpa using hx
  · rintro rfl;exact ord_identity P
theorem ord_dvd {x y:V} (h:P.C x⊆P.C y):ord P x∣ord P y:=P.subset_divides _ _ h
theorem ord_le {x y:V} (h:P.C x⊆P.C y):ord P x≤ord P y:=Finset.card_le_card h
theorem subset_of_adj_order {x y:V} (h:Adj P x y) (ho:ord P x≤ord P y):P.C x⊆P.C y := by
  rcases h with h|h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h ho).symm.subset
theorem subset_inside_iff {x y z:V} (hy:y∈P.C x) (hz:z∈P.C x):
    P.C y⊆P.C z↔ord P y∣ord P z := by
  refine ⟨ord_dvd P,?_⟩
  intro h
  obtain ⟨w,hw,how⟩:=P.divisor_realized z (ord P y) (ord_pos P y) h
  have hwx:w∈P.C x:=(P.mem_iff_subset x z).mp hz hw
  have he:P.C w=P.C y:=P.unique_order_inside x w y hwx hy how
  rw [←he]
  exact (P.mem_iff_subset z w).mp hw
theorem adj_inside_iff {x y z:V} (hy:y∈P.C x) (hz:z∈P.C x):
    Adj P y z↔ord P y∣ord P z∨ord P z∣ord P y := by
  unfold Adj
  rw [subset_inside_iff P hy hz,subset_inside_iff P hz hy]
theorem adj_refl (x:V):Adj P x x:=Or.inl (fun _ h=>h)
theorem adj_sym {x y:V} (h:Adj P x y):Adj P y x:=h.symm
theorem twin_refl (x:V):Twin P x x:=fun _=>Iff.rfl
theorem twin_sym {x y:V} (h:Twin P x y):Twin P y x:=fun z=>(h z).symm
theorem twin_trans {x y z:V} (h:Twin P x y) (k:Twin P y z):Twin P x z:=fun w=>(h w).trans (k w)
theorem twin_adj {x y:V} (h:Twin P x y):Adj P x y:=(h y).mpr (adj_refl P y)
theorem equal_C_twin {x y:V} (h:P.C x=P.C y):Twin P x y:=by intro z;unfold Adj;rw [h]
theorem identity_universal:Universal P P.e:=fun x=>Or.inl ((P.mem_iff_subset x P.e).mp (P.identity_mem x))
theorem twin_nonidentity {x y:V} (hu:UniqueUniversal P) (hx:x≠P.e) (h:Twin P x y):y≠P.e := by
  intro he;subst y
  exact hx (hu x (fun z=>(h z).mpr (identity_universal P z)))
theorem tclass_mem {x y:V}:y∈TClass P x↔Twin P x y:=by
  classical
  simp [TClass]
theorem gclass_mem {x y:V}:y∈GClass P x↔P.C y=P.C x:=by simp [GClass]
theorem double_mem {x y:V}:y∈Double P x↔∀ w,Adj P x w→Adj P y w:=by
  classical
  simp [Double]
theorem tclass_eq_of_twin {x y:V} (h:Twin P x y):TClass P x=TClass P y := by
  ext z
  rw [tclass_mem,tclass_mem]
  exact ⟨fun hz=>twin_trans P (twin_sym P h) hz,fun hz=>twin_trans P h hz⟩
theorem double_eq_of_twin {x y:V} (h:Twin P x y):Double P x=Double P y := by
  ext z
  rw [double_mem,double_mem]
  exact ⟨fun H w hw=>H w ((h w).mpr hw),fun H w hw=>H w ((h w).mp hw)⟩
theorem gclass_subset_tclass (x:V):GClass P x⊆TClass P x := by
  intro y hy
  exact (tclass_mem P).mpr (equal_C_twin P ((gclass_mem P).mp hy).symm)
theorem gclass_card (x:V):(GClass P x).card=Nat.totient (ord P x):=P.generator_count x
theorem generator_card_le_twin (x:V):Nat.totient (ord P x)≤(TClass P x).card:=by
  rw [←gclass_card P x];exact Finset.card_le_card (gclass_subset_tclass P x)
theorem twins_between_orders {x y:V} (h:Twin P x y) (hxy:ord P x<ord P y)
    (_hu:UniqueUniversal P) (hx:x≠P.e):
    ∃ p a b:ℕ,p.Prime∧0<a∧a<b∧ord P x=p^a∧ord P y=p^b := by
  have hs:=subset_of_adj_order P (twin_adj P h) hxy.le
  have hk:1<ord P x:=by
    have H:=ord_pos P x
    have H':ord P x≠1:=fun he=>hx ((ord_one_iff P x).mp he)
    omega
  refine middle_comparable_primepowers hk hxy (ord_dvd P hs) ?_
  intro d hd
  have hd0:0<d:=Nat.pos_of_dvd_of_pos hd (ord_pos P y)
  obtain ⟨z,hz,ho⟩:=P.divisor_realized y d hd0 hd
  have hyz:Adj P y z:=Or.inr ((P.mem_iff_subset y z).mp hz)
  have hxz:Adj P x z:=(h z).mpr hyz
  have H:ord P x∣ord P z∨ord P z∣ord P x:=
    hxz.elim (fun H=>Or.inl (ord_dvd P H)) (fun H=>Or.inr (ord_dvd P H))
  change ord P z=d at ho
  rw [ho] at H
  exact H.symm
theorem primepow_neighborhood_nested {p r:ℕ} (hp:p.Prime) {x y:V}
    (hy:ord P y=p^r) (hxy:P.C x⊆P.C y):
    ∀ z,Adj P y z→Adj P x z := by
  intro z hz
  rcases hz with hz|hz
  · exact Or.inl (hxy.trans hz)
  · have hxmem: x∈P.C y:=(P.mem_iff_subset y x).mpr hxy
    have hzmem: z∈P.C y:=(P.mem_iff_subset y z).mpr hz
    obtain ⟨a,ha,hea⟩:=primepow_divisor hp (ord_pos P x) (hy ▸ ord_dvd P hxy)
    obtain ⟨b,hb,heb⟩:=primepow_divisor hp (ord_pos P z) (hy ▸ ord_dvd P hz)
    apply (adj_inside_iff P hxmem hzmem).mpr
    rw [hea,heb]
    exact (le_total a b).elim (fun h=>Or.inl (pow_dvd_pow p h)) (fun h=>Or.inr (pow_dvd_pow p h))
theorem all_intermediate_twins {p r:ℕ} (hp:p.Prime) {x y z:V}
    (hy:ord P y=p^r) (ht:Twin P x y) (hxz:P.C x⊆P.C z) (hzy:P.C z⊆P.C y):
    Twin P x z := by
  obtain ⟨j,_,hj⟩:=primepow_divisor hp (ord_pos P z) (hy ▸ ord_dvd P hzy)
  intro w
  exact ⟨fun hw=>primepow_neighborhood_nested P hp hy hzy w ((ht w).mp hw),
    primepow_neighborhood_nested P hp hj hxz w⟩
end CameronH92

#print axioms CameronH92.CyclicIncidence
#print axioms CameronH92.ord
#print axioms CameronH92.Adj
#print axioms CameronH92.Twin
#print axioms CameronH92.Universal
#print axioms CameronH92.UniqueUniversal
#print axioms CameronH92.TClass
#print axioms CameronH92.GClass
#print axioms CameronH92.Double
#print axioms CameronH92.ord_pos
#print axioms CameronH92.ord_identity
#print axioms CameronH92.ord_one_iff
#print axioms CameronH92.ord_dvd
#print axioms CameronH92.ord_le
#print axioms CameronH92.subset_of_adj_order
#print axioms CameronH92.subset_inside_iff
#print axioms CameronH92.adj_inside_iff
#print axioms CameronH92.adj_refl
#print axioms CameronH92.adj_sym
#print axioms CameronH92.twin_refl
#print axioms CameronH92.twin_sym
#print axioms CameronH92.twin_trans
#print axioms CameronH92.twin_adj
#print axioms CameronH92.equal_C_twin
#print axioms CameronH92.identity_universal
#print axioms CameronH92.twin_nonidentity
#print axioms CameronH92.tclass_mem
#print axioms CameronH92.gclass_mem
#print axioms CameronH92.double_mem
#print axioms CameronH92.tclass_eq_of_twin
#print axioms CameronH92.double_eq_of_twin
#print axioms CameronH92.gclass_subset_tclass
#print axioms CameronH92.gclass_card
#print axioms CameronH92.generator_card_le_twin
#print axioms CameronH92.twins_between_orders
#print axioms CameronH92.primepow_neighborhood_nested
#print axioms CameronH92.all_intermediate_twins
