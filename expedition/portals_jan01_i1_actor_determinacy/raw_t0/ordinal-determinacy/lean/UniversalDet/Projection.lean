import UniversalDet.BoundedTruth
/-!
# Projection and decisions for the exterior generic

Only Separation in the transitive exterior is used. An exterior of the
form V_{Ω+ω} need not satisfy Replacement.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code

variable {U M V g A S P R : Z} {s : Presentation}

structure Projection (P R A S : Z) : Prop where
  sub : A ⊆ P
  incl : ∀ p ∈ A, ∀ q ∈ A, relates S p q → relates R p q
  proj : ∀ p ∈ P, ∃ a ∈ A, relates R p a ∧
    (∀ b ∈ A, relates R p b → relates S a b) ∧
    ∀ b ∈ A, relates S b a → ∃ r ∈ P, relates R r p ∧ relates R r b

theorem Projection.generic (l : Projection P R A S) (m : U.IsTransitive) (sep : Separates U)
    (o : GroundOrder U P R) (sub : M ⊆ U) (gen : Generic U P R g) :
    Generic M A S (g ∩ A) := by
  have project (p : Z) (hp : p ∈ g) : ∃ a ∈ g ∩ A, ∀ b ∈ A, relates R p b → relates S a b := by
    obtain ⟨a,ha,k,d,_⟩ := l.proj p (gen.cond _ hp)
    exact ⟨a,mem_inter.mpr ⟨gen.upward _ hp _ (l.sub ha) k,ha⟩,d⟩
  constructor
  · obtain ⟨p,hp⟩ := gen.nonempty
    obtain ⟨a,ha,_⟩ := project _ hp
    exact ⟨a,ha⟩
  · exact fun _ hp => (mem_inter.mp hp).2
  · intro p hp q hq h
    obtain ⟨k,a⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨gen.upward _ k _ (l.sub hq) (l.incl _ a _ hq h),hq⟩
  · intro p hp q hq
    obtain ⟨u,hu,d,e⟩ := gen.directed _ (mem_inter.mp hp).1 _ (mem_inter.mp hq).1
    obtain ⟨a,ha,f⟩ := project _ hu
    exact ⟨a,ha,f _ (mem_inter.mp hp).2 d,f _ (mem_inter.mp hq).2 e⟩
  · intro D hd den
    let E := P.sep (fun r => ∃ b ∈ D, relates R r b)
    have hE : E ∈ U := by
      let v : Fin 2 → Z := ![D,R]
      have hv : InModel U v := by
        intro i
        fin_cases i
        · exact sub hd
        · exact o.order
      let φ : Form (Option (Fin 2)) :=
        .under (some 0) (.link (some none) none (some (some 1)))
      have eq : E = P.sep (fun r => Holds U φ (bindVar r v)) := by
        ext r
        rw [mem_sep,mem_sep]
        apply and_congr_right
        intro _
        unfold Holds φ
        rw [Form.sat_under m _ _ _ _ (sub hd)]
        exact exists_congr fun b => and_congr_right fun _ =>
          (Form.sat_link m _ (bindVar b (bindVar r v)) (some none) none
            (some (some 1)) o.order).symm
      rw [eq]
      exact sep _ φ v hv _ o.conditions
    have dense : Dense (fun p => p ∈ P) (relates R) E := by
      refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
      · intro t ht
        obtain ⟨a,ha,_,_,lift⟩ := l.proj _ ht
        obtain ⟨b,hb,j⟩ := den.2.1 a ha
        obtain ⟨r,hr,u,v⟩ := lift _ (den.1 _ hb) j
        exact ⟨r,mem_sep.mpr ⟨hr,b,hb,v⟩,u⟩
      · intro q hq r hr u
        obtain ⟨_,b,hb,v⟩ := mem_sep.mp hq
        exact mem_sep.mpr ⟨hr,b,hb,o.trans _ _ _ u v⟩
    obtain ⟨q,hq,k⟩ := gen.meet E hE dense
    obtain ⟨_,b,hb,e⟩ := mem_sep.mp k
    have hA := den.1 _ hb
    exact ⟨b,mem_inter.mpr ⟨gen.upward _ hq _ (l.sub hA) e,hA⟩,hb⟩

end
end UniversalDet.Forcing
