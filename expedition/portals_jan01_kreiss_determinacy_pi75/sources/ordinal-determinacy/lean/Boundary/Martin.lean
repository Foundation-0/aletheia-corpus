import Boundary.Degrees
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


/-- Arithmetic coding of Turing reducibility and countability of the
programs below one oracle. The graph clause concerns only D's reals. -/
def OracleCoding :=
  ∀ D, ModelsZF D → graphOn (Cantor D) (degree D) ∈ D ∧
    ∀ x ∈ Cantor D, degree D x ∈ CountableIn D (Cantor D)

/-- Martin's theorem with countable completeness, as in Jackson §3. -/
def MartinTheorem :=
  ∀ D, ModelsZF D → AD D → IsMeasure D (degrees D) (martin D)

theorem degree_image (code : OracleCoding) (m : ModelsZF D) :
    ImageOf D (Cantor D) (degrees D) := by
  have t (x : Z) (a : x ∈ Cantor D) : degree D x ∈ degrees D := im_iff.mpr ⟨_,a,rfl⟩
  refine ⟨_,(code _ m).1,graph_fn t,?_⟩
  intro d h
  obtain ⟨x,a,rfl⟩ := im_iff.mp h
  exact ⟨_,a,ev_graph a⟩

theorem martin_fine (m : ModelsZF D) (v : IsMeasure D (degrees D) (martin D))
    (a : x ∈ Cantor D) : AE (martin D) (fun d => x ∈ d) := by
  have b := (mem_powers.mp a).1
  have h : (degrees D).sep (fun d => x ∈ d) ∈ D := Rel.sep m (dom v) (by model)
  exact AE.of_sep (I := degrees D) (mem_sep.mpr ⟨mem_powers.mpr ⟨h,sep_subset⟩,
    _,a,fun _ t k => mem_sep.mpr ⟨t,k⟩⟩)

theorem martin_base {p : Z → Prop} (h : AE (martin D) p) :
    ∃ t ∈ Cantor D, ∀ d ∈ degrees D, t ∈ d → p d := by
  obtain ⟨B,hb,t⟩ := h
  obtain ⟨x,a,k⟩ := (mem_sep.mp hb).2
  exact ⟨_,a,fun _ e l => t _ (k _ e l)⟩

def active (F P i d : Z) := ∀ x ∈ d, ev F x ∈ ev P d → i ∈ ev F x

theorem martin_closed (cat : CategoryUnion) (pet : CategoryDifference) (code : OracleCoding)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I)
    (u : IsMeasure D I U) (v : IsMeasure D (degrees D) (martin D))
    (h : ProductTest D I (degrees D) U (martin D)) : ClosedUnder D I U (Cantor D) := by
  obtain ⟨Q,P,c⟩ := h
  intro F hf fn
  have hx := cantor_mem m
  have hp := c.col.1
  have hq := c.row.1
  have pos : AE U fun i => AE (ev Q i) (active F P i) := by
    apply Iff.mpr (c.flip m u v (E := active F P) (by unfold Pred₂ active; model))
    apply AE.of_all v
    intro d hd
    have a := m.trans _ (dom v) hd
    have small : d ∈ CountableIn D (Cantor D) := by
      obtain ⟨x,b,rfl⟩ := im_iff.mp hd
      exact (code _ m).2 x b
    have r := c.col.atIndex hd
    apply AE.count m r small (P := fun x i => ev F x ∈ ev P d → i ∈ ev F x) (by model)
    intro x _
    by_cases e : ev F x ∈ ev P d
    · exact (AE.of_mem e).mono r fun _ _ k _ => k
    · exact .of_all r fun _ _ k => (e k).elim
  have large (x : Z) (a : x ∈ Cantor D) : AE U fun i => x ∈ seen (Cantor D) Q i := by
    have b := (mem_powers.mp a).1
    have k := (c.marginal m u v (p := fun s => x ∈ s) (by model)).mpr (martin_fine m v a)
    exact k.mono u fun _ _ t => mem_sep.mpr ⟨a,t⟩
  /- For these degrees the witnessed x,y need not give the base of
  the marginal cone. Use the cover once, then close under every
  binary computation at the selected i before asking for a base. -/
  apply AE.closed _ m u (by model)
  by_contra no
  have neg := AE.other no m u (by model)
  obtain ⟨A,a,k⟩ := pos.and u neg
  obtain ⟨i,b,n,t,l⟩ := cover_span cat pet m ad o u a (f := seen (Cantor D) Q)
    (by unfold seen; model) (fun _ _ => sep_subset) large
  have r := c.row.atIndex ((u.parts a).2 b)
  have all (z : Z) (hz : z ∈ Cantor D) : AE (ev Q i) fun d => z ∈ d := by
    obtain ⟨x,c,y,d,rfl⟩ := l _ hz
    exact (AE.and (mem_sep.mp c).2 r (mem_sep.mp d).2).mono r
      fun _ e g => degree_span m e g.1 g.2 t
  apply (k _ b).2
  intro x e
  have w := value fn e
  have marginal := ((c.symm m u v).limit m v u (u.onAlgebra w)).mpr w
  obtain ⟨z,hz,q⟩ := martin_base marginal
  obtain ⟨d,hd,row,xd,zd⟩ :=
    ((k _ b).1.and r ((all _ e).and r (all _ hz))).get r
  exact row x xd (q d hd zd)

theorem martin_criterion (cat : CategoryUnion) (pet : CategoryDifference)
    (code : OracleCoding) (mt : MartinTheorem)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I) (u : IsMeasure D I U) :
    Criterion D I U (Cantor D) (degrees D) (martin D) :=
  criterion m u (mt D m ad) (cantor_mem m) (degree_image code m)
    (martin_closed cat pet code m ad o u (mt D m ad))

theorem real_image_failure (cat : CategoryUnion) (pet : CategoryDifference)
    (code : OracleCoding) (mt : MartinTheorem)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I)
    (u : IsMeasure D I U) (s : ImageOf D (Cantor D) I) (np : ¬ Principal D I U) :
    ¬ Square D I (degrees D) U (martin D) := by
  intro h
  have c := martin_criterion cat pet code mt m ad o u
  exact np ((c.2.1.mp (c.1.mp h)).principal m u (cantor_mem m) s)


end
end UniversalDet.Boundary

