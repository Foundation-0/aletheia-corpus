import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/work')
from surf import S,edges,analyse
T=S['tetra']+[tuple(v+4 for v in t) for t in S['rp2']]
_,w=analyse(S['rp2']); w=[tuple(v+4 for v in t) for t in w]
def fmt(L,pre="    "):
    line=pre;out=[]
    for i,x in enumerate(L):
        p="("+", ".join(map(str,x))+")"+(", " if i<len(L)-1 else "]")
        if len(line+p)>98: out.append(line.rstrip()); line=pre
        line+=("[" if i==0 else "")+p
    out.append(line); return "\n".join(out)
o="/-! ## Why connectedness matters -/\n\n/-- A sphere and a separate projective plane, taken as one closed surface. -/\ndef twoParts : ClosedSurface where\n"
o+=f"  verts := {list(range(10))}\n  edges :=\n{fmt(edges(T))}\n  tris :=\n{fmt(T)}\n  tets := []\n"
for f in "verts_nodup edges_nodup edge_lt edge_left edge_right tris_nodup tets_nodup tri_lt tet_lt tri_faces tet_faces".split(): o+=f"  {f} := by decide +kernel\n"
o+=f"""  no_tets := rfl
  two := by decide +kernel

/-- **A nonzero integer 2-cycle does not orient a disconnected surface.** The equivalence in
`ClosedSurface.orientable_iff` needs the connectedness it assumes. -/
theorem cycle_without_orientation :
    (∃ z : Tri → Int, (∀ e, bd2 twoParts.tris z e = 0) ∧ ∃ t ∈ twoParts.tris, z t ≠ 0) ∧
      ¬ twoParts.Orientable := by
  refine ⟨⟨signOf twoParts.tris [1, -1, 1, -1], fun e => ?_, (0, 1, 2), by decide +kernel,
    by decide +kernel⟩, reversingB_sound _ (w :=
{fmt(w,"      ")}) (by decide +kernel)⟩
  by_cases he : e ∈ twoParts.edges
  · revert e; decide +kernel
  · exact bd2_supported twoParts.toComplex _ e he

"""
p='SimplicialTopology/Surfaces.lean'; s=open(p).read()
m="/-- The torus and the projective plane have the fewest"
assert s.count(m)==1 and 'twoParts' not in s
s=s.replace(m,o+m); open(p,'w').write(s)
