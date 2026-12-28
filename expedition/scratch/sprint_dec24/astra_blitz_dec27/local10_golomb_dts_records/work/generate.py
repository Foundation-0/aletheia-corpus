from pathlib import Path
from collections import Counter

def render(g,n,m,a,b,pub):
    ds = Counter(y-x for x in a for y in a if x<y)
    if len(a)!=n or max(ds.values()) != g or a[-1]!=m or m>=b: raise ValueError(a)
    d=min(x for x in ds if ds[x]==g)
    key=f'{g}_{n}'
    code=sum(next(abs(x-z) for x in a if ds[abs(x-z)]==g) << (8*z) for z in range(m+1) if z not in a)
    return f"""
def a{key} : List Nat := {a}

theorem bound{key} : Ruler {g} {n} {m} a{key} ∧ {m} < {pub} ∧ {m} < {b} := by
  have hm : ∀ x ∈ a{key}, x ≤ {m} := by decide
  have ht : tableOK a{key} {sum(1<<x for x in a)} {m} = true := by decide +kernel
  have hz : 0 ∈ a{key} := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨{d}, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x{code:x}
      hm hz ht (by decide +kernel)

#print axioms bound{key}
"""
if __name__=='__main__':print(render(3,23,132,[0,1,2,9,16,20,23,26,36,41,53,62,67,84,90,96,100,108,119,127,128,130,132],144,144))
