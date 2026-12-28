from pathlib import Path
exec(Path("explore.py").read_text().split("for n in (")[0])
s=Path('header').read_text()
for n in [136,160]:
 a=read(Path(f'first{n}').read_bytes())
 m=sum(map(len,a))//2
 u=sum(int.from_bytes(bytes([len(b),*sorted(b)]),'little')<<(128*i) for i,b in enumerate(a))
 v=sum(sum(1<<x for x in b)<<(192*i) for i,b in enumerate(a))
 s+=f"""def code{n} : Nat := {hex(u)}
def table{n} : Nat := {hex(v)}
theorem graph{n} : Witness (lists code{n}) {n} {m} :=
  sound (lists code{n}) (row table{n}) {n} {m} (by decide +kernel) (by decide +kernel)

#print axioms graph{n}
"""
Path('../deliverable/lean/Girth.lean').write_text(s+'end Girth\n')
