import re
def body(p):
    s=open(p).read()
    i=s.index("namespace AvianSync")+len("namespace AvianSync")
    j=s.rindex("end AvianSync")
    return s[i:j].strip("\n")
raw=lambda n: open(f'dev/{n}.lean').read().strip()
P=lambda n: body(f"dev/{n}.lean")
b=P('P1b').replace("abbrev V3 := Fin 3 → ℝ\n","")
c=P('P1c')
i=c.index("theorem exists_complex_sqrt"); j=c.index("/-- Directed couplings: a complex")
c=c[:i]+c[j:]
d=P('P1d').replace("open Complex (I)\n","")
e=P('P1e'); e=e[e.index("--BEGIN")+7:e.index("--END")].strip("\n")
two=P('P2')
i=two.index("theorem exists_complex_sqrt"); j=two.index("/-- Off the closed negative axis")
sq=two[i:j]; two=two[:i]+two[j:]
hdr=open('dev/header.txt').read()
extra=open('dev/P35.lean').read().strip()+'\n\n'+open('dev/P3c.lean').read().strip()
out=hdr+f"""
/-! ## Pillar 1a. Discrete spin dynamics on a weighted graph -/

{P('P1a')}

/-! ## Pillar 1b. Poisson structure, friction, and the no-rotation obstruction -/

{b}

{e}

/-! ## Pillar 1c. Mode spectra, crossover, and time stepping -/

/-- Every complex number has a square root (explicit polar form). -/
{sq}
{c}

{raw('P1f')}

/-! ## Pillar 1d. Finite delay -/
section Delay
open Complex (I)

{d}

{raw('P1g')}
end Delay

/-! ## Pillar 2. Damped-wave kernels and the loxodromic subgroup -/
section Kernels
open scoped ComplexOrder

{two}
end Kernels

/-! ## Pillar 3. Nearest-neighbour topology -/

{P('P3')}

{extra}

/-! ## Pillar 4. Far-field expansion with a certified remainder -/
section FarField
open Finset

{P('P4')}

{raw('P4b')}
end FarField

/-! ## Pillar 5. Phase locking and wavefront schedules -/

{P('P5')}

{raw('P5b')}

end AvianSync
"""
out=re.sub(r"\n{3,}","\n\n",out)
open('AvianSyncPureMath.lean','w').write(out)
exec(open('dev/docs.py').read())
