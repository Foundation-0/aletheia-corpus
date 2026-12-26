"""Independent conditional replay via Lean stdin. No OAI binaries, Lake or build outputs."""
import os
import re
import subprocess
from pathlib import Path

base = Path(__file__).resolve().parent
hw = base / 'pr291_repo/studies/bsd-further-transfers/hasse-weil'
rc = base / 'bsd-further/OAI/NumberTheory/RankCircuits'
def part(path, start, stop):
    return '\n'.join(path.read_text().splitlines()[start-1:stop])

# Concatenate declarations in fresh sections, eliminating module headers/visibility.
mods = """XL/North/Prime ../BSD/RADCOM/Prime XL/Large XL/Classic/Atlas XL/Classic/Notes XL/Classic/Growth XL/Classic/Song
Arithmetic ../Transcendence/Basic ../Transcendence/MixedTate/Modular/Fricke
../Transcendence/MixedTate/Modular/Slash XL/Classic/Stages XL/Modularity
XL/Classic/Cadence Analytic/HW/Variable Analytic/HW/Reduction
../Transcendence/Modularity/GalEC/RedPair ../Transcendence/Modularity/GalEC/Model
../BSD/AtlasEuler""".split()
imports = {'Mathlib.NumberTheory.Padics.RingHoms','Mathlib.NumberTheory.Padics.HeightOneSpectrum','Mathlib.Analysis.Complex.CauchyIntegral'}
blocks = []
for mod in mods:
    s = (rc / (mod + '.lean')).read_text()
    if mod.endswith('/Prime') and mod.startswith('XL'):
        s += '\nend OAI.NumberTheory.RankCircuits.XL\n'
    if mod.endswith('/Slash'):
        # Only the slash action, gl_val and Fricke action are needed.
        lines = s.splitlines()
        s = '\n'.join(lines[:127] + lines[348:354] + lines[477:489] + lines[591:])
    imports.update(re.findall(r'^.*?import (Mathlib\.\S+)', s, re.M))
    s = re.sub(r'^(module|(?:public )?import .*|(?:@\[expose\] )?public section)\s*$', '', s, flags=re.M)
    s = re.sub('^public ', '', s, flags=re.M)
    blocks.append(f'-- {mod}\nsection\n{s}\n' + 'end\n' * (1 + s.count('noncomputable section')))
top = hw / 'HasseWeilRat.lean'
energy = rc / '../BSD/RADCOM/C09/Energy/Analytic.lean'
# Keep only the analytic and series conjuncts. Supply XL.Modularity explicitly.
blocks += ['''namespace Endpoint
open OAI.NumberTheory OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.Modularity WeierstrassCurve
open scoped OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.Transcendence.MixedTate.Modular UpperHalfPlane HW Cadence
''', part(top,44,67), part(energy,196,199).replace('public theorem', 'theorem').removesuffix(' ∧') + ' := by',
part(energy,203,217),'  exact ⟨_, hQ, fun _ hσ => plain_eq hs hσ⟩',
part(top,71,76).replace('public theorem','theorem').replace('(E :','(hm : XL.Modularity) (E :')
.replace('RankCircuits.LT.modularity','hm').replace('hseries, _','hseries')
.replace('BSD.RADCOM.C09.Energy.Elliptic.continuation','continuation'),
'''-- Extra audit lemma. Show the same witness works for summability, agreement and reflection.
theorem joint (hm : XL.Modularity) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (w : ℂ) (L Λ : ℂ → ℂ), 0 < N ∧ (w = 1 ∨ w = -1) ∧
      (∀ z, AnalyticAt ℂ L z) ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s ∧ L s = E.LSeries s) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = scale N s * Complex.Gamma s * L s) ∧
      (∀ s, Λ (2-s) = w * Λ s) := by
  obtain ⟨A, ha, he⟩ := hm E inferInstance
''', part(energy,203,211),
'''  refine ⟨N,w,plain f,completed f,hn.pos,hw,(plain_diff hd).analyticAt,hd,?_,fun _ h => plain_complete h,hf⟩
  intro s h
  rw [WeierstrassCurve.LSeries, atlas_tune E A he]
  exact ⟨A.tune_summable h, plain_eq hs h⟩
#print axioms joint
#print axioms exists_hasAnalyticContinuation_rat
#print axioms Cadence.fe
#print axioms Atlas.coeff_euler
#print axioms atlas_tune
#print axioms continuation
end Endpoint''']
text = '\n'.join(['import ' + x for x in sorted(imports)] + blocks)
lean = Path.home()/'.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean'
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in sorted(hw.glob('.lake/packages/*/.lake/build/lib/lean')) if 'bsd-further' not in p.parts))
result = subprocess.run([lean,'-j2','-DautoImplicit=false','--stdin'], input=text, text=True, env=env, cwd=base, capture_output=True)
print(result.stdout + result.stderr, end='')
if result.returncode or result.stdout.count('depends on axioms: [propext, Classical.choice, Quot.sound]') != 6:
    raise SystemExit('replay or axiom check failed')
