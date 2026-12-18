"""Generate and check an isolated variant of the relevant abc-lean modules.
All inputs from ../repo are read-only. See the report for changes and license.
"""
from pathlib import Path
import re, subprocess, sys, os

here = Path(__file__).resolve().parent
os.chdir(here)
base = here.parent/'repo'
out = here/'.check'/'4.36.0'
(out/'Astra').mkdir(exist_ok=True,parents=True)
(here/'Astra').mkdir(exist_ok=True)
W='New.WittVanishing.'
B='New.Vojta.Abc.'
modules={W+'Range':'Range',W+'Gluing.Defs':'Defs',W+'Gluing.GluedSystem':'GluedSystem',
         W+'Gluing.Pullback':'Pullback',W+'Main':'Vanishing',B+'WittVanishingOnLine':'OnLine',
         B+'AuxiliaryPolynomial':'Count',B+'SlopeOne':'Slope',B+'Rational':'Rational'}
def change_range(s):
    s=s.replace('2 ^ 12','3232').replace('Q = z ^ n','Q = z ^ (32 * n)')
    s=s.replace('let z := Y ^ (3232 * A)','let z := Y ^ (101 * A)')
    s=s.replace("Q = z ^ (32 * n) := by rw [hQ, ← pow_mul, mul_assoc _ A]",
                "Q = z ^ (32 * n) := by rw [hQ]; ring")
    s=s.replace('3232 * (1 + 2 ^ 21)','(3232 + 101 * 2 ^ 21)')
    s=s.replace('by norm_num]\n      _ ≤ H := range.degree_le','by norm_num]\n      _ ≤ H := range.degree_le')
    s=s.replace('_ ≤ S.L ^ n := Q_eq ▸ Nat.pow_le_pow_left z_le n\n    _ ≤ S.W := mod_cast S.pow_le_W (y := S.L) S.scales.le_monomial',
        '_ = z ^ (32 * n) := Q_eq\n    _ ≤ S.W := Nat.pow_le_pow_left z_le _')
    s=s.replace('Q_eq ▸ Nat.le_self_pow hn.ne\' z','by rw [Q_eq]; exact Nat.le_self_pow (by positivity) z')
    s=s.replace('2 ^ 13','6464').replace('6464 * (s + 3)', '2 ^ 13 * (s + 3)').replace('6464 * (Y + 3)', '2 ^ 13 * (Y + 3)')
    s=s.replace('have N_pos : 0 < N := by positivity [lt_a.pos]', '''have N_pos : 2 ≤ N := by
    have h1 : 2 ≤ (s + 3) ^ 2 := by nlinarith
    exact h1.trans ((Nat.le_mul_of_pos_right _ lt_a.pos).trans (Nat.le_mul_of_pos_right _ hn))''')
    return s
def make(mod,name):
    s=(base/'src'/(mod.replace('.','/')+'.lean')).read_text()
    for k,v in modules.items(): s=s.replace('import '+k+'\n','import Astra.'+v+'\n')
    if name=='Range': s=change_range(s)
    if name in ('Range','OnLine','Vanishing'):
        s=s.replace('2 ^ 35', str(3232+101*2**21)).replace('2 ^ 48','2 ^ 41').replace('2 ^ 47','2 ^ 40')
    if name in ('Vanishing','OnLine'): s=s.replace('2 ^ 13','6464')
    if name in ('Count','Slope','Rational'):
        s=(here/'sharp_inputs'/(name+'.lean')).read_text()
    path=Path('Astra')/(name+'.lean')
    path.write_text('-- Isolated Wave 3A variant of '+mod+' (abc-lean, Apache-2.0).\n'+s)
    return path

for mod,name in modules.items():
    if len(sys.argv)>1 and name not in sys.argv[1:]: continue
    p=make(mod,name)
    print('Checking',p,flush=True)
    subprocess.run(['.check/lean','-o',str(out/p.with_suffix('.olean')),str(p)],check=True,
                   env={**os.environ,'V':'4.36.0'})
