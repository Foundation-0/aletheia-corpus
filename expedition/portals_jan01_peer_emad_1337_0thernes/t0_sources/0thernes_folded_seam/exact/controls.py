import json,hashlib,tempfile,shutil,subprocess,sys
from pathlib import Path
from fractions import Fraction as F
def need(test):
 if not test:raise ArithmeticError("fault gate")
need(6250**10000 < (3629**10000 << 7843))
need(F(8*7843,10000)<F(25049,10000)**2<F(2505,1000)**2)
print("EXACT log2(6250/3629) < 7843/10000; 8*7843/10000 < (25049/10000)^2 < (2505/1000)^2")
# Explicit finite block, base mass >= one terminal of length .04 and 2 rows at least .1.
# allow half mass in compact trim with prefactor 1/5000
n=1000000
need(F(8*(784300+14),n)<F(25049,10000)**2)
need(1<<14 > 10000 and F(1,100)*F(1,25)>=F(1,5000))
print("one finite choice k=1000000; 1/10000 loss prefactor, total log2 loss/dimension < .784314")
orig=Path('table.json').read_bytes()
need(hashlib.sha256(orig).hexdigest()=='a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2')
for what in ['spike','wrong jump','zero entry','missing mesh cut','too much rate','missing seam']:
 with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    t=json.loads(orig);p=Path('verify.py').read_text()
    if what=='spike':t[48][2]+=200000000
    if what=='wrong jump':t[-1][0]+=1
    if what=='zero entry':t[0][2]=0
    if what=='missing mesh cut':del t[55]
    if what=='too much rate':p=p.replace('580640','580800')
    if what=='missing seam':p=p.replace('sl0+sl1+sh','sl0+sl1')
    (d/'table.json').write_text(json.dumps(t));(d/'verify.py').write_text(p)
    s=subprocess.run([sys.executable,'-I','-B','verify.py'],cwd=d,capture_output=True)
    need(s.returncode!=0 and b'ArithmeticError: check failed' in s.stderr)
    print('rejected:',what)
