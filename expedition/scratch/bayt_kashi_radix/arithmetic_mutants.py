from pathlib import Path
import subprocess,sys,shutil
d=Path(__file__).resolve().parent/"study"
original=(d/'verify_radix.py').read_text()
sandbox=Path('perturb')
sandbox.mkdir(exist_ok=True)
shutil.copy2(d/'test_radix.py',sandbox)
shutil.copy2(d/'certificate.json',sandbox)
changes=[
('56, 29, 40','56, 29, 41'),('28, 14, 29','28, 14, 50'),
('900 * sine','15 * sine'),('dividend = remainder + excess','dividend = remainder + y**3'),
('excess = y**3 - x**3','excess = y**3 + x**3'),
('45, n)','44, n)'),('60 * cube','59 * cube'),
('1 - bias','1 + bias'),('> level','>= level'),
('3 * offset','1 * offset'),('2 * square * i','2 * square * (i+1)'),
('b * total + a','b * total - a'),('b**d - 1','b**d + 1'),
('h * h / 8','h * h / 9'),('153, 9 * 265','153, 10 * 265'),
('absolute = 1 + relative','absolute = relative'),
('reflected = -y','reflected = y'),('x * x + y * y - 1','x * x + y * y + 1'),
('divided = total // 45','divided = total // 46'),('curvature=8 * x','curvature=4 * x')]
for i,(a,b) in enumerate([('','')]+changes):
 if a not in original: raise ValueError(a)
 (sandbox/'verify_radix.py').write_text(original.replace(a,b,1))
 r=subprocess.run([sys.executable,'-I','-B','-W','error','test_radix.py'],cwd=sandbox,capture_output=True,timeout=10)
 if i==0 and r.returncode: raise ValueError(r.stderr)
 if i and (r.returncode!=1 or b'FAILED' not in r.stderr):raise ValueError((a,b,r.stderr))
 print(i,'KILLED' if i else 'BASELINE PASS',a,b, flush=True)
