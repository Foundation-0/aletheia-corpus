from pathlib import Path
import subprocess,sys
root=Path('deliverable')
corrupt=Path('tmp/bad')
corrupt.mkdir(exist_ok=True)
for n,j in ((57,1),(60,2)):
 a,b=[(root/'data'/f'code{k}.txt').read_bytes()for k in (n,117-n)]
 (corrupt/f'code{117-n}.txt').write_bytes(b)
 row=a[:n]
 other=a[(n+1)*j:(n+1)*j+n]
 off=next(i for i in range(n)if row[i]>other[i])
 on=next(i for i in range(n)if row[i]<other[i])
 bad=bytearray(a)
 bad[off]=48
 bad2=bad[:];bad2[on]=49
 controls=[('bit',bad),('swap',bad2),('repeat',a[n+1:2*n+2]+a[n+1:]),('short',a[n+1:]),('digit',b'2'+a[1:]),('width',a[1:])]
 for case,corrupted in controls:
  (corrupt/f'code{n}.txt').write_bytes(corrupted)
  for script in ['oracle_a.py','oracle_b.py','verify.cpp']:
   if script.endswith('cpp'): cmd=['./evidence/checker',str(corrupt/'code57.txt'),str(corrupt/'code60.txt')]
   else: cmd=[sys.executable,'-I','-B','-O',str(root/script),str(corrupt)]
   result=subprocess.run(cmd,capture_output=True)
   if result.returncode!=1:raise RuntimeError((n,script,case))
   print(n,script,case,'rejected',result.stderr.decode().splitlines()[-1],flush=True)
