import runpy,os
r='[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/wave2-erdos-203/erdos_203/'
P=runpy.run_path('a.py')
congr=P['congr']
os.chdir('..')
exec(open('core.py').read().split('print(A)')[0].replace('from b import *',''))
pool=[(p,d,a,b) for d,p,a,b in A]
print(runpy.run_path(r+'projection.py')['base_bound'](pool))
print(runpy.run_path(r+'projection_oracle.py')['recheck_base'](pool))
