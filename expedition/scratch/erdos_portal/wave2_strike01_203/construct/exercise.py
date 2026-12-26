from pathlib import Path
code = Path('bench.py').read_text().split('def mask')[0]
exec(code)
pool = [(p,d,a,b) for p,d,x,a,b in rows]
exec(Path('lower_oracle.py').read_text())
m = 442309846495132437086437459092361272713231375021608599717068653579
print(check_swaps(pool,m))
try:
 print(check_swaps(pool,3824607876305858434493504730271355453365687690404785415252731607169))
except AssertionError as e:
 print(e)
else:
 raise AssertionError('accepted altered')
