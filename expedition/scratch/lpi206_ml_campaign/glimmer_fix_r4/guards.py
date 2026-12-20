import ast,pathlib,sys,subprocess
for p in sorted(pathlib.Path('scripts').glob('*.py')):
 s=subprocess.check_output(['git','show',sys.argv[1]+':'+str(p)],text=True)
 guards=[]
 for n in sorted(ast.walk(ast.parse(s)),key=lambda x:getattr(x,'lineno',0)):
  if isinstance(n,ast.Call) and ast.unparse(n.func).split(".")[-1]=="require":
   guards.append((n.lineno,ast.unparse(n)))
  elif isinstance(n,(ast.Assert,ast.Raise)) or (isinstance(n,ast.Call) and ast.unparse(n.func) in ('sys.exit','parser.error','exit','quit')):
   guards.append((n.lineno,ast.unparse(n)))
 print(p,len(guards))
 for i,g in guards: print(i,g)
