import ast,pickle,sys
src=open('../work/pp_r1_check.py').read()
tr=ast.parse(src)
class T(ast.NodeTransformer):
    def visit_Assert(self,n): return ast.copy_location(ast.Expr(ast.Call(ast.Name('need'),[n.test,ast.Constant('Round 1 check, source line %d'%n.lineno)],[])),n)
body=[T().visit(x) for x in tr.body if not isinstance(x,ast.If) and not (isinstance(x,ast.Expr) and isinstance(x.value,ast.Constant))]
imps=[x for x in body if isinstance(x,(ast.ImportFrom,ast.Import))];rest=[x for x in body if x not in imps]
data=[x for x in rest if isinstance(x,ast.Assign) and x.targets[0].id=='samples']
defs=[x for x in rest if isinstance(x,ast.FunctionDef)];main=[x for x in rest if x not in data and x not in defs]
def up(L): return '\n\n'.join(ast.unparse(ast.fix_missing_locations(x)) for x in L)
c=pickle.load(open(sys.argv[1],'rb'))
def tri(l): return '['+','.join('['+','.join(map(str,r))+']' for r in l)+']'
tf='CUTS25 = [\n'+''.join(" (%r, '%s', %d),\n"%(t,''.join(map(str,s)),x) for (t,s),x in zip(c['cuts'],c['lam']) if x)+']\n'
tf+='TAU25 = %d\nTHRESH25 = Q(%s)\n'%(c['lam'][-1],c['T0'].replace('/',', '))
tf+='ONE25 = %r\nBLOCKS25 = [\n'%[k for k,v in sorted(c['one'].items(),key=lambda q:q[1])]
tf+=''.join(' (%r, %s),\n'%(t,tri(P)) for t,P in c['blocks'])+']\n'
if min(c['lam'])<0: raise SystemExit('neg')
core=open('core.py').read()
out=core.replace('#@DATA49',open('cert7.txt').read()).replace('#@DATA25',tf).replace('#@R1DATA',up(data)).replace('#@R1DEFS',up(defs)).replace('#@R1MAIN','def round_one():\n    global f, c, b, z\n'+'\n'.join('    '+l for l in up(main).split('\n')))
open('../verify_erdos23.py','w').write(out)
