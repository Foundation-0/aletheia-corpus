exec(open('probe.py').read().split("for r in")[0])
sys.path.insert(0,'../deliverable'); del sys.modules['energy']
import importlib.util
sp=importlib.util.spec_from_file_location('en2','../deliverable/energy.py'); m=importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
tt,data,ff,g=m.clocked_poly(m.dense_stream())
c=co[2]
for p in (F(0),F(1,7),F(1,2),F(9,10),F(1)):
    ref=[sum(p**i*(1-p)**(3-i)*c[i][j] for i in range(4))/n for j in range(3)]
    print(p, ref==[data(p),ff(p),g(p)], [float(x) for x in ref],[float(data(p)),float(ff(p)),float(g(p))])
