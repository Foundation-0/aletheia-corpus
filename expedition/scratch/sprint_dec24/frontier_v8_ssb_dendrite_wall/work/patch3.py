p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
s=s.replace("np.log(np.abs(y - t[i])*(y + t[i])*(2 - y*y - t[i]**2))","np.log(gap(y, t[i])*(y + t[i])*(2 - y*y - t[i]**2))")
s=s.replace("np.log(np.abs(r - self.sf[k])*(r + self.sf[k])/(r*r + 1))","np.log(gap(r, self.sf[k])*(r + self.sf[k])/(r*r + 1))")
s=s.replace("class Panels:",'''def gap(y, t):
    """|y - t|, kept off exact zero where a graded node rounds onto the singular point."""
    return np.maximum(np.abs(y - t), 1e-17)


class Panels:''',1)
s=s.replace("            todo.insert(0, 1e3*todo[0] if prev is None else math.sqrt(prev*todo[0]))","            need(prev is not None or todo[0] < c['A']*1e40, 'no starting point')\n            todo.insert(0, 1e3*todo[0] if prev is None else math.sqrt(prev*todo[0]))")
open(p,'w').write(s)
