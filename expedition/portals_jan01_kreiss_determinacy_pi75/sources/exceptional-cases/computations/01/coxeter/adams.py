"""Edges from the Adams operations on the reflection character.
Both the graph and its stopping depths are computed without consulting
the target partition. Only the final assertions compare partitions.
Run with Python 3, NumPy and the accompanying data and readers."""
from check_links import scan, cc, h4, mul, np
import math

def check(n):
    if n == 4:
        sizes, params, ext, X, fams = h4()
    else:
        _, sizes, params, ext, x, _, _, fams = scan(n)
        X = (x, np.zeros_like(x))
    x, y = X
    sizes = np.array(sizes, dtype=object)
    r, g = len(params), sum(sizes)
    N = {4:60, 6:36, 7:63, 8:120}[n]
    name = ['_'.join(map(str, p)) for p in params]
    assert x.dtype == y.dtype == object
    assert len(ext) == n+1 and len(set(name)) == r
    assert len(sizes) == r and g == {4:14400, 6:51840, 7:2903040, 8:696729600}[n]
    # All characters are real. Z[phi] arithmetic, phi^2=1+phi.
    def inner(pair):
        a, b = pair
        a, b = a*sizes, b*sizes
        h = a@x.T + b@y.T
        assert not ((a+b)@y.T + b@x.T).any()
        assert not (h % g).any()
        return h//g
    assert np.array_equal(inner(X), np.eye(r, dtype=object))
    refl = ext[1]-1
    j, = [j for j in range(r)
          if sizes[j] == N and x[refl,j] == n-2 and y[refl,j] == 0]
    assert not y[:,j].any() and not ((N*x[:,j]) % x[:,0]).any()
    E = (N*x[:,j]) // x[:,0]
    P = []
    graph = np.zeros((r,r), dtype=int)
    witness = {}
    history = []
    for d in range(1,7):
        a, b = np.zeros(r,dtype=object), np.zeros(r,dtype=object)
        for i in range(1, min(n,d)+1):
            u, v = x[ext[i]-1], y[ext[i]-1]
            if i < d:
                u, v = mul((u,v), P[d-i-1])
            a += (-1)**(i+1)*(d if i == d else 1)*u
            b += (-1)**(i+1)*(d if i == d else 1)*v
        P.append((a,b))
        A = inner(mul((a,b),X))
        assert np.array_equal(A,A.T)
        mask = (graph==0)&(A!=0)&(E[:,None]==E[None,:])
        for i,j in zip(*np.nonzero(mask)):
            witness[int(i),int(j)] = A[i,j]
        graph[mask] = d
        history.append(len(cc(range(r),graph)))
    parts = cc(range(r),graph)
    print('H4' if n == 4 else f'E{n}', 'irreducibles',r,'Euler fibres',len(set(E)),
          'Adams component counts',history)
    print('  Each line gives a component, then tree edges (i,j,d,value) with 1-based CHEVIE indices.')
    for group in parts:
        todo, seen, links = set(group[1:]),{group[0]},[]
        while todo:
            d,i,j = min((int(graph[i,j]),i,j) for i in seen for j in todo if graph[i,j])
            links.append((i+1,j+1,d,int(witness[i,j])))
            seen.add(j)
            todo.remove(j)
        print(' ',E[group[0]], [name[i] for i in group], links)
    assert sorted(parts)==sorted(fams)
    print('  Comparison with Lusztig data passed')
if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    for n in [4,6,7,8]: check(n)
