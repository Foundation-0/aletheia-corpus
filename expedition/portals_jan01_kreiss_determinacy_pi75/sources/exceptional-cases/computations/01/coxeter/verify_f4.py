"""Check zero-Euler fibres for F4 from CHEVIE at u=v=1, using only integers.

Usage: python3 verify_f4.py path/to/weylf4.jl
The Julia table is data. This parser interprets just integer polynomials and
lists, with the duality permutation at u=v=1 given by the sign character.
"""
from pathlib import Path
import ast
import re
import sys


def read_f4(path):
    table = Path(path).read_text()
    sizes = ast.literal_eval(re.search(r':classes\s*=>\s*(\[[\d,\s]+\])', table)[1])
    names = ast.literal_eval(re.search(r':kondo\s*=>\s*(\[[^\]]+\])', table)[1])
    helpers = {}

    def polynomial(node):
        if type(node) is ast.Constant and type(node.value) is int:
            return node.value
        if type(node) is ast.Name and node.id in ('u', 'v'):
            return 1
        if type(node) is ast.UnaryOp and type(node.op) is ast.USub:
            return -polynomial(node.operand)
        if type(node) is ast.BinOp:
            a, b = polynomial(node.left), polynomial(node.right)
            if type(node.op) is ast.Add:
                return a+b
            if type(node.op) is ast.Sub:
                return a-b
            if type(node.op) is ast.Mult:
                return a*b
            if type(node.op) is ast.Pow and 0 <= b <= 20:
                return a**b
        raise ValueError(ast.dump(node))

    def parse(source):
        return ast.parse(re.sub(r'(?<=\d)(?=[uv])','*', source.replace('^','**')),mode='eval').body

    def row(node):
        if type(node) is ast.List:
            return [polynomial(x) for x in node.elts]
        if type(node) is ast.Call and type(node.func) is ast.Name:
            if node.func.id == 'dual':
                name, = node.args
                assert type(name) is ast.Name
                return [x*y for x,y in zip(helpers['f4'],helpers[name.id])]
            return helpers[node.func.id]
        raise ValueError(ast.dump(node))

    data = table.split('dual(f)=map',1)[1].split('AdjustHeckeCharTable',1)[0]
    for name, values in re.findall(r'(f\d+)\([uv_,]+\)=(\[[^\]]+\])', data):
        helpers[name] = row(parse(values))
    X = [row(node) for node in parse(data.split('tbl[:irreducibles]=',1)[1].strip()).elts]
    assert len(X)==len(names)==len(sizes)==25 and sum(sizes)==1152
    assert all(len(r)==25 for r in X)
    assert [r[0] for r in X] == [int(name.split('_')[0]) for name in names]
    for i in range(25):
        for j in range(25):
            assert sum(x*y*w for x,y,w in zip(X[i],X[j],sizes)) == (i==j)*1152
    return X, sizes, names


def check(path):
    X, sizes, names = read_f4(path)
    labels = {(x[11],x[16]) for x in X}
    print('Long and short reflection columns at positions 12,17')
    for n,x in zip(names,X):
        print(n,x[11],x[16])
    # Up to rescaling, interchange and sign changes, verify every nonzero parameter.
    assert all(not a or not b or abs(a)==abs(b) for a,b in labels)
    assert sizes[11]==sizes[16]==12
    U = X[16]  # extRefl[2]
    for a,b,expected in [(1,2,5),(1,1,11),(0,1,9)]:
        group = [i for i,x in enumerate(X) if a*x[11]+b*x[16]==0]
        assert len(group)==expected
        print((a,b), 'Euler-zero fibre', [i+1 for i in group])
        seen, remaining = {8}, set(group)-{8}  # Kondo 4_1
        assert 8 in group

        def inner(i,j):
            v=sum(x*y*z*w for x,y,z,w in zip(X[i],X[j],U,sizes))
            assert v%1152==0
            return v//1152

        while remaining:
            edges = [(i,j,inner(i,j)) for i in sorted(seen) for j in sorted(remaining) if inner(i,j)]
            assert edges,remaining
            i,j,v=edges[0]
            print('  edge',i+1,j+1,'multiplicity',v)
            seen.add(j)
            remaining.remove(j)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check(sys.argv[1])
