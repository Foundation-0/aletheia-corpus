"""Exact comparison of a supplement score.py book with a ticket expansion.

   python3 -I -B compare_books.py /path/to/paperbook /path/to/hybridbook

Uses only the Python stdlib. Arguments may also be normalized .admit, .reps, .rays
flat row files from the optional scoredata projection wrapper.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys
def parse(path):
    raw=path.read_bytes()
    print(path.name,len(raw),sha256(raw).hexdigest())
    if path.suffix in ('.admit','.reps','.rays'):
        return [],raw.splitlines()
    # Split at the exact token boundary: both input formats are whitespace-delimited.
    items=iter(raw.split())
    header=[]
    def take(n=1):
        row=[int(next(items)) for _ in range(n)]
        header.extend(row)
        return row[0] if n==1 else row
    take(1440*64)
    for _ in range(4):
        n,h=take(2)
        for _ in range(n):
            t=take(5)[-1]
            if t!=4: take(4)
        take(h*(n+1))
    take(2*take())
    rows=[]
    while True:
        d=next(items)
        if d==b'12':break
        assert 0<=int(d)<12
        row=[d]
        for _ in range(4):
            t=next(items)
            row.append(t)
            if t!=b'4': row.extend([next(items) for _ in range(3)])
        rows.append(b' '.join(row))
    assert next(items,None) is None
    return header,rows
if __name__=='__main__':
    ha,a=parse(Path(sys.argv[1]))
    hb,b=parse(Path(sys.argv[2]))
    print('header length and equality',len(ha),len(hb),ha==hb)
    assert ha==hb
    A,B=Counter(a),Counter(b)
    print('total, distinct, order equality',len(a),len(b),len(A),len(B),a==b)
    print('multiset intersection, paper-only, ticket-only',(A&B).total(),(A-B).total(),(B-A).total())
    print('set intersection, paper-only, ticket-only',len(A.keys()&B.keys()),len(A.keys()-B.keys()),len(B.keys()-A.keys()))
    for label,X in [('paper-only',A-B),('ticket-only',B-A)]:
        print(label, 'first column histogram',sorted(Counter(int(r.split()[0]) for r in X.elements()).items()))
        if X: print('example',min(X).decode())
