import sys, struct, time

sys.path.insert(0, ".")
import angular as z
from array import array

data = z.prepare()
bs = data[-2]
ix = list(bs)
t = time.time()
M = [0] * 9
C = [0] * 9
with open("work/op", "wb") as f:

    def send(*a):
        f.write(struct.pack("<" + "i" * len(a), *a))

    send(len(ix))
    for i in ix:
        send(len(bs[i]), z.dim(i))
    for i, l, k, h in z.matrices(data):
        a = array("i", [0])
        b = array("i")
        c = array("d")
        for r in h:
            for j, v in r.items():
                if abs(v) > 1 << 55:
                    b.append(j)
                    c.append(v / z.Q)
            a.append(len(b))
        send(ix.index(i), ix.index(l), k, len(b))
        a.tofile(f)
        b.tofile(f)
        c.tofile(f)
        M[k] += len(b)
        C[k] += len(b) * len(bs[l])
    print(M, C, time.time() - t)
