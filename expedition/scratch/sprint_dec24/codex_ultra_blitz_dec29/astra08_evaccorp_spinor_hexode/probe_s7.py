"""Read-only local check of S7 four-tick diagnostics. Needs NumPy and s7_probe.so."""
import os
os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1',
                  CUDA_VISIBLE_DEVICES='')
import ctypes as c
from pathlib import Path
import sys
import numpy as np

root = Path(sys.argv[1])
lib = c.CDLL(str(Path(__file__).resolve().with_name('s7_probe.so')))
lib.load_s7.argtypes = [c.c_char_p]
lib.load_s7.restype = c.c_int
lib.run_s7.argtypes = [c.c_void_p]*3+[c.c_int]
lib.run_s7.restype = None
lib.start_vectors.argtypes = [c.c_int, c.c_void_p]
lib.start_vectors.restype = None
N, D, S = 121, 112*121, 36*121
stages = (slice(S, S+D), slice(S+D, S+2*D))
boards = np.fromfile(root/'data/v5_val.s6dt', 'u1', 16*N, offset=64).reshape(16, N)
starts = np.empty((2, 16, D), np.float32)
for j in range(2):
    lib.start_vectors(j, starts[j].ctypes.data)


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def norm(a):
    return np.linalg.norm(a.astype(np.float64))


def run(board, initial=None, ticks=8):
    output = np.empty(S+2*D, np.float32)
    lib.run_s7(board.ctypes.data, None if initial is None else initial.ctypes.data,
               output.ctypes.data, ticks)
    check(np.isfinite(output).all(), 'finite')
    return output


def probe(board, index):
    cold = run(board)
    a3 = run(board, ticks=6)
    settled = cold
    for _ in range(128):
        settled = run(board, settled)
    next_state = run(board, settled)
    results = []
    for j, section in enumerate(stages):
        state = cold.copy()
        # Warm A->B always updates A. Seed A3 so B sees precisely the cold A4.
        if j:
            state[stages[0]] = a3[stages[0]]
        warmed = run(board, state)
        check(np.array_equal(warmed[:S], cold[:S]), 'S changed')
        if j:
            check(np.array_equal(warmed[stages[0]], cold[stages[0]]), 'B anchor changed')
        fp = norm(warmed[section]-cold[section])/norm(cold[section])

        def pair(v, eps):
            x, y = state.copy(), state.copy()
            x[section] += eps*v
            y[section] -= eps*v
            diff = run(board, x)-run(board, y)
            if j:
                check(not np.any(diff[:S+D]), 'B fed back')
            return diff[section], x[section]-y[section]

        def power(eps, n):
            v = starts[j, index].copy()
            for _ in range(n):
                y = pair(v, eps)[0]/np.float32(2*eps)
                gain = norm(y)
                v = y*np.float32(1/gain)
            return gain
        p25 = power(.001, 25)
        p25b = power(.03, 25)
        # Small Arnoldi projection. The right singular vector of the sampled
        # actions gives only a candidate. Re-evaluate that secant directly.
        q = np.zeros((40, D))
        images = np.zeros_like(q)
        v = starts[j, index].astype(float)
        for i in range(len(q)):
            q[i] = v/norm(v)
            images[i] = pair(q[i], .03)[0]/.06
            v = images[i].copy()
            span = q[:i+1]
            for _ in range(2):
                v -= (span@v)@span
        h = q@images.T
        ev, vec = np.linalg.eig(h)
        t = np.argmax(np.abs(ev))
        ritz = abs(ev[t])
        residual = np.linalg.norm(vec[:, t]@images-ev[t]*(vec[:, t]@q))
        direction = np.linalg.eigh(images@images.T)[1][:, -1]@q
        secs = [norm(y)/norm(x) for y, x in (pair(direction, h) for h in (.01, .03, .1))]
        state = settled
        defect = norm(next_state[section]-state[section])/norm(state[section])
        late = power(.03, 25)
        results.append([fp, p25, p25b, ritz, residual, defect, late, *secs])
    return np.array(results)


for name in ('champion', 's7_28ep'):
    path = root/f'weights/hexode_{name}_128k.bin'
    check(lib.load_s7(bytes(path)) == S+2*D, 'S7 load')
    print(name, 'board stage fp p25(.001) p25(.03) ritz40 res fp128 p25late(.03) sec(.01,.03,.1)', flush=True)
    vals = []
    for i, board in enumerate(boards):
        a = probe(board, i)
        vals.append(a)
        for label, row in zip('AB', a):
            print(i, label, *(f'{x:.7g}' for x in row), flush=True)
    for k, v in zip('AB', np.array(vals).transpose(1, 0, 2)):
        print(name, k, 'max', *(f'{x:.7g}' for x in v.max(axis=0)),
              'counts<.82', *(v[:, 1:4] < .82).sum(axis=0),
              'secant>1(all eps)', int((v[:, -3:].min(axis=1) > 1).sum()), flush=True)
