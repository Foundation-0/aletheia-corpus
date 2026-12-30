"""CPU algebra, causality and source audit. The GPU probe is opt-in from the runner."""
import ast
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
if __name__ == '__main__':
    os.environ['CUDA_VISIBLE_DEVICES'] = ''

import torch
from torch.nn import functional as F
import triton_csp1_scan as scan


def require(ok, why):
    if not ok:
        raise ValueError(why)


def static_audit():
    """Parse Python and lower to target-independent Triton IR only. No backend or driver."""
    from triton._C.libtriton import ir
    from triton.compiler import ASTSource
    sources = sorted(ROOT.glob('*.py'))
    for path in sources:
        require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))),
                f'bare assert in {path}')
    variants = []
    for fn, back in itertools.product((scan._scan, scan._diag), (False, True)):
        context = ir.context()
        ir.load_dialects(context)
        sig = dict.fromkeys(fn.arg_names[:5], '*fp32')
        sig.update(L='i32', D='constexpr', C='constexpr', BACK='constexpr')
        constants = dict(D=64, C=scan.CHUNK, BACK=back)
        if not back:
            for name in ('H', 'DA'):
                sig[name], constants[name] = 'constexpr', None
        options = SimpleNamespace(debug=False, sanitize_overflow=False)
        mod = ASTSource(fn, sig, constants).make_ir(None, options, {}, {}, context)
        require(mod.verify() and 'tt.scan' in str(mod), 'missing Triton scan')
        variants.append(fn.__name__ + ('_backward' if back else '_forward'))
    return dict(ttir=variants, sources=[p.name for p in sources], bare_asserts=0)


LENGTHS = (1, 16, 63, 127, 128, 129, 256, 512, 1024, 2048, 2051)
CASES = ('contractive', 'unitary', 'diagonal')


def rational():
    def mul(p, q):
        a, b, c, d = p
        e, f, g, h = q
        return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)

    def combine(second, first):
        a, b = second
        c, d = first
        return mul(a, c), tuple(x+y for x, y in zip(mul(a, d), b))

    def square(x):
        return sum(t*t for t in x)

    units = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
             (Fraction(3,5), 0, 0, Fraction(4,5)), (Fraction(1,2),)*4]
    require(mul(units[1], units[2]) == units[3] != mul(units[2], units[1]), 'order')
    maps = [(tuple(k*x for x in u), units[(i+1) % len(units)])
            for k in (1, Fraction(2,3)) for i, u in enumerate(units)]
    for x, y in itertools.product(maps, repeat=2):
        require(square(combine(x, y)[0]) == square(x[0])*square(y[0]) <= 1, 'norm')
        for z in maps:
            require(combine(combine(x, y), z) == combine(x, combine(y, z)), 'associativity')
    return dict(affine_triples=len(maps)**3, norm_pairs=len(maps)**2)


def sequential(a, b, diagonal=False):
    """Independent oracle via left action matrices. Unbind once for linear storage."""
    if not diagonal:
        w, x, y, z = a.unbind(-1)
        a = torch.stack((w,-x,-y,-z, x,w,-z,y, y,z,w,-x, z,-y,x,w), -1).unflatten(-1,(4,4))
    state = torch.zeros_like(b[:, 0])
    states = []
    for m, v in zip(a.unbind(1), b.unbind(1)):
        state = (m*state if diagonal else (m @ state.unsqueeze(-1)).squeeze(-1)) + v
        states.append(state)
    return torch.stack(states, 1)


def inputs(n, case):
    rng = torch.Generator().manual_seed(26000 + n)
    def draw():
        return torch.randn(2, n, 3, 4, generator=rng)
    x, b, g = draw(), draw(), draw()
    if case == 'diagonal':
        return x.sigmoid(), b, g
    q = F.normalize(x, dim=-1)
    if case == 'unitary':
        # Keep state and suffix cotangent RMS O(1) across lengths in the lossless case.
        return q, b / n**.5, g / n**.5
    return q * draw()[..., :1].sigmoid(), b, g


def derivatives(fn, a, b, g):
    a, b = a.detach().requires_grad_(), b.detach().requires_grad_()
    h = fn(a, b)
    return (h.detach(), *torch.autograd.grad(h, (a, b), g))


def error(x, y):
    diff = (x.double() - y.double()).abs().max().item()
    require(0 <= diff < float('inf'), 'non-finite error')
    return diff


def scan_probe(n, case, gpu=False):
    diagonal = case == 'diagonal'
    a, b, g = inputs(n, case)
    ref = scan.diag_scan_ref if diagonal else scan.csp1_scan_ref
    if gpu:
        # Exercise the actual D=64 model specialization, including simultaneous streams.
        rng = torch.Generator().manual_seed(26000 + n)
        ids = torch.randint(3, (16,), generator=rng)
        a, b, g = (v.index_select(2, ids).to('cuda') for v in (a, b, g))
        fn = scan.diag_scan if diagonal else scan.csp1_scan
        truth = derivatives(ref, a, b, g)
    else:
        fn = ref
        truth = derivatives(lambda x, y: sequential(x, y, diagonal),
                            a.double(), b.double(), g.double())
    h, da, db = derivatives(fn, a, b, g)
    result = dict(forward=error(h, truth[0]), da=error(da, truth[1]), db=error(db, truth[2]))
    if not gpu:
        ma, mb = scan.adjoint_ref(a, h, g, diagonal)
        result.update(reverse_da=error(ma, truth[1]), reverse_db=error(mb, truth[2]))
    split = max(1, n//2)
    a1, b1 = a.clone(), b.clone()
    a1[:, split:] *= -1
    b1[:, split:] += 1
    result['leak'] = error(fn(a1,b1)[:, :split], h[:, :split])
    return result


def parity(gpu=False):
    """Step zero uses the stricter 1e-4 self-test even for the two input gradients."""
    rows = {case:{str(n):scan_probe(n, case, gpu) for n in LENGTHS} for case in CASES}
    maxima = {k:max(v[k] for grid in rows.values() for v in grid.values())
              for k in rows[CASES[0]]['1']}
    tol = 1e-4 if gpu else 1e-5
    return dict(rows=rows, maxima=maxima, passed=maxima['leak'] == 0 and max(maxima.values()) < tol)


@torch.no_grad()
def model_checks(device='cpu'):
    import csp1_models as m
    import shtuka_stage2_models as old
    out = {}
    for seed in (2303,2311,2333):
        g = torch.Generator().manual_seed(seed)
        x = torch.randint(256, (2, 141), generator=g).to(device)
        a, w = m.gauge(torch.randn(64, 64, generator=g).to(device))
        residual = error(a @ (w @ w.mT), torch.eye(4, device=device))
        leaks, controls = {}, {}
        for arm in m.ARMS:
            model = m.fresh(arm, seed, device).eval()
            base = model(x)
            changes = []
            for cut in (1, 31, 32, 64, 127, 128, 140):
                altered = x.clone()
                altered[:, cut:] = (altered[:, cut:] + 17) % 256
                changes.append(error(model(altered)[:, :cut], base[:, :cut]))
            leaks[arm] = max(changes)
            if device == 'cpu' and arm not in m.GATED:
                original = old.ByteLM(old.PURE if arm == m.UNIT else arm)
                original.load_state_dict(model.state_dict())
                controls[arm] = error(original(x), base)
        out[str(seed)] = dict(max_leak=leaks, control_errors=controls, metric_error=residual)
    passed = all(max(v['max_leak'].values()) == 0 and v['metric_error'] < 1e-5 and
                 max(v['control_errors'].values(), default=0.) < 1e-5 for v in out.values())
    return dict(seeds=out, passed=passed)


@torch.no_grad()
def lossless_words():
    """Known-rotation sanity check only. No fitted model and no KG-4 credit."""
    from door26_tasks import S4Words, Words, GROUPS
    out = {}
    for name, group in zip(GROUPS, (S4Words(), Words()), strict=True):
        rows = out[name] = {}
        for n in (256, 1024):
            x, null, y = group.test(811+20000+10*n, n, 'cpu')
            def predict(tokens):
                a = scan.conj(tokens)
                b = torch.zeros_like(a)
                b[:, 0] = a[:, 0]
                q = scan.conj(scan.csp1_scan_ref(a, b)[:, -1])
                dots = q @ group.atoms.T
                if name == 'S4':
                    dots = dots.abs()
                return dots.argmax(-1)
            hits = int((predict(x) == y).sum())
            other = int((predict(null) == y).sum())
            require(hits == len(y) and other == 24, 'lossless limit or crossed null')
            rows[str(n)] = dict(correct=hits, null_correct=other, examples=len(y))
    return out


def verify():
    report = dict(static=static_audit(), rational=rational(), scan=parity(), models=model_checks(),
                  known_rotation_only=lossless_words())
    report['passed'] = report['scan']['passed'] and report['models']['passed']
    return report


if __name__ == '__main__':
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    result = verify()
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
    require(result['passed'], 'failed CPU verification')
