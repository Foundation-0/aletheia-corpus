"""Worker-side replacement functions; build_worker injects D2 and BOOK_SHA."""
from functools import lru_cache


@lru_cache(maxsize=4)
def templates(t, device):
    a = t.tensor(D2, device=device).abs().float()*.5
    parity = a.sum(1).long() % 2
    signs = 1-2*t.eye(8, device=device)
    ans = []
    for p in range(2):
        # In the absolute orthant, a wrong-parity representative needs exactly
        # one sign repair. Any additional pair of flips can only increase SSE.
        choices = t.cat((a[parity == p], (a[parity != p, None, :]*signs).reshape(-1, 8)))
        ans.append((choices, choices.T.contiguous(), choices.square().sum(1)))
    return ans


def e8_project(t, x):
    with t.autocast(device_type=x.device.type, enabled=False):
        z = x.reshape(-1, 8).float()
        bank = templates(t, x.device)
        result = t.empty_like(z)
        for lo in range(0, len(z), 2048):
            chunk = z[lo:lo+2048]
            for shift in (.25, -.25):
                y = chunk-shift
                negative = y < 0
                parity = negative.sum(1) % 2
                q = t.empty_like(y)
                for p, (choices, bt, norm) in enumerate(bank):
                    mask = parity == p
                    folded = y[mask]
                    ix = (2*folded.abs() @ bt - norm).argmax(1)
                    q[mask] = t.where(negative[mask], -choices[ix], choices[ix])+shift
                cost = (chunk-q).square().sum(1, keepdim=True)
                if shift > 0:
                    best, best_cost = q, cost
                else:
                    best = t.where(cost < best_cost, q, best)
            result[lo:lo+len(chunk)] = best
        return result.reshape_as(x)


def codec_check(t, device):
    import hashlib

    t.set_float32_matmul_precision("highest")
    w = t.arange(65536, device=device)
    tab = t.tensor(D2, device=device)
    sign7 = (w[:, None] >> t.arange(7, device=device)) & 1
    signs = 1-2*t.cat([sign7, sign7.sum(1, keepdim=True) % 2], dim=1)
    q4 = 2*tab[w >> 8]*signs + (1-2*((w >> 7) & 1))[:, None]
    if hashlib.sha256(q4.to(t.int8).cpu().numpy().tobytes()).hexdigest() != BOOK_SHA:
        raise ValueError("GPU vs local codebook")
    full = q4.float()*.25
    if not t.equal(e8_project(t, full), full):
        raise ValueError("GPU codeword round trips")
    gen = t.Generator(device=device).manual_seed(2108)
    x = t.randint(-64, 65, (64, 8), generator=gen, device=device).float()/8
    q = e8_project(t, x)
    for inp, pred in zip(x, q):
        if (pred-inp).square().sum().item() != (full-inp).square().sum(1).min().item():
            raise ValueError("GPU finite nearest")


def gpu_codec_check(t):
    codec_check(t, "cuda")
