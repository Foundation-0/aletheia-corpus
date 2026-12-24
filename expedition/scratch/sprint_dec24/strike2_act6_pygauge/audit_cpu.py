"""Extra CPU-only stream tests. No model, training or device imports."""

import contextlib, io, json, os
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
import numpy as np
import gauge
from codec import require, BASE, CLOSED, FIRST, NEW, WARM, FAR, END
from data import safe_check


def features(docs, carry):
    with contextlib.redirect_stdout(io.StringIO()):
        return gauge.build("toy", "cpu", docs, {b" ": BASE}, lambda x: tuple(x), carry)


def check():
    raw = b"abc def " * 20
    prefix = raw * 2
    altered = [
        prefix[:i] + bytes([prefix[i] ^ 255]) + prefix[i + 1 :] + raw
        for i in range(320)
    ]
    y, f = features([prefix + raw] + altered, False)
    require(np.all(y[2::3] == y[2]) and np.all(f[2::3] == f[2]), "chunk reset failure")
    # Intervene at each whole-word boundary. Count and recency target masses
    # are likelihood terms. Their values can change at the current target.
    docs = [prefix + raw] + [
        prefix + raw[:i] + b"XYZ " * (40 - i // 4) for i in range(0, 160, 4)
    ]
    for mode in (False, True):
        y, f = features(docs, mode)
        for j, i in enumerate(range(0, 160, 4), 1):
            r = j * 3 + 2
            require(
                np.array_equal(y[r, :i], y[2, :i])
                and np.array_equal(f[r, :i], f[2, :i])
                and f[r, i, 1] == f[2, i, 1],
                "suffix dependence",
            )
    y, f = features([raw, raw], True)
    require(
        np.array_equal(y[0], y[1]) and np.array_equal(f[0], f[1]), "document carry leak"
    )
    mem = gauge.Memory()
    for i in range(1000):
        mem.update(i % 131)
        if i % 20 == 0:
            pcs, prs, _ = zip(*(mem.lookup(u) for u in mem.items))
            require(
                abs(sum(pcs) - 1) < 1e-12 and abs(sum(prs) - 1) < 1e-12,
                "cache normalization",
            )
    symbols = [bytes([i]) for i in range(256)]
    good = chr(BASE + 97) + chr(BASE + 98)
    safe_check([good, chr(FIRST) * 2], symbols)
    caught = []
    for bad in [
        *range(BASE + CLOSED, NEW),
        NEW,
        WARM,
        FAR,
        END,
        0,
        511,
        *[BASE + i for i in b"()[]{}:,.=\r\n"],
    ]:
        for p in (chr(FIRST) + chr(bad), chr(bad) + chr(FIRST)):
            try:
                safe_check([good, p], symbols)
            except ValueError:
                caught.append(list(map(ord, p)))
            else:
                raise ValueError("barrier failure")
    return dict(
        chunk_prefixes=320,
        suffixes=80,
        document_resets=1,
        normalization_tests=50,
        illegal_merges_rejected=caught,
        failures=0,
    )


if __name__ == "__main__":
    Path(__file__).with_name("cpu_checks.json").write_text(
        json.dumps(check(), indent=2) + "\n"
    )
