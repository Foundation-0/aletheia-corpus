import json
import time

import torch as t

SEEDS = (17, 29, 43)


def sync():
    t.cuda.synchronize()
    return time.perf_counter()


def emit(event, **data):
    print(
        "S1B "
        + json.dumps(dict(event=event, **data), separators=(",", ":"), allow_nan=False),
        flush=True,
    )
