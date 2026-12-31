"""Run the same six arms and telemetry with only the tree runtime optimized."""

import sys
from pathlib import Path

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parent))
import live71
from live71 import b

original = live71.extended


def optimized(tasks, out, uid, torch):
    import fast71
    from v4_turbo import native

    probe = b.kernel_probe

    def probes(model, runtime, tree, lib, torch):
        shapes = probe(model, runtime, tree, lib, torch)
        fast71.install(tree, model, runtime, native, lib, torch, out)
        return shapes

    b.kernel_probe = probes
    return original(tasks, out, uid, torch)


if __name__ == "__main__":
    live71.HERE = HERE
    live71.extended = optimized
    live71.main()
