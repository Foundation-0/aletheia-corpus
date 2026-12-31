"""Use the requested isolated interpreter for offline validation even with system python3."""

import importlib.util, os, sys
from pathlib import Path


def offline():
    os.environ.update(
        CUDA_VISIBLE_DEVICES="",
        HF_HUB_OFFLINE="1",
        PYTHONDONTWRITEBYTECODE="1",
        RAYON_NUM_THREADS="2",
        OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="2",
        OMP_NUM_THREADS="2",
    )
    if any(
        importlib.util.find_spec(f) is None for f in ("numpy", "tokenizers", "scipy", "torch")
    ):
        py = str(Path.home() / ".venvs/aletheia-gpu/bin/python3")
        if sys.executable == py:
            raise RuntimeError("Install NumPy, scipy, torch and tokenizers")
        os.execv(py, [py, *sys.orig_argv[1:]])
