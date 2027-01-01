"""Read batches from the immutable uint8 feature matrices used by 6.2 Astra."""

import mmap
from pathlib import Path

import numpy as np
from numpy.lib import format as npy_format


class PackedNpy:
    """Keep the .npy header in memory and map only the rows being copied."""

    def __init__(self, path):
        self.path = Path(path)
        with self.path.open("rb") as src:
            version = npy_format.read_magic(src)
            if version == (1, 0):
                read_header = npy_format.read_array_header_1_0
            elif version == (2, 0):
                read_header = npy_format.read_array_header_2_0
            else:
                raise ValueError(f"{path}: unsupported packed NPY version {version}")
            self.shape, fortran, dtype = read_header(src)
            if len(self.shape) != 2 or fortran or dtype != np.uint8:
                raise ValueError(f"{path}: expected a 2-D, row-major uint8 matrix")
            self.offset = src.tell()
            end = self.offset + self.shape[0] * self.shape[1]
            if src.seek(0, 2) < end:
                raise ValueError(f"{path}: truncated packed feature file")

    def read(self, rows, start, end):
        """Copy columns [start, end) for a row slice or stack-split indices."""
        n, width = self.shape
        if not 0 <= start <= end <= width:
            raise IndexError("column range outside packed features")
        if isinstance(rows, slice):
            lo, hi, step = rows.indices(n)
            if step != 1:
                raise ValueError("packed batches require unit stride")
            indices = None
        else:
            rows = np.asarray(rows)
            if rows.ndim != 1 or rows.dtype.kind not in "iu":
                raise TypeError("expected 1-D integer row indices")
            lo, hi = (int(rows.min()), int(rows.max()) + 1) if rows.size else (0, 0)
            if lo < 0 or hi > n:
                raise IndexError("row outside packed features")
            indices = rows.astype(np.intp, copy=False) - lo

        if hi <= lo or start == end:
            count = max(0, hi - lo) if indices is None else len(indices)
            return np.empty((count, end - start), dtype=np.uint8)

        first = self.offset + lo * width
        padding = first % mmap.ALLOCATIONGRANULARITY
        length = padding + (hi - lo) * width
        with self.path.open("rb", buffering=0) as src, mmap.mmap(
            src.fileno(), length, access=mmap.ACCESS_READ, offset=first - padding
        ) as window:
            block = np.ndarray((hi - lo, width), np.uint8, window, offset=padding)
            try:
                if indices is None:
                    return block[:, start:end].copy(order="C")
                # NumPy advanced indexing copies the selected columns and rows.
                return np.ascontiguousarray(block[indices, start:end])
            finally:
                del block

