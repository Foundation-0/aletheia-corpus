"""Reuse CUDA launches for the R1 recurrent scan during inference only."""
from contextlib import contextmanager
import torch
import cdqi_1m_models as models
from cdqi_1m_protocol import require


@contextmanager
def cached_scan():
    eager = models.hd_scan
    cache = {}

    def scan(q, k, v, beta, decay, pre):
        args = (q, k, v, beta, decay)
        if not q.is_cuda or q.dtype != torch.float32 or q.size(2) not in (128, 512, 1024, 2048, 4096):
            return eager(*args, pre)
        key = (pre, tuple((x.shape, x.stride()) for x in args))
        if key not in cache:
            expected = eager(*args, pre)
            buffers = [x.clone() for x in args]
            graph = torch.cuda.CUDAGraph()
            with torch.cuda.graph(graph, stream=torch.cuda.current_stream()):
                outputs = eager(*buffers, pre)
            graph.replay()
            require(all(torch.equal(x, y) for x, y in zip(expected, outputs, strict=True)), "scan parity")
            cache[key] = graph, buffers, outputs
            return expected
        graph, buffers, outputs = cache[key]
        for buf, arg in zip(buffers, args, strict=True):
            buf.copy_(arg)
        graph.replay()
        return tuple(x.clone() for x in outputs)

    models.hd_scan = scan
    try:
        yield
    finally:
        models.hd_scan = eager
        cache.clear()
