"""Full-vocabulary cross-checks on the same 32 windows, plus dialogue and fused IH-4 controls."""
from common import *
import chat,build,evaluate,decode

def run(s,mode):
    import rounding
    rounding.verify()
    # Compare the exact S63 codebook used in the original Metal study and the
    # one-shot Gaussian alternative on the same held-out prefix.
    sys.argv=sys.argv[:3]+['16384']
    evaluate.run(s,'loop')
    gc.collect()
    torch.cuda.empty_cache()
    for arm in ('raw','metal','rms'):
        print('building',arm)
        build.run(s,arm)
        gc.collect()
        torch.cuda.empty_cache()
        sys.argv=sys.argv[:3]+['16384']
        evaluate.run(s,arm)
        gc.collect()
        torch.cuda.empty_cache()
