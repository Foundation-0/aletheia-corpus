from pathlib import Path
import re
root = Path('/tmp/wt_strike14_lhsq_gpu/tools/deep-coarse-graining')
orig = Path('reference/exp_layer2_inversion.py').read_text()
def part(a,b):
    return orig[orig.index(a):orig.index(b,orig.index(a))]
s=Path('../verify_deep_coarse_graining_exact_q.py').read_text()
s=s.replace('for Strike 14: Deep Discrete Coarse-Graining (DCG-1..DCG-5)','for Deep Discrete Coarse-Graining')
s=re.sub(r'DCG-?\d[A-Z]?[_: ]?', '',s)
s=s.replace('dcg1_case','hodge_case').replace('Strike-12 Braid','Reversible mixture bound').replace('Strike-12 ','').replace('STRIKE12_BRAID','MIXTURE_BOUND')
(root/'verify_deep_coarse_graining_exact_q.py').write_text(s)
s=Path('reference/guarded_runtime.py').read_text().replace("'RESULTS.json'","f'{sys.argv[1] if len(sys.argv)>1 else 0}.json'").replace('PREREG.md','PROTOCOL.md')
s=s.replace("doc = json.loads(VERDICT.read_text()) if VERDICT.exists() else {}",'doc = {}').replace("row = doc[key] =", "row = doc =").replace('1428e0cd3a50068b94221e576c0bf74be488ce12a8fce8e7d615554867270314',__import__('hashlib').sha256((root/'PROTOCOL.md').read_bytes()).hexdigest()).replace('(.76)','(.68)')
s=s.replace('while not self.done.wait(.05):\n            self.sample()', '''try:
            while not self.done.wait(.05):
                self.sample()
                check(self.samples[-1][2] < 6656*2**20, 'device cap')
        except Exception:
            os._exit(70)''')
s=s.replace("ROOT / 'receipts' /", "ROOT /").replace("import statistics\n","")
s=s[:s.index('def stats')] + s[s.index('def write'):]
s=s.replace("VERDICT = ROOT / f'{sys.argv[1] if len(sys.argv)>1 else 0}.json'", "VERDICT = ROOT / 'partial.json'").replace('    check(os.getenv(\'ALETHEIA','    global VERDICT\n    VERDICT = ROOT / (key + ".json")\n    check(os.getenv(\'ALETHEIA')
(root/'guarded_runtime.py').write_text(s)
s='''"""Measure total code length after clustering tokens by their neighbours.

Baseline codecs, model, training schedule and runtime adapted from weft PR 518.
"""
import statistics
from scipy.cluster.hierarchy import linkage, cut_tree
from scipy.special import stdtr
''' + part('import hashlib','PRIOR_REPRO').replace('execute, stats','execute')
s=s[:s.index('ARMS =')] + '''ARMS = ("l1_baseline", "l2_factored_supersymbol", "l2_entropy_spike",
        "lhsq_random_class_null", "lhsq_rev_only_ablation", "lhsq_bi_full")
SOURCE = Path("/usr/lib/python3.14")
CORPORA = ("grammar", "cpython")
''' + part('def flops','def grammar')+part('def merge','def online_audit')
s=s.replace('def level2_codes(ids, parity):','def level2_codes(ids):').replace(' parity None uses all offsets,','').replace("    # parity 1 uses odd offsets only (the misaligned null's evidence).\n","").replace('        if parity is not None:\n            keys = keys[np.arange(len(keys)) % 2 == parity]\n','')
s=s.replace('    segs = []\n','').replace('out, segs = [], []','out = []').replace('dtype=np.int32), segs','dtype=np.int32)')
s=re.sub(r'^ +segs.append.*\n','',s,flags=re.M)
(root/'benchmark.py').write_text(s)
m=part('class Block','def context').replace('arm, pmi, surprise','arm, surprise').replace('self.arm, self.pmi, self.surprise','self.arm, self.surprise').replace('self.arm in COMPRESSED','self.arm == ARMS[2]')
m=m[:m.index('            sa = sb')] + '\n'.join(line[4:] for line in part('                # Cut after','                if self.arm == ARMS[3]').splitlines()) + '\n' + m[m.index('            first ='):]
m=m.replace('x,probe=None','x').replace('            if probe is not None:\n                probe.update(left=left,z=z,q=q,pooled=pooled,sa=sa,sb=sb)\n','')
m=m.replace('self.emb = nn.Embedding(V,D)','size = 128 if arm in ARMS[3:] else V\n        self.emb = nn.Embedding(size,D)').replace('nn.Linear(D,V,','nn.Linear(D,size,')
m=m.replace('self.emb(x)', 'self.emb(x)').replace('        self.register_buffer(\'mask\'', '''        if arm in ARMS[3:]:
            self.local_emb = nn.Embedding(V,D//2)
            self.local_out = nn.Linear(D//2,V,bias=False)
        self.register_buffer('mask\'''')
Path('model.txt').write_text(m)
