"""Post-lock, pre-timing secondary measurement. No change to the primary ladder."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design48 import *
if __name__=='__main__':
    check(Path('TEST_OPEN.json').exists() and not Path('raw/serve_winner.mem_kib').exists(),'registration window')
    dump('DENSITY_PLAN.json',dict(source=digest('density52.py'),lock=digest('LOCK.json'),trials=list(range(4)),
        order=['CASCADE-512K','LOCAL'],recorded_ns=time.time_ns(),
        design='Supplement only. Seed 24017 first four 128K clean trials concatenated as one 524288-token stream, no reset. 64 embedded facts and four reads. Original G3 unchanged. Reverse measurement order. Same bands, timing and ledger.'),True)
