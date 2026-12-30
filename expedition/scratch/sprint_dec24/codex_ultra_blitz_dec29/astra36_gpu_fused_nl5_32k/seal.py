"""Publish deterministic report, plot and exact inventory after collecting R4."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_astra36_gpu import manifest
from publication import render

if __name__=='__main__':
    for name,data in render().items():
        Path(name).write_bytes(data)
    Path('SHA256SUMS').write_bytes(manifest())
