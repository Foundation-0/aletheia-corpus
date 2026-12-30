"""Supply only the pinned raw test text to the portable prompt replay."""
from pathlib import Path
import hashlib
import gzip
import json
import pyarrow.parquet as pq

p=json.loads(Path('PREREGISTRATION.json').read_text())
hub=Path.home()/'.cache/huggingface/hub'
for f in hub.glob('datasets--*--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet'):
    if hashlib.sha256(f.read_bytes()).hexdigest()==p['parquet_sha256']['test']:
        lines=pq.read_table(f,columns=['text']).column(0).to_pylist()
        data='\n'.join(s for s in lines if s.strip()).encode()
        if hashlib.sha256(data).hexdigest()!=p['expected_corpus']['corpus']['test']:
            raise ValueError('test corpus')
        Path('test.utf8.gz').write_bytes(gzip.compress(data,mtime=0))
        break
else:
    raise FileNotFoundError('pinned test split')
