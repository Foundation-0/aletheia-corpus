"""Transcode the saved graph to a compact stream for the compiled verifier."""
import json,gzip,pathlib
data=pathlib.Path("vertices.jsonl")
src=data.open() if data.exists() else gzip.open("vertices.jsonl.gz","rt")
with src,open('graph_terms.txt','w') as out:
    for line in src:
        v=json.loads(line)
        out.write(str(v['component'])+' '+' '.join(' '.join(map(str,t)) for t in v['terms_bitmasks'])+'\n')
