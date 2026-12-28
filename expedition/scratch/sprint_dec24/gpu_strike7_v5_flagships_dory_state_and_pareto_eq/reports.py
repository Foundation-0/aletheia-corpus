from pathlib import Path
import hashlib,json,statistics,subprocess
D=Path('deliverable')
read=lambda f:json.loads((D/'results'/(f+'.json')).read_text())
def med(source,key,quantity="tps"):
    rows=read("decode-"+source)["runs"]
    return statistics.median(x[quantity] for x in rows if x["arm"]==key)
def ratio(a,b):return med("hybrid",a)/med("hybrid",b)
def write():
    tables=subprocess.check_output(["python3","-I","-B","src/replay.py"],cwd=D,text=True)
    names=["Quantization on the hybrid backbone","Quantization on the dense backbone","Hybrid follow-up","State continuity","State tracking","Board telemetry"]
    chunks=dict(zip(names,["## "+s for s in tables.split("\n## ")]))
    chunks[names[0]]=chunks[names[0]][3:]
    notes=Path('notes.md').read_text().replace('NATIVE_RATIO',f'{ratio("robust","native"):.4f}').replace('COMMON_RATIO',f'{ratio("robust","v4"):.4f}').replace('NF_RATIO',f'{ratio("robust","nf"):.4f}')
    for i,name in enumerate(names):notes=notes.replace(f"TABLE{i}",chunks[name].strip())
    (D/"RESULTS.md").write_text(notes)
    return notes
if __name__=='__main__':write()
