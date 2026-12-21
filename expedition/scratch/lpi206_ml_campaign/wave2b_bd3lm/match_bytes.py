import hashlib,json,os,shutil,struct
from pathlib import Path
D=Path(__file__).resolve().parent
W=Path.home()/'.cache/huggingface/wave2b_bd3lm_work'
ARMS=['PCWSC-VB','H128-PCWSC-VB','RandProt-Q4']
def payload_sha(path):
    with path.open('rb') as f:
        header=struct.unpack('<Q',f.read(8))[0]
        f.seek(8+header)
        return header,hashlib.file_digest(f,'sha256').hexdigest()
def main():
    paths=[W/(arm+'.safetensors') for arm in ARMS]
    sizes=[p.stat().st_size for p in paths]
    target=max(sizes)
    results=[]
    for arm,path in zip(ARMS,paths):
        header,before=payload_sha(path)
        delta=target-path.stat().st_size
        if delta:
            tmp=path.with_suffix('.header.tmp')
            with path.open('rb') as src,tmp.open('wb') as dst:
                src.read(8)
                dst.write(struct.pack('<Q',header+delta))
                dst.write(src.read(header))
                dst.write(b' '*delta)
                shutil.copyfileobj(src,dst,1024*1024)
            os.chmod(tmp,0o600)
            os.replace(tmp,path)
        _,after=payload_sha(path)
        if before!=after or path.stat().st_size!=target:
            raise RuntimeError('Payload or length changed')
        receipt=D/f'size_{arm}.json'
        info=json.loads(receipt.read_text())
        info['pre_padding_bytes']=info['bytes']
        info['pre_padding_sha256']=info['sha256']
        info['bytes']=target
        with path.open('rb') as f:
            info['sha256']=hashlib.file_digest(f,'sha256').hexdigest()
        info['payload_sha256']=after
        receipt.write_text(json.dumps(info,indent=2)+'\n')
        results.append(dict(arm=arm,pad_header_bytes=delta,payload_sha256=after,bytes=target))
    print(json.dumps(results,indent=2))
if __name__=='__main__':
    main()
