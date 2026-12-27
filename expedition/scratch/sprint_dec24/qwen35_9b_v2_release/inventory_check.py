import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def audit():
    before=set(Path('before.weights').read_text().splitlines())
    after=set(Path('after.weights').read_text().splitlines())
    extra=after-before
    unrelated=HERE.parent/'opus56_blood_ir_continuum_verifier'
    for item in extra:
        name,size,_=item.split('\t')
        p=Path(name)
        check(p.is_relative_to(unrelated) and p.suffix=='.bin' and int(size)<2**21 and
              (p.name=='zstd_frame.bin' or p.is_relative_to(unrelated/'blood_tc/cache')),name)
        with p.open('rb') as f:
            header=f.read(64)
            check(not header.startswith((b'PK\x03\x04',b'GGUF',b'\x80\x02')) and header[8:9]!=b'{',name)
    check(not any(str(HERE)+'/' in name for name in after),'work weights')
    check(not before-after,'inventory removals or changes')
    result=dict(matches_before=len(before),matches_after=len(after),unrelated_fixture_or_cache_bins=len(extra),
                new_model_weights=0,work_directory_weights=0,baseline_unchanged=True)
    save('weight-audit.json',result)
    return result
if __name__=='__main__': print(audit())
