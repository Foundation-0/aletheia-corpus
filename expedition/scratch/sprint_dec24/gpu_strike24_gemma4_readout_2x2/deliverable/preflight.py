import sys, subprocess
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def verify_inputs():
    freeze=S23/'results/freeze.sha256'
    check(sha(freeze)=='5b150fb664d9c171c92fece3899f3f050388657eeb7adf0a5988a85590919ced','S23')
    subprocess.run(['sha256sum','--quiet','-c',freeze],cwd=S23,check=True)
    pin=read(S23/'results/inputs.json')
    sel=read(S23/'results/selection.json')
    paths={A/FILE:pin['A'],B/FILE:pin['B3'],T/FILE:pin['teacher'],OLD/'cal.json':pin['cal'],A/'gemma4_lut4.py':pin['loader'],A/'config.json':manifest['config_sha256']}
    for tag in ['J_local_80','plus_R']:
        paths[OLD/(tag+'.safetensors')]=sel['hashes'][tag]
    for p,expect in paths.items():
        actual=sha(p)
        print(p,actual,flush=True)
        check(actual==expect,str(p))
    for p in [OLD/'norm_inputs.safetensors',A/'tokenizer.json',freeze,S23/'results/selection.json',S23/'results/inputs.json',S23/'results/rank_norm.json']:
        paths[p]=sha(p)
    inventory()
    return {str(p):h for p,h in paths.items()}
if __name__=='__main__':
    check(not (HERE/'freeze.sha256').exists(),'sealed')
    save(RES/'inputs.json',verify_inputs())
