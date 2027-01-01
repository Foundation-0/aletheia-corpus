"""Copy just the two reviewed inference files. Verify byte identity."""
import os,hashlib,shutil,sys
from pathlib import Path
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def copy(folder):
    src=Path(folder)
    dst=Path('choice')
    assert not dst.exists() and not Path('freeze.md').exists()
    dst.mkdir()
    for name in ['model.py','data.pt']:
        assert (src/name).is_file() and not (src/name).is_symlink()
        shutil.copyfile(src/name,dst/name)
        assert sha(src/name)==sha(dst/name)
        print(name,sha(src/name))
if __name__=='__main__':copy(sys.argv[1])
