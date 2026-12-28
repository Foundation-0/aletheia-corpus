import tempfile,subprocess
from pathlib import Path
with tempfile.TemporaryDirectory() as temp:
    for cu in sorted(Path('../deliverable/src').glob('*.cu')):
        cmd=['nvcc','-std=c++17','-O3','-arch=sm_86','-Xcompiler','-Wall,-Wextra,-Werror,-Wconversion','-Werror','all-warnings','-c',str(cu),'-o',str(Path(temp)/cu.with_suffix('.o').name)]
        result=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.stdout or result.returncode: raise RuntimeError(result.stdout)
        print(cu,'compiled cleanly')
