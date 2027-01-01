import numpy as np,sys,subprocess
for path in sys.argv[1:]:
 x=np.fromfile(path,dtype=np.uint16).reshape(-1,21)
 x=np.unique(np.ascontiguousarray(x).view('S42')).view(np.uint16).reshape(-1,21)
 print(path,len(x),flush=True)
 with subprocess.Popen(['./scheck'],stdin=subprocess.PIPE) as f:
   np.savetxt(f.stdin,x,fmt='%d')
 f.check_returncode() if hasattr(f,'check_returncode') else None
 assert f.returncode==0
