import subprocess,sys,resource,os,pathlib,hashlib
root=pathlib.Path(__file__).parent
for name in ['attack','report','verify']:
  hashes=[]
  for flags in ('-I -B','-I -O -B','-I -B -W error'):
    with (root/(sys.argv[1]+name+str(len(hashes))+'.out')).open('wb') as file:
      subprocess.run(['python3',*flags.split(),name+'.py'],stdout=file,check=True)
    peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    h=hashlib.sha256(pathlib.Path(file.name).read_bytes()).hexdigest()
    print(name,flags,h,peak,'KiB',flush=True)
    hashes.append(h)
    if peak>=102400:raise RuntimeError('RSS')
  if len(set(hashes))!=1:raise RuntimeError('parity')
