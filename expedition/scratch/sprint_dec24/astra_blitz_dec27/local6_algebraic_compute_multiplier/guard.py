import os,sys,subprocess,time
p=subprocess.Popen(sys.argv[1:])
ma=0
while p.poll() is None:
 try:
  mem={k:int(v.split()[0]) for k,v in (row.split(':',1) for row in open(f'/proc/{p.pid}/status')) if k in ['VmRSS','VmHWM','RssAnon','RssFile']}
  ma=max(ma,mem.get('VmHWM',0))
  if ma>=475*1024:
   p.send_signal(19);print(mem);open('../../smaps','w').write(open(f'/proc/{p.pid}/smaps').read());p.kill();break
 except FileNotFoundError: pass
 time.sleep(0.025)
print('peak KiB',ma,'return',p.wait())
sys.exit(p.returncode)
