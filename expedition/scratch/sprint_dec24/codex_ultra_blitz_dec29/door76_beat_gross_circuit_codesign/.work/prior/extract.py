import urllib.request,io,zipfile,hashlib
payload=urllib.request.urlopen("https://raw.githubusercontent.com/QEC-pages/2BGA-codes/403d194c3f98f0cadc236aecbc4a8b6139ccf23c/nonabelian.zip").read()
print(len(payload),hashlib.sha1(('blob '+str(len(payload))+'\0').encode()+payload).hexdigest())
z=zipfile.ZipFile(io.BytesIO(payload))
for p in z.namelist():
 if 'order90_k12' in p:
  print(p)
  for k,line in enumerate(z.read(p).decode().splitlines(),1):
   if 'wt6wtL3' in p or line.split()[3:4]==['12']:print(k,line)
