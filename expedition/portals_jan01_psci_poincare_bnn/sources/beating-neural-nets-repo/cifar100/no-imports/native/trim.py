"""Keep everything the loader maps, drop the optional ELF section table."""
path=input()
with open(path,'rb') as f:x=bytearray(f.read())
def number(at,size=8):
    return int.from_bytes(x[at:at+size],'little')
assert x[:6]==b'\x7fELF\x02\x01'
start,step,count=number(32),number(54,2),number(56,2)
stop=max([start+step*count]+[
    number(p+8)+number(p+32) for p in range(start,start+step*count,step)
])
assert stop<=number(40)<=len(x)
x[40:48]=bytes(8)
x[58:64]=bytes(6)
with open(path,'wb') as f:f.write(x[:stop])
