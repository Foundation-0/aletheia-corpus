"""Pack one compiled function and the exact 898 trained bytes. No imports.
Run beside pixel.o and the Python py42 model named m.
"""
def leb(n):
    return bytes([n]) if n<128 else bytes([128+n%128])+leb(n//128)
def blob(b):return leb(len(b))+b
def section(index,value):return bytes([index])+blob(value)
def count(stream):
    k=next(stream)
    return k if k<128 else k%128+count(stream)*128
def chunk(stream):return bytes(next(stream) for _ in range(count(stream)))

header=b'\0asm\1\0\0\0'
obj=open('pixel.o','rb').read()
assert obj.startswith(header)
stream=iter(obj[8:])
parts={}
for n in stream:
    body=chunk(stream)
    if n==0:
        assert not chunk(iter(body)).startswith(b'reloc.')
    else:parts[n]=body
assert parts[1]==b'\x01\x60\x01\x7f\x01\x7f' # one int -> int
assert parts[3]==b'\x01\0' # one function
imp=iter(parts[2])
assert count(imp)==1 and chunk(imp)==b'env' and chunk(imp)==b'__linear_memory' and next(imp)==2 and count(imp)==0 and count(imp)<=1 and next(imp,None) is None
exports=b'\2'+blob(b'memory')+b'\2\0'+blob(b'predict')+b'\0\0'
constants=b''.join(k.to_bytes(2,'little')for k in [
    136,904,514,526,390,650,520,522])
with open('m','rb') as f:trained=f.read()
assert len(trained)==898
sections={1:parts[1],3:parts[3],5:b'\1\1\1\1', # fixed single page
          7:exports,10:parts[10],
          11:b'\1\0\x41\x20\x0b'+blob(constants+trained)}
binary=header+b''.join(section(k,v)for k,v in sections.items())
with open('predict.wasm','wb') as f:f.write(binary)
