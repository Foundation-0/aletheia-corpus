"""Additional independent English Snowball audit at registration. No model inference."""
from pathlib import Path
import ctypes as c,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bank54 import *
def snowball():
    lib=c.CDLL('libstemmer.so.0')
    lib.sb_stemmer_new.restype=c.c_void_p
    lib.sb_stemmer_stem.restype=c.c_char_p
    lib.sb_stemmer_stem.argtypes=[c.c_void_p,c.c_char_p,c.c_int]
    ptr=lib.sb_stemmer_new(b'english',None)
    def stem(w):return lib.sb_stemmer_stem(ptr,w.encode(),len(w)).decode()
    roots=set(map(stem,held()[0]['cues']))
    vocab={w for p in ['train','validation'] for s in filler(p) for w in words(s)}
    vocab.update(w for p in ['train','validation'] for k,c,f in forms(p) for w in words(f))
    vocab.update(w for p in PROMPTS+Q+QV+sum([octet(i) for i in range(4)],[]) for w in words(p))
    return sorted(w for w in vocab if stem(w) in roots and __import__('diagnostic_filter').permitted(w))
if __name__=='__main__':
    dump('SNOWBALL.json',sorted(sha(w.encode()) for w in snowball()))
