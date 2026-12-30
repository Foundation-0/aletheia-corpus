"""Run before the first GPU worker. Also replay the entire paired design."""
from pathlib import Path
import gzip
import hashlib
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import prose


class Pairs(unittest.TestCase):
    def test_substring(self):
        text='Briar has Bria as a friend.'
        self.assertEqual(prose.substitute(text,prose.offset_of(text,'Bria'),'Bria','Opal'),
                         'Briar has Opal as a friend.')
        self.assertEqual(prose.offset_of('For Bria, Briar now serves.', 'Bria'),4)
        for wrong in ['Briar','aBria','Bria_','Bria3','Bria Bria']:
            self.assertRaises(ValueError,prose.offset_of,wrong,'Bria')
        self.assertRaises(ValueError,prose.substitute,text,0,'Bria','Opal')
        self.assertRaises(ValueError,prose.substitute,'Bria',0,'Bria','Margo')

    def test_design(self):
        self.assertEqual(len(set(w.lower() for w in prose.TRAIN+prose.TEST)),96)
        prose.check_train(gzip.decompress(Path('train.utf8.gz').read_bytes()))
        p=prose.pool(gzip.decompress(Path('test.utf8.gz').read_bytes()))
        pin=hashlib.sha256()
        for seed in [24017,24043,24089]:
            self.assertEqual(len(list(prose.training_rows(seed))),4096)
            for t,d in [(4096,4000),(8192,8000)]:
                for suite in prose.SUITES:
                    stream=prose.generate(seed,t,d,suite,p)
                    n=0
                    for (a,u),(b,v) in zip(stream,stream):
                        i=u['offset']
                        self.assertNotEqual(a,b)
                        self.assertEqual(b.decode(),prose.substitute(a.decode(),i,u['target'],v['target']))
                        for text,g in [(a,u),(b,v)]:
                            self.assertEqual(prose.offset_of(text.decode(),g['target']),i)
                            pin.update(text)
                        n+=1
                    self.assertEqual(n,128)
        print('7680 prompts',pin.hexdigest())


if __name__=='__main__':
    unittest.main()
