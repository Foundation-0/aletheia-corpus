import runpy
import sys

def main(path):
    ns = runpy.run_path(path)
    pages, releases = ns['pages'], ns['releases']
    def reject(fn,*args):
        try:
            fn(*args)
        except ns['Invalid']:
            return
        raise ValueError('accepted invalid input')
    args = [1,0,0,1,1]
    for i, arg in enumerate(args):
        for bad in (arg-1, True, '0', None):
            fail = args[:]
            fail[i] = bad
            reject(pages,*fail)
    for inp in [([],2), ((),2), ([1],2), ((1,),True), ((1,),2,False),
                ((1,),2,-1), ((1,),1,1), ((True,),2), ((0,),1), ((2,),2,1)]:
        reject(releases,*inp)
    if releases((1,),1)!=(0,) or pages(*args)!=1 or releases((1,1,2,1,1),3,1)!=(0,0,2,3,3):
        raise ValueError('wrong equality case')
    for size in (16,64):
        for n in range(1,225):
            for k in (0,1,3):
                if pages(n,1,k,size,2)!=2*(-(-(n+k)//size)):
                    raise ValueError('page rounding')
    print('guard checks passed')

if __name__=='__main__':
    main(sys.argv[1])
