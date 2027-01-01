"""Classical dense image descriptors and Fisher encoding. CUDA uses the current torch stream."""
import ctypes as ct
import os
import numpy as np
import torch
import torch.nn.functional as F

CUDA = r"""
// Half precision storage, float accumulation
typedef unsigned short h;
__device__ h pack(float x){
    h v;
    asm("cvt.rn.f16.f32 %0,%1;":"=h"(v):"f"(x));
    return v;
}
__device__ float unpack(h v){
    float x;
    asm("cvt.f32.f16 %0,%1;":"=f"(x):"h"(v));
    return x;
}
__device__ float sum(float x,int span=32){
    for(int k=span/2;k>0;k/=2) x+=__shfl_xor_sync(0xffffffff,x,k);
    return x;
}

extern "C" __global__ void pixels(const float4 *rgb,float4 *p,int n,int mode){
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i>=n*n) return;
    i+=blockIdx.y*n*n;
    int x=i%n,y=i/n%n;
    float4 c=rgb[i];
    float4 l=rgb[i-(x>0)],r=rgb[i+(x<n-1)],t=rgb[i-n*(y>0)],b=rgb[i+n*(y<n-1)];
    float dx=(r.x-l.x)*.299f+(r.y-l.y)*.587f+(r.z-l.z)*.114f;
    float dy=(b.x-t.x)*.299f+(b.y-t.y)*.587f+(b.z-t.z)*.114f;
    if(mode){
        float m=dx*dx+dy*dy;
        #define TRY(ch) {float a=r.ch-l.ch,d=b.ch-t.ch,mm=a*a+d*d; if(mm>m){dx=a;dy=d;m=mm;}}
        TRY(x) TRY(y) TRY(z)
    }
    float angle=atan2f(dy,dx)*1.27323954f;
    float mag=sqrtf(dx*dx+dy*dy);
    float lum=(c.x+2*c.y+c.z)*.25f;
    float u=(c.x-c.y)*.7071f, v=(.5f*(c.x+c.y)-c.z)*.8165f;
    p[i]=make_float4(angle<0?angle+8:angle,mag,lum,__int_as_float(int(pack(u))|((unsigned)pack(v)<<16)));
}

extern "C" __global__ void cells(const float4 *p, float4 *out, int n,int g,int step){
    int i=(blockIdx.x*blockDim.x+threadIdx.x)/32;
    if(i>=g*g) return;
    int lane=threadIdx.x%32;
    int x=i%g*step+lane%8-2,y=i/g*step+lane/8-2;
    float m[14]={};
    #pragma unroll
    for(int j=0;j<8;j+=4){
        float4 q=p[blockIdx.y*n*n+max(0,min(n-1,y+j))*n+max(0,min(n-1,x))];
        float w=(4-fabsf(float(lane%8)-3.5f))*(4-fabsf(float(lane/8+j)-3.5f))*(1.f/256);
        #pragma unroll
        for(int k=0;k<8;k++){
            float d=fabsf(q.x-k);
            m[k]+=q.y*w*fmaxf(0.f,1.f-fminf(d,8.f-d));
        }
        float a=q.z,b=unpack(h(__float_as_int(q.w))),c=unpack(h(__float_as_int(q.w)>>16));
        m[8]+=a*w;m[9]+=b*w;m[10]+=c*w;
        m[11]+=a*a*w;m[12]+=b*b*w;m[13]+=c*c*w;
    }
    #pragma unroll
    for(int k=0;k<14;k++) m[k]=sum(m[k]);
    if(!lane){
        float4 *d=out+4*(blockIdx.y*g*g+i);
        d[0]=make_float4(m[0],m[1],m[2],m[3]);
        d[1]=make_float4(m[4],m[5],m[6],m[7]);
        d[2]=make_float4(m[8],m[9],m[10],0);
        d[3]=make_float4(sqrtf(fmaxf(0,m[11]-m[8]*m[8])),sqrtf(fmaxf(0,m[12]-m[9]*m[9])),sqrtf(fmaxf(0,m[13]-m[10]*m[10])),0);
    }
}

extern "C" __global__ void patches(const float4 *cells,h *s,h *c,h *loc,int n,int g,int step,int offset,int total){
    int a=(blockIdx.x*blockDim.x+threadIdx.x)/16,lane=threadIdx.x%16;
    int gap=4/step,d=g-3*gap;
    bool valid=a<d*d;
    int u=valid?a%d:0,v=valid?a/d:0;
    auto p=cells+4*((blockIdx.y*g+v+(lane/4)*gap)*g+u+(lane%4)*gap);
    float4 a0=p[0],a1=p[1],a2=p[2],a3=p[3];
    float x[8]={a0.x,a0.y,a0.z,a0.w,a1.x,a1.y,a1.z,a1.w};
    float l2=0.f;
    #pragma unroll
    for(int j=0;j<8;j++) l2+=x[j]*x[j];
    l2=sqrtf(sum(l2,16));
    float clip=.22f*l2;
    float l1=0.f;
    #pragma unroll
    for(int j=0;j<8;j++){x[j]=fminf(x[j],clip);l1+=x[j];}
    float norm=rsqrtf(1.f+sum(l1,16));
    if(!valid)return;
    int row=blockIdx.y*total+offset+a;
    h r[8];
    #pragma unroll
    for(int j=0;j<8;j++) r[j]=pack(sqrtf(x[j])*norm);
    reinterpret_cast<int4*>(s)[row*16+lane]=*reinterpret_cast<int4*>(r);
    c+=row*96+lane;
    c[0]=pack(a2.x); c[16]=pack(a2.y); c[32]=pack(a2.z);
    c[48]=pack(a3.x); c[64]=pack(a3.y); c[80]=pack(a3.z);
    if(lane==0){
        float xx=(u*step+8.f)/n-.5f, yy=(v*step+8.f)/n-.5f;
        loc+=row*8;
        loc[0]=pack(xx);loc[1]=pack(yy);loc[2]=pack(log2f(n/128.f));
        loc[3]=pack(logf(1+l2));loc[4]=pack(sqrtf(xx*xx+yy*yy));
        loc[5]=pack(float(n));loc[6]=pack(1);loc[7]=pack(0);
    }
}
"""

class Kernels:
    def __init__(self):
        torch.empty(1,device="cuda")
        self.cuda = ct.CDLL('libcuda.so.1')
        ver = torch.version.cuda.split('.')[0]
        import glob,sys
        lib="libnvrtc.so."+ver
        libs=glob.glob(os.path.dirname(torch.__file__)+"/lib/"+lib)+glob.glob("/usr/local/cuda/lib64/"+lib)+[x for p in sys.path for x in glob.glob(p+"/nvidia/*/lib*/"+lib)]
        nv = ct.CDLL(libs[0] if libs else lib)
        prog = ct.c_void_p()
        def ok(v):
            if v: raise RuntimeError('CUDA error %s' % v)
        ok(nv.nvrtcCreateProgram(ct.byref(prog),CUDA.encode(),b'dense.cu',0,None,None))
        arch = '%d%d' % torch.cuda.get_device_capability()
        opts = (ct.c_char_p*2)(b'--use_fast_math',b'--gpu-architecture=sm_'+arch.encode())
        if nv.nvrtcCompileProgram(prog,2,opts):
            size=ct.c_size_t()
            nv.nvrtcGetProgramLogSize(prog,ct.byref(size))
            msg=ct.create_string_buffer(size.value)
            nv.nvrtcGetProgramLog(prog,msg)
            raise ValueError(msg.value)
        size=ct.c_size_t()
        ok(nv.nvrtcGetCUBINSize(prog,ct.byref(size)))
        data=ct.create_string_buffer(size.value)
        ok(nv.nvrtcGetCUBIN(prog,data))
        ok(nv.nvrtcDestroyProgram(ct.byref(prog)))
        self.module=ct.c_void_p()
        ok(self.cuda.cuModuleLoadData(ct.byref(self.module),data))
        self.funs={}
        self.ok=ok

    def call(self,name,count,batch,*args,block=256):
        if name not in self.funs:
            f=ct.c_void_p()
            self.ok(self.cuda.cuModuleGetFunction(ct.byref(f),self.module,name.encode()))
            self.funs[name]=f
        vals=[ct.c_void_p(a.data_ptr()) if torch.is_tensor(a) else ct.c_float(a) if isinstance(a,float) else ct.c_int(a) for a in args]
        ptr=(ct.c_void_p*len(args))(*(ct.addressof(a) for a in vals))
        self.ok(self.cuda.cuLaunchKernel(self.funs[name],(count+block-1)//block,batch,1,block,1,1,0,ct.c_void_p(torch.cuda.current_stream().cuda_stream),ptr,None))

def dense(k,rgb,scales,mode=1,fine=0):
    b=rgb.shape[0]
    im=F.pad(rgb.float(),(0,1)).permute(0,3,1,2)
    spec=[]
    total=0
    for n in scales:
        step=2 if n<=fine else 4
        g=(n-4)//step+1
        d=g-12//step
        spec.append((n,g,step,total))
        total+=d*d
    total=(total+15)//16*16
    s,c,l=(torch.zeros((b,total,d),device=rgb.device,dtype=torch.float16) for d in (128,96,8))
    ims={im.size(2):im}
    for n,g,step,offset in spec:
        if n not in ims:
            ims[n]=F.interpolate(ims.get(n*2,im),size=(n,n),mode='bilinear',align_corners=False)
        pic=ims[n].permute(0,2,3,1).contiguous()
        p=torch.empty_like(pic)
        cells=torch.empty((b,g,g,16),device=rgb.device)
        k.call('pixels',n*n,b,pic,p,n,mode)
        k.call('cells',g*g*32,b,p,cells,n,g,step)
        k.call('patches',(g-12//step)**2*16,b,cells,s,c,l,n,g,step,offset,total)
    return s,c,l

# Per-level area correction and posterior rescaling
CUDA+=r"""
extern "C" __global__ void resp(const h* q,h* r,const float* bias,const float* wt,int k,float temp){
    int i=blockIdx.x*blockDim.x/32+threadIdx.x/32, lane=threadIdx.x%32;
    int base=i*k+lane;
    float v[32],mx=-1e30f;
    #pragma unroll 4
    for(int j=0;j<k/32;j++){
        float t=(unpack(q[base+32*j])+bias[lane+32*j])*temp;
        v[j]=t;mx=fmaxf(mx,t);
    }
    for(int s=16;s>0;s/=2) mx=fmaxf(mx,__shfl_xor_sync(0xffffffff,mx,s));
    float tot=0.f;
    #pragma unroll 4
    for(int j=0;j<k/32;j++){
        float a=__expf(v[j]-mx);tot+=a;v[j]=a;
    }
    float f=wt[i]/sum(tot);
    #pragma unroll 4
    for(int j=0;j<k/32;j++) r[base+32*j]=pack(v[j]*f);
}
"""
DEFAULT=(384,304,240,192,152,120,96,76,60,48,36,28,24)
def pcs(parts,par):
    s,c,l=parts
    ls=l.float()
    if 'P' in par:
        a=s@par['P']
        if 'Q' in par:
            a.add_(c@par['Q'])
    else:
        a=c@par['Q']
    return (a.float()+par['off']+ls@par['L']).clamp_(-7,7)

def transform(mu,var,prior,fac):
    inv=fac/var
    M=torch.cat([mu*inv,-.5*inv],dim=1).T.contiguous()
    b=prior.log()-.5*((mu**2*inv)+var.log()*fac).sum(1)
    return M,b

def moments(k,x,wt,par,temp=1.):
    # Each row contains the first and second raw moments followed by mass.
    b,n,d=x.shape
    m=par['M'].size(1)
    assert m%32==0 and m<=1024 and n%16==0
    z=torch.cat((x,x.square()),-1).half()
    q=z@par['M']
    r=torch.empty_like(q)
    k.call('resp',n*b*32,1,q,r,par['bias'],wt,m,float(1/temp),block=128)
    del q
    t=torch.bmm(r.transpose(1,2),z,out_dtype=torch.float32)
    cnt=r.sum(1,dtype=torch.float32).unsqueeze(2)
    return torch.cat((t,cnt),2)

def fisher(stats,par):
    u,v,cnt=stats.split([par['mu'].shape[1]]*2+[1],-1)
    m=par['mu']
    iv=par['iv']
    u=u-m*cnt
    v=v-m*(2*u+m*cnt)
    return torch.cat((u*iv,(v*iv.square()-cnt)*.70710678),dim=-1)*par['ip']

def encode(k,parts,par,temp=1.,power=1.5,fine=128,center=0.,contrast=0.):
    x=pcs(parts,par)
    l=parts[2]
    n=l[:,:,5].float()
    wt=(192/n.clamp(min=20)).pow_(power)*l[:,:,6].float()
    wt=torch.where(n<=fine,wt*.25,wt)
    if center: wt*=torch.exp(-center*l[:,:,4].float().square())
    if contrast: wt*=torch.exp(contrast*(l[:,:,3].float()-4.))
    return fisher(moments(k,x,wt.contiguous(),par,temp),par)

def norm(f,p=.5,intra=0.):
    t=f.sign()*f.abs().clamp_(min=1.e-12).pow_(p)
    if intra:
        t=t*t.square().sum(-1,True).clamp_(min=.01).pow_(-.5*intra)
    return F.normalize(t.flatten(1),dim=-1)

def combine(k,imgs,params,scales=DEFAULT,fine=128,mode=1,flip=True):
    if flip:
        imgs=torch.cat([imgs,imgs.flip(2)])
    parts=dense(k,imgs,scales,mode,fine)
    out=[]
    for v,kw,p,h in params:
        z=norm(encode(k,parts,v,fine=fine,**kw),p,h)
        if flip:
            a,b=z.chunk(2)
            z=F.normalize(a+b,dim=-1)
        out.append(z)
    return torch.cat(out,dim=-1)/len(out)**.5

# Two complementary gradient conventions. Both use position, contrast, and color.
PARAMS = [
    (1,dict(temp=1.9,power=.72,center=4.5),.62,.85),
    (0,dict(temp=1.9,power=.88,center=6.),.63,.86)
]
def features(k,images,vocab):
    return torch.cat([combine(k,images,[(par,kw,p,h)],mode=mode)
                      for (mode,kw,p,h),par in zip(PARAMS,vocab)],1)*.7071067811865475

def vocabulary(z):
    return [{key[2:]:torch.as_tensor(z[key],device='cuda') for key in z if key.startswith(str(i)+'_')} for i in range(2)]

CUDA+=r"""
extern "C" __global__ void classify(const float *x,const unsigned char *q,
                                     const float *table,const float *scale,float *out,int d){
    int j=blockIdx.x, lane=threadIdx.x;
    q+=j*(d/8)*3;
    float v=0.f;
    for(int i=lane;i<d/8;i+=256){
        unsigned u=q[i*3]|(q[i*3+1]<<8)|(q[i*3+2]<<16);
        #pragma unroll
        for(int k=0;k<8;k++)
            v+=table[(u>>(k*3))&7]*x[i*8+k];
    }
    __shared__ float part[8];
    v=sum(v);
    if(lane%32==0)part[lane/32]=v;
    __syncthreads();
    if(lane<32){
        float r=sum(lane<8?part[lane]:0.f);
        if(!lane)out[j]=r*scale[j];
    }
}
"""

CUDA+=r"""
typedef unsigned char byte;
__device__ int as_int(float a){return __float2int_rn(a);}
__device__ int refl(int x){return x<0?-x:x>=384?766-x:x;}

extern "C" __global__ void scaleview(const byte *source,byte *dest,int H,int W,
                                      int a,int b,int h,int w,float gamma){
    int i=blockIdx.x*blockDim.x+threadIdx.x;
    int x=i%384,y=i/384;
    float dx=w/384.f,dy=h/384.f;
    source+=((long long)a*W+b)*3;
    float v[3]={};
    if(h>384 && w>384){
        float X=x*dx,Y=y*dy,R=(x+1)*dx,B=(y+1)*dy;
        for(int j=int(Y);j<min(h,int(ceilf(B)));j++){
            float wy=(fminf(j+1.f,B)-fmaxf(float(j),Y))/dy;
            for(int l=int(X);l<min(w,int(ceilf(R)));l++){
                float f=wy*(fminf(l+1.f,R)-fmaxf(float(l),X))/dx;
                const byte* u=source+((long long)j*W+l)*3;
                #pragma unroll
                for(int k=0;k<3;k++)v[k]+=u[k]*f;
            }
        }
    }else{
        float X=fminf(float(w-1),fmaxf(0.f,(x+.5f)*dx-.5f));
        float Y=fminf(float(h-1),fmaxf(0.f,(y+.5f)*dy-.5f));
        int l=int(X),j=int(Y);
        float fx=X-l,fy=Y-j;
        const byte* u=source+((long long)j*W+l)*3;
        int right=l<w-1?3:0, down=j<h-1?W*3:0;
        #pragma unroll
        for(int k=0;k<3;k++){
            float aa=u[k]+fx*(u[k+right]-u[k]);
            float bb=u[k+down]+fx*(u[k+down+right]-u[k+down]);
            v[k]=aa+fy*(bb-aa);
        }
    }
    #pragma unroll
    for(int k=0;k<3;k++){
        int z=min(255,max(0,as_int(v[k])));
        dest[3*i+k]=gamma==1.f ? z : as_int(255.f*powf(z/255.f,gamma));
    }
}
__device__ void cubic(float t,float *f){
    const float a=-.75f;
    float s=1.f-t;
    f[0]=a*t*s*s;
    f[1]=((a+2.f)*t-(a+3.f))*t*t+1.f;
    f[2]=((a+2.f)*s-(a+3.f))*s*s+1.f;
    f[3]=a*t*t*s;
}
extern "C" __global__ void tilt(const byte *img,byte *out,float c,float s){
    int i=blockIdx.x*blockDim.x+threadIdx.x,x=i%384,y=i/384;
    if(blockIdx.y)s=-s;
    // Inverse mapping, 5 fractional bits per axis. Reflect at frame edges.
    int xp=(as_int(1024.f*c*x)+as_int(1024.f*((1-c+s)*191.5f-s*y))+16)>>5;
    int yp=(as_int(1024.f*s*x)+as_int(1024.f*((1-c-s)*191.5f+c*y))+16)>>5;
    float u[4],v[4],r[3]={};
    cubic((xp&31)/32.f,u);
    cubic((yp&31)/32.f,v);
    #pragma unroll
    for(int j=0;j<4;j++){
        int row=refl((yp>>5)+j-1)*384;
        #pragma unroll
        for(int l=0;l<4;l++){
            int p=(row+refl((xp>>5)+l-1))*3;
            #pragma unroll
            for(int k=0;k<3;k++)r[k]+=u[l]*v[j]*img[p+k];
        }
    }
    #pragma unroll
    for(int k=0;k<3;k++)out[(blockIdx.y*384*384+i)*3+k]=min(255,max(0,as_int(r[k])));
}
"""

def device_views(kernels,rgb):
    import math
    im=torch.as_tensor(np.array(rgb,dtype=np.uint8,order='C',copy=True),device='cuda')
    h,w=rgb.shape[:2]
    m=min(h,w)
    views=im.new_empty(10,384,384,3)
    tmp=im.new_empty(384,384,3)
    n=384*384
    kernels.call('scaleview',n,1,im,views[0],h,w,0,0,h,w,1.)
    kernels.call('scaleview',n,1,im,views[1],h,w,(h-m)//2,(w-m)//2,m,m,1.)
    for j,(frac,shape,gamma,theta) in enumerate(((.94,.75,.9,6.),(.955,.08,1.,3.5),(.975,.88,.78,10.))):
        a=int((h-((1-shape)*m+shape*h)*frac)/2)
        b=int((w-((1-shape)*m+shape*w)*frac)/2)
        kernels.call('scaleview',n,1,im,tmp,h,w,a,b,h-2*a,w-2*b,gamma)
        radians=math.radians(theta)
        kernels.call('tilt',n,2,tmp,views[2+2*j:],math.cos(radians),math.sin(radians))
    # Two further unrotated views for crop and contrast variation.
    a=int((h-(.55*m+.45*h)*.915)/2)
    b=int((w-(.55*m+.45*w)*.915)/2)
    kernels.call('scaleview',n,1,im,views[8],h,w,a,b,h-2*a,w-2*b,.83)
    kernels.call('scaleview',n,1,im,views[9],h,w,0,0,h,w,.68)
    return views

def summarize(z):
    return F.normalize(z.mean(dim=-2),dim=-1)

def load(directory):
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    kernels=Kernels()
    with np.load(os.path.join(directory,'words.npz'),allow_pickle=False) as f:
        vocab=vocabulary(f)
    with np.load(os.path.join(directory,'linear.npz'),allow_pickle=False) as f:
        weights={name:torch.as_tensor(a,device='cuda') for name,a in f.items()}
    q=weights['q']
    table=weights['table']
    col=weights['col']
    row=weights['row']
    mean=weights['mean']
    d=len(row)
    assert q.shape==(1000,d//8,3) and q.dtype==torch.uint8 and table.shape==(8,)
    assert all(v.is_contiguous() for v in weights.values())
    @torch.no_grad()
    def predict(rgb):
        z=summarize(features(kernels,device_views(kernels,rgb),vocab))
        a=(z-mean)*row
        out=torch.empty(1000,device='cuda')
        kernels.call('classify',256000,1,a,q,table,col,out,d)
        return out.topk(5).indices.tolist()
    # Tables in device memory, plus a conservative allowance for scalar configuration.
    predict.resident_bytes=65536+sum(a.numel()*a.element_size()
                         for group in [*vocab,weights] for a in group.values())
    return predict
