from common import *
import quantize as q

def run(s,arm):
    lut=q.levels('lut')
    w=torch.randn(256,4096,device='cuda').bfloat16().float()/50
    h=q.had()
    d=q.signvec(w.size(1),20261227)
    z=q.rotate(w*d,h)
    data,sc=q.pack(z,lut,3)
    print('sample pack',q.validate_pack(z,data,sc,lut,3))
    y=rt.expand(data,sc,d,lut,torch.bfloat16)
    check(torch.equal(y,rt.expand(data,sc,d,lut,torch.bfloat16,False)),'reference expansion')
    x=torch.randn(1,1,4096,device='cuda',dtype=torch.bfloat16)
    m=rt.PackedLinear(data,sc,d,lut,x.dtype)
    a=m(x)
    b=F.linear(x.float(),rt.expand(data,sc,d,lut,torch.float32))
    print('fused max abs error vs FP32',float((a-b).abs().max()))
    check(torch.allclose(a.float(),b,atol=.02,rtol=.01),'fused projection')
    model=rt.architecture(SRC,'cuda')
    tok=model._get_decision_tokenizer()
    batch=next(iter(model.prepare_decisions({'state':'The service is down.','questions':{'urgent':{'type':'noul','instructions':'Is the service accessible?'}}},tokenizer=tok)))
    print(batch.questions,batch.model_inputs.keys(),batch.model_inputs['input_ids'].shape)
    print(model.decode_decision([torch.tensor([0.,1.])],batch.questions))
    from evaluate import top
    test=torch.randint(0,10,(8,131072),dtype=torch.int32,device='cuda').bfloat16()
    expected=torch.argsort(test,dim=1,descending=True,stable=True)[:,:5].sort(1).values
    check(torch.equal(top(test),expected),'tie order')
    from protocol import set_causal
    model.model.layers=model.model.layers[:1]
    model.model.config.num_hidden_layers=1
    model.config.num_hidden_layers=1
    layer=model.model.layers[0]
    layer.load_state_dict({k:(torch.ones(p.shape,device='cuda',dtype=torch.bfloat16) if p.ndim==1 else torch.randn(p.shape,device='cuda',dtype=torch.bfloat16)*0.01) for k,p in layer.state_dict().items()},assign=True)
    model.model.norm.weight=torch.nn.Parameter(torch.ones(4096,dtype=torch.bfloat16,device='cuda'))
    x=torch.randn(2,512,4096,device='cuda',dtype=torch.bfloat16)
    x[0,:256]=x[1,:256]
    pos=torch.arange(512,device='cuda')[None]
    for flag in [False,True]:
        set_causal(model,flag)
        v=model.model(inputs_embeds=x,use_cache=False).last_hidden_state
        check(torch.equal(v[0,:256],v[1,:256])==flag,'causality')
        rope=model.model.rotary_emb(x,pos)
        direct=model.model.norm(layer(x,position_ids=pos,position_embeddings=rope,attention_mask=None,use_cache=False))
        check(torch.equal(v,direct),'block replay')
    out=model.model(inputs_embeds=x,use_cache=True)
    step=model.model(inputs_embeds=x[:,:1],cache=out.cache,use_cache=True)
    print('cache length',step.cache.get_seq_length())
    check(step.cache.get_seq_length()==513,'cache length')
    t=time.monotonic()
    a=torch.randn(14336,4096,device='cuda')
    e=torch.linalg.eigvalsh(a.T@a)
    print('eigen seconds',time.monotonic()-t,float(e.max()))
