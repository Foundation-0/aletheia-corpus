p='run_experiments.py'
s=open(p).read().replace("'IIIc_interlayer_only')","'IIIc_interlayer_only','II_exp_internal','II_flow_internal','II_no_hodge_tropical')")
s=s.replace('15,16,19)','15,16,19,20,21,22)').replace('16,18,19)','16,18,19,20,21,22)').replace('11,14,17,19)','11,14,17,19,20)').replace('i in (3,15)','i in (3,15,21)').replace('(3,15,16)','(3,15,16,21,22)').replace('if i!=15:', 'if i not in (15,22):').replace('(2,3,11,12,13,14,15,16)','(2,3,11,12,13,14,15,16,20,21,22)').replace('in (2,11,12,13)','in (2,11,12,13,20)').replace('if i==19','if i in (19,20,21)')
s=s.replace('            if j==7 and i not in (11,13):\n                y += .4*(x-prev)\n                f += 3*m*d\n        t = x+y@o', '''        t = x+y@o
        if i in (2,12,14,20):
            # Discrete damped velocity and a connection Laplacian on the state.
            t += .25*(sign*(sign*x)[:,route].mean(1)-x)
            f += m*d*(len(route)+5)
            ops += m*len(route)
            if j==7:
                t += .4*(x-prev)
                f += 3*m*d''')
s=s.replace('def one_seed(seed):','''def program_only(task,train,test):
    def design(raw):
        _,_,msg,f,o,_ = graphs(raw,task,6)
        return np.column_stack((msg,np.ones(len(raw)))),[f,o]
    x,train_cost = design(train[0])
    a,test_cost = design(test[0])
    coef,fit = fit_head(x,np.zeros((FIT,1)),train[1])
    pred = (a@coef).ravel()>=0
    return dict(train=train_cost,test=test_cost,fit=fit,apply=TEST*(2*len(coef)-1),
                bits=np.packbits(pred).tobytes().hex(),hits=int(np.sum(pred==(test[1]>0))))


def one_seed(seed):''')
s=s.replace('dict(data=sets,labels','dict(data=sets,program=program_only(task,train,test),labels')
s=s.replace('            for i,j in combinations',"""            groups.append([z['rows'][task]['program'] for z in records])
            for i,j in combinations""")
s=s.replace('obj = dict(arms=ARMS','obj = dict(program_index=len(ARMS),arms=ARMS')
open(p,'w').write(s)
