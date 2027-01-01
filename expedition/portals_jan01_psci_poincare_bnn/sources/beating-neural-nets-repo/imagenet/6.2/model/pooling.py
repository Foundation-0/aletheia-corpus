"""Confidence-weighted and generalized mean pooling of standardized class scores."""
import torch


def combine(scores,weights,rule):
    # V x B x C. A single set of weights is shared by all photographs.
    x=torch.stack(scores)
    w=x.new_tensor(weights)[:,None,None]
    if rule['kind']=='margin':
        peaks=x.topk(5,dim=2).values
        margin=peaks[:,:,:1]-peaks[:,:,1:].mean(2,keepdim=True)
        relative=margin-(w*margin).sum(0)
        w=w*(rule['strength']*relative).clamp(-.8,.8).exp()
        return (w*x).sum(0)/w.sum(0)
    mean=(w*x).sum(0)
    strength=rule['strength']
    return mean+((w*((x-mean)*strength).clamp(-12,12).exp()).sum(0).clamp_min(.00001).log()/strength)
