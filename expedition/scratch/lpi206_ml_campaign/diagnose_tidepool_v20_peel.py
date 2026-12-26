#!/usr/bin/env python3
"""Read-only LPI-239 forensic verifier. Standard library and frozen C++ inference.

Only a temporary directory receives the compiled diagnostic. No model updates.
Override dataset and source directories with --data and --source.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction

CPP = r"""
#include "experiment.hpp"
using namespace tp;
using Row = std::map<std::string,double>;

Split load(const std::string& path, const std::string& split) {
  Split s;
  s.bytes=read_file(path+"/code_"+split+".bin");
  auto w=read_file(path+"/code_"+split+".windows.u64le");
  for(size_t i=0;i<w.size();i+=8)s.windows.push_back(le(w,i,8));
  auto v=read_file(path+"/vis2d_"+split+".f32");
  s.visual.resize(v.size()/4);
  std::memcpy(s.visual.data(),v.data(),v.size());
  return s;
}
void emit(const std::string& name,const std::vector<Row>& rows) {
  Row sum;
  for(const auto& r:rows)for(auto [k,v]:r)sum[k]+=v;
  for(auto [k,v]:sum)std::cout<<name<<"."<<k<<" "<<v/rows.size()<<"\n";
}
double nll(const double* l,int y) {
  double p[256];softmax_256(l,p);return -std::log2(p[y]);
}
double kl(const double* a,const double* b,double temp) {
  double l[256],m[256],p[256],q[256],v=0;
  for(int i=0;i<256;++i){l[i]=temp*a[i];m[i]=temp*b[i];}
  softmax_256(l,p);softmax_256(m,q);
  for(int i=0;i<256;++i)v+=p[i]*std::log(p[i]/q[i]);
  return v;
}
int main(int argc,char** argv) {
  if(argc!=3)return 2;
  std::cout<<std::setprecision(17);
  omp_set_dynamic(0);omp_set_num_threads(4);
  std::fesetround(FE_TONEAREST);
  _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_OFF);
  _MM_SET_DENORMALS_ZERO_MODE(_MM_DENORMALS_ZERO_OFF);
  g_use_simd=true;
  variant.rank=variant.fast=variant.bent=variant.supervise=variant.anchor=variant.cert=true;
  variant.cosine=false;
  auto train=load(argv[1],"train"),val=load(argv[1],"val");
  Options o;o.out=std::string(argv[2])+"/P4";o.seed=23901;o.checkpoint="wall";
  auto raw=read_model(o,Arm::tidepool,"wall");
  o.precision="w4";auto quant=precision_model(o,Arm::tidepool);
  double bias[256]{},proj[256]{},mean=0;
  uint64_t counts[256]{},bigram[256][256]{},context[256]{};
  for(auto w:train.windows)for(int j=0;j<64;++j){
    unsigned char b=train.bytes[w+j];++counts[b];
    if(j){unsigned char a=train.bytes[w+j-1];++bigram[a][b];++context[a];}
  }
  for(int i=0;i<256;++i){bias[i]=std::log((counts[i]+1.)/(262144+256));mean+=bias[i]/256;}
  for(double& u:bias)u-=mean;
  double code[64]{};
  for(int c=0;c<64;++c)for(int b=0;b<256;++b)code[c]+=character(b,c)*bias[b]/32.;
  for(int b=0;b<256;++b)for(int c=0;c<64;++c)proj[b]+=character(b,c)*code[c]/8.;
  double norm_b=0,norm_res=0;
  for(int b=0;b<256;++b){norm_b+=bias[b]*bias[b];norm_res+=std::pow(bias[b]-proj[b],2);}
  std::cout<<"frame.prior_offspan_fraction "<<norm_res/norm_b<<"\n";
  std::vector<Row> rows(128);
  #pragma omp parallel for schedule(static)
  for(int i=0;i<128;++i){
    auto t=std::make_unique<Tape<float>>();
    auto e=text_example(val,i,23901,1000000+i);hide(e,8,true);
    auto parallel=inference(raw,e,*t);
    auto& row=rows[i];
    for(int j=56;j<64;++j){
      const int y=e.bytes[j],prev=e.bytes[j-1];
      e.ordinal=1000000+1024*(j-56)+i;
      auto z=inference(raw,e,*t);
      auto q=inference(quant,e,*t);
      double l[256],m[256],p[256],tmp[256],other[256];
      logits_at(raw,z.data()+64*j,l);logits_at(quant,q.data()+64*j,m);
      row["bpb"]+=nll(l,y)/8;
      row["w4_bpb"]+=nll(m,y)/8;
      row["kl"]+=kl(l,m,1)/8;
      row["kl_gain75"]+=kl(l,m,.75)/8;
      row["kl_gain80"]+=kl(l,m,.8)/8;
      row["kl_gain75_bias"]+=([&](){
        for(int b=0;b<256;++b){tmp[b]=.75*l[b]+bias[b];other[b]=.75*m[b]+bias[b];}
        return kl(tmp,other,1);
      })()/8;
      row["gain75_bias_bpb"]+=nll(tmp,y)/8;
      for(int b=0;b<256;++b)tmp[b]=.75*l[b];
      row["gain75_only_bpb"]+=nll(tmp,y)/8;
      for(int b=0;b<256;++b)tmp[b]=l[b]+bias[b];
      row["full_bias_bpb"]+=nll(tmp,y)/8;
      for(int b=0;b<256;++b)tmp[b]=l[b]+proj[b];
      row["projected_bias_bpb"]+=nll(tmp,y)/8;
      for(int b=0;b<256;++b)tmp[b]=l[b]+bias[b]-proj[b];
      row["offspan_bias_bpb"]+=nll(tmp,y)/8;
      double unigram=(counts[y]+1.)/(262144+256);
      row["bigram_bpb"]-=std::log2((bigram[prev][y]+16*unigram)/(context[prev]+16.))/8;
      row["unigram_bpb"]-=std::log2(unigram)/8;
      // Conditional prior correction, trained exclusively on selected train windows.
      for(int b=0;b<256;++b){
        double u=(counts[b]+1.)/(262144+256);
        double cond=(bigram[prev][b]+16*u)/(context[prev]+16.);
        tmp[b]=l[b]+std::log(cond/u);
      }
      row["bigram_ratio_bpb"]+=nll(tmp,y)/8;
      softmax_256(tmp,p);
      row["bigram_ratio_accuracy"]+=(std::max_element(p,p+256)-p==y)/8.;
      logits_at(raw,parallel.data()+64*j,tmp);
      row["parallel_bpb"]+=nll(tmp,y)/8;
      softmax_256(l,p);double mixture=p[y],mean_ce=nll(l,y);
      for(int draw=1;draw<=3;++draw){
        auto alt=e;alt.ordinal+=10000000ULL*draw;
        auto az=inference(raw,alt,*t);logits_at(raw,az.data()+64*j,tmp);softmax_256(tmp,p);
        mixture+=p[y];mean_ce-=std::log2(p[y]);
        if(draw==1)row["alternate_noise_bpb"]-=std::log2(p[y])/8;
      }
      row["noise_mean_bpb"]+=mean_ce/32;
      row["noise_mixture_bpb"]-=std::log2(mixture/4)/8;
      Field<float> init;initial(e,init);
      for(int pos=0;pos<64;++pos)if(!e.obs[pos]){
        std::fill_n(init.data()+64*pos,64,0.f);init[64*pos+63]=1.f;
      }
      tide_forward(raw,e,t->tide,6,false,&init);
      logits_at(raw,t->tide.z[6].data()+64*j,tmp);
      row["constant_mask_bpb"]+=nll(tmp,y)/8;
      e.obs[j]=true;
    }
  }
  emit("text",rows);

  // Every prefix comes from one full-depth evaluation. Certificates use the
  // original pair bounds and tail recomputed from that exact prefix.
  std::vector<Row> exits(1024);
  Corpus corpus;corpus.val=val;
  #pragma omp parallel for schedule(static)
  for(int i=0;i<1024;++i){
    auto t=std::make_unique<TideTape<float>>();
    auto e=replay_example(corpus,23901,i/512,i%512);
    tide_forward(raw,e,*t);
    int n=std::count(e.obs.begin(),e.obs.end(),false);
    auto& row=exits[i];
    for(int depth=2;depth<=6;++depth){
      bool all=true,all_endpoint=true;double ce=0,acc=0,maxr=0,flips=0,violations=0;
      for(int j=0;j<64;++j)if(!e.obs[j]){
        double l[256],dist=0,tail=0,step=upper(t->delta[depth-1][j]*(1+0x1p-40));
        for(int k=depth;k<6;++k){step=upper(upper(t->Q[j]*step)+EPS_FP);tail=upper(tail+step);}
        maxr=std::max(maxr,tail);
        logits_at(raw,t->z[depth].data()+64*j,l);
        int winner=int(std::max_element(l,l+256)-l);
        bool certified=certify(l,winner,tail,16);all &= certified;
        for(int c=0;c<64;++c)dist+=std::pow(double(t->z[depth][64*j+c])-t->z[6][64*j+c],2);
        // Endpoint radius is a hindsight oracle, not a deployable bound.
        all_endpoint &= certify(l,winner,std::sqrt(dist),16);
        violations+=std::sqrt(dist)>tail;
        flips+=certified&&winner!=predict(raw,t->z[6].data()+64*j);
        ce+=nll(l,e.bytes[j]);acc+=winner==e.bytes[j];
      }
      auto k=std::to_string(depth);
      row["cert"+k]=all;
      row["endpoint_cert"+k]=all_endpoint;
      row["ce"+k]=ce/n;row["acc"+k]=acc/n;row["latch"+k]=maxr<=.32;
      row["violations"+k]=violations;row["cert_flips"+k]=flips;
    }
  }
  emit("easy",std::vector<Row>(exits.begin(),exits.begin()+512));
  emit("hard",std::vector<Row>(exits.begin()+512,exits.end()));

  for(bool central:{false,true})for(bool training:{false,true}){
    if(training&&central)continue;
    const auto& split=training?train:val;
    std::vector<Row> pixels(256);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<256;++i){
      auto t=std::make_unique<Tape<float>>();
      auto e=visual_example(split,i,23901,5000000+i);hide(e,16,false);
      if(central){e.obs.fill(true);for(int j=0;j<64;++j)if(j/8>=2&&j/8<=5&&j%8>=2&&j%8<=5)e.obs[j]=false;}
      auto z=inference(raw,e,*t);auto& r=pixels[i];
      for(int j=0;j<64;++j)if(!e.obs[j]){
        double n=nearest_pixel(e,j),y=e.pixels[j];
        double v[64];std::copy_n(z.data()+64*j,64,v);bool flag;double circle=decode_circle(v,&flag);
        double delta=circle-n,err=n-y;
        bool flag2;
        r["mse"]+=std::pow(residual_pixel(z.data()+64*j,n,flag2)-y,2)/16;
        r["nearest"]+=err*err/16;
        r["A"]+=err*delta/16;r["B"]+=delta*delta/16;
        r["bounded_oracle"]+=std::pow(std::clamp(y,.875*n-.125,.875*n+.125)-y,2)/16;
        int best=100,count=0;double total=0,weighted=0,weights=0;
        for(int k=0;k<64;++k)if(e.obs[k]){
          int d=std::abs(j/8-k/8)+std::abs(j%8-k%8);
          if(d<best){best=d;total=0;count=0;}
          if(d==best){total+=e.pixels[k];++count;}
          double w=1./(d*d*d*d);weighted+=w*e.pixels[k];weights+=w;
        }
        r["mean_ties"]+=std::pow(total/count-y,2)/16;
        r["idw4"]+=std::pow(weighted/weights-y,2)/16;
      }
    }
    emit(training?"visual_train":central?"visual_central":"visual_random",pixels);
  }
}
"""

def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def close(left, right, tolerance=1e-7):
    need(math.isclose(left, right, rel_tol=tolerance, abs_tol=tolerance),
         f"numerical mismatch: {left:.17g} != {right:.17g}")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_metrics(arm, key):
    return next(float(r["metrics"][key]) for r in arm["runs"] if key in r["metrics"])


def raw(arm):
    return next(r["metrics"] for r in arm["runs"] if "panel5/random/mse" in r["metrics"])


def verify_ledger(receipt, source, stage, data):
    arms = receipt["arms"]
    expected={"P0","Fast","P1","P3_fixed","P3_gain","P4","AR","MDLM"}
    expected.update(f"P2_{lr}_{beta}_{loss}" for lr in (1,2) for beta in (95,99)
                    for loss in ("cos","only"))
    need(set(arms)==expected, "arm identities")
    need(receipt["seed"] == 23901 and receipt["common_updates"] == 1316, "pilot identity")
    for file, sha in receipt["file_hashes"].items():
        path = Path(file)
        if "tidepool" in path.parts and path.name != "tidepool":
            rel = Path(*path.parts[path.parts.index("tidepool")+1:])
            need(digest(source / rel) == sha, f"source hash: {rel}")
    need(digest(source / "tidepool") == receipt["binary_sha256"], "binary hash")
    manifest = json.loads((data / "MANIFEST.json").read_text())
    need(digest(data / "MANIFEST.json") == receipt["manifest"], "manifest hash")
    for file, meta in manifest["files"].items():
        need(digest(data / file) == meta["sha256"], f"data hash: {file}")
    print("arm updates BPB KL random_MSE min_erank min_PR early_cert input_per_s")
    for label, arm in sorted(arms.items()):
        need(arm["status"] == "DIAGNOSTIC" and all(c["pass"] for c in arm["checks"]), label)
        for file, sha in arm["artifacts"].items():
            path = Path(file)
            relative = Path(*path.parts[path.parts.index("stage3b_v20_pilot")+1:])
            need(digest(stage / relative) == sha, f"artifact hash: {label}/{path.name}")
        r = raw(arm)
        ranks = [float(v) for k,v in r.items() if k.endswith("/erank")]
        prs = [float(v) for k,v in r.items() if k.endswith("/pr")]
        early = next((x["metrics"]["panel4/certified_early"] for x in arm["runs"]
                      if "panel4/certified_early" in x["metrics"]), "NA")
        print(label, arm["runs"][0]["update"], r["panel1/bpb"],
              run_metrics(arm,"panel1/w4_kl"), r["panel5/random/mse"],
              min(ranks), min(prs), early, run_metrics(arm,"sites_per_second"))
    for gate, clauses in receipt["pilot_clauses"].items():
        for c in clauses:
            a,b=c["lhs"],c["rhs"]
            computed={"<=":a<=b,">=":a>=b,"<":a<b,">":a>b,"=":a==b,"==":a==b}[c["op"]]
            need(computed == c["passed"], f"{gate}/{c['name']}")
        need(("PASS" if all(c["passed"] for c in clauses) else "FAIL")==receipt["pilot_verdict"][gate],gate)
        print(gate, receipt["pilot_verdict"][gate], [c["name"] for c in clauses if not c["passed"]])
    for label in ("P4", "P4_legacy_cert"):
        rows=[json.loads(s) for s in next((stage/label).rglob("replay.jsonl")).read_text().splitlines()]
        need(len(rows)==1024, "replay count")
        cert=sum(r["depth"]<6 and r["window_label"]=="CERTIFIED" for r in rows)
        need(cert==(59 if label=="P4" else 31), label)
        need(all(r["certified_flips"]==0 and r["bound_slack"]>=0 for r in rows),"replay safety")
        print(label, "early_cert",cert,"depth_counts",sorted(Counter(r["depth"] for r in rows).items()))
    return manifest


def frame_math(manifest):
    # Integer sign vectors give exact Gram, antipodal and pair certificates.
    codes = [[(-1)**(((b&x).bit_count()+(b>>7)+((b>>6)&((x&(x>>1)&21).bit_count()%2)))%2)
              for x in range(64)] for b in range(256)]
    need(all(sum(row[c] for row in codes)==0 for c in range(64)), "frame center")
    need(all(sum(row[c]*row[d] for row in codes)==(256 if c==d else 0)
             for c in range(64) for d in range(64)), "frame Gram")
    pairs=Counter(sum(a*b for a,b in zip(codes[i],codes[j]))
                  for i in range(256) for j in range(i))
    need(pairs=={-64:128, -8:8192, 0:16128, 8:8192}, "frame pair count")
    need(all(codes[b^128]==[-v for v in codes[b]] for b in range(256)), "antipodes")
    # At a target codeword the CE gradient points inward along that word:
    # convexity on the unit ball gives an exact global deterministic-label optimum.
    z=16
    partition=math.exp(z)+math.exp(-z)+126+64*math.exp(2)+64*math.exp(-2)
    floor=math.log2(partition)-z/math.log(2)
    print("frame.pairs",sorted(pairs.items()),"deterministic_CE_floor",floor)
    # Train-only marginal I-projection onto the fixed frame ball. Convex
    # tangent dual certifies lower bound regardless of sphere constraint.
    counts=manifest["train_selected_unigram_counts"]
    p=[(c+1)/(sum(counts)+256) for c in counts]
    entropy=-sum(v*math.log(v) for v in p)
    def objective(x):
        logits=[2*sum(a*b for a,b in zip(row,x)) for row in codes]
        peak=max(logits)
        exp=[math.exp(v-peak) for v in logits]
        total=sum(exp)
        q=[v/total for v in exp]
        f=peak+math.log(total)-sum(a*b for a,b in zip(p,logits))
        g=[2*sum((q[b]-p[b])*codes[b][c] for b in range(256)) for c in range(64)]
        return f,g
    x=[0.0]*64
    for _ in range(220):
        f,g=objective(x)
        step=1.0
        while True:
            y=[a-step*b for a,b in zip(x,g)]
            norm=math.sqrt(sum(v*v for v in y))
            y=[v/max(1,norm) for v in y]
            fy,_=objective(y)
            if fy<=f+1e-13 or step<1e-9:
                break
            step*=.5
        x=y
    f,g=objective(x)
    lower=f-math.sqrt(sum(v*v for v in g))-sum(a*b for a,b in zip(g,x))
    norm=math.sqrt(sum(v*v for v in x))
    upper,_=objective([v/norm for v in x])
    print("frame.train_marginal_entropy_bits",entropy/math.log(2))
    print("frame.train_marginal_regret_ball_lower_sphere_upper_bits",
          (lower-entropy)/math.log(2),(upper-entropy)/math.log(2),"norm",norm)
    need(lower>=entropy-1e-10 and upper-lower<1e-7,"convex bound")
    # Exact rational examples: independent suffix marginals can lose one
    # bit on duplicated fair bits; an additive log-prior removes pair constraints.
    joint={(0,0):Fraction(1,2),(1,1):Fraction(1,2)}
    marg=[sum(p for word,p in joint.items() if word[0]==b) for b in (0,1)]
    parallel_probs=[marg[a]*marg[b] for a,b in joint]
    need(all(joint[word]/prob==2 for word,prob in zip(joint,parallel_probs)),
         "binary entropy witness")
    print("suffix.duplicate_fair_bits_parallel_minus_chain",1)
    print("schedule.partial_signal_amplitude",math.cos(math.pi*.875/2),
          "signal_power",math.cos(math.pi*.875/2)**2)
    print("optimizer.peak_angles_deg",*[math.degrees(math.atan(v)) for v in (.025,.05)])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=Path.home()/"Projects/tidepool")
    parser.add_argument("--data",type=Path,default=Path.home()/"hf-datasets/lpi239_fable_slice")
    args=parser.parse_args()
    stage=args.data/"stage3b_v20_pilot"
    data=args.data/"r3"
    receipt=json.loads((stage/"STAGE3B_TIDEPOOL_RECEIPT_S23901_V20_PILOT.json").read_text())
    manifest=verify_ledger(receipt,args.source,stage,data)
    frame_math(manifest)
    with tempfile.TemporaryDirectory(prefix="tidepool-peel-") as folder:
        path=Path(folder)
        (path/"probe.cpp").write_text(CPP)
        env=os.environ.copy()
        env.update(OMP_NUM_THREADS="4",OMP_DYNAMIC="false")
        subprocess.run(["g++","-std=c++20","-O3","-march=native","-mavx512f","-pthread",
                        "-fopenmp","-fno-fast-math","-ffp-contract=off","-Wall","-Wextra",
                        "-I",str(args.source/"src"),str(path/"probe.cpp"),"-o",str(path/"probe")],
                       check=True,timeout=90)
        result=subprocess.run([str(path/"probe"),str(data),str(stage)],check=True,timeout=90,
                              capture_output=True,text=True,env=env)
    metrics={k:float(v) for k,v in (line.split() for line in result.stdout.splitlines())}
    for key,value in sorted(metrics.items()):print(key,format(value,".17g"))
    p4=receipt["arms"]["P4"]
    close(metrics["text.bpb"],float(raw(p4)["panel1/bpb"]))
    close(metrics["text.w4_bpb"],run_metrics(p4,"panel1/bpb"))
    close(metrics["text.kl"],run_metrics(p4,"panel1/w4_kl"))
    close(metrics["text.unigram_bpb"],float(raw(p4)["panel1/unigram_bpb"]))
    ar=float(raw(receipt["arms"]["AR"])["panel1/bpb"])
    print("G2.gap",metrics["text.bpb"]-ar,"gate_shortfall",metrics["text.bpb"]-ar-.25)
    print("G2.parallel_penalty",metrics["text.parallel_bpb"]-metrics["text.bpb"])
    need(metrics["text.noise_mixture_bpb"]<=metrics["text.noise_mean_bpb"]+1e-12,"Jensen")
    kl_gate=run_metrics(receipt["arms"]["MDLM"],"panel1/w4_kl")+.003
    print("G4.KL_gate",kl_gate,"required_reduction",1-kl_gate/metrics["text.kl"])
    for panel in ("random","central"):
        prefix="visual_"+panel
        m,n,a,b=(metrics[prefix+"."+k] for k in ("mse","nearest","A","B"))
        close(m,float(raw(p4)["panel5/"+panel+"/mse"]))
        close(n,float(raw(p4)["panel5/"+panel+"/null_nearest"]))
        close(m,n+.25*a+b/64,1e-12)
        optimum=-a/b
        print(prefix+".quadratic",n,a,b,"optimal_gain",optimum,
              "oracle_scalar_mse",n-a*a/b,"bounded_oracle",metrics[prefix+".bounded_oracle"])
    # Train-only closed form scalar gain on the frozen output, applied to validation.
    a,b=metrics["visual_train.A"],metrics["visual_train.B"]
    gain=-a/b
    n,a,b=(metrics["visual_random."+k] for k in ("nearest","A","B"))
    print("G6.train_scalar_gain",gain,"validation_unclipped_MSE",n+2*gain*a+gain*gain*b)
    print("G6.gate",.98*n,"zero_residual_shortfall",.02*n)
    need(metrics["visual_random.mean_ties"] < .98*n, "constructive G6 counterexample")
    need(metrics["visual_random.bounded_oracle"] < .98*n, "anchor capacity")
    need(metrics["text.kl_gain75"] < kl_gate, "constructive KL counterexample")
    for depth in range(2,7):
        for panel in ("easy","hard"):
            a=metrics[f"{panel}.cert{depth}"]
            need(0<=a<=1,"certificate fraction")
            need(metrics[f"{panel}.violations{depth}"]==0,"prefix tail")
            need(metrics[f"{panel}.cert_flips{depth}"]==0,"prefix certified flips")
        print("G5.depth",depth,"cert_windows",
              int(512*metrics[f"easy.cert{depth}"]),int(512*metrics[f"hard.cert{depth}"]))
    close((metrics["easy.ce6"]+metrics["hard.ce6"])/2,run_metrics(p4,"panel4/fixed/6/ce"))
    need(metrics["easy.cert2"]==0 and metrics["easy.cert3"]*512==61,"frozen early limits")
    need(metrics["hard.cert4"]==0 and metrics["hard.cert5"]*512==7,"frozen hard limits")
    need(metrics["easy.cert6"]==metrics["hard.cert6"]==1,"full-depth certificates")
    print("G5.fixed_easy2_hard4_CE",(metrics["easy.ce2"]+metrics["hard.ce4"])/2,
          "reverse_CE",(metrics["easy.ce4"]+metrics["hard.ce2"])/2)
    # Demonstrate the structural joint gate remains binding even if the KL
    # clause is solved by temperature. The calibrated BPB worsens.
    need(metrics["text.gain75_only_bpb"] > metrics["text.bpb"],"KL/BPB tradeoff")
    need(metrics["text.bigram_bpb"] < metrics["text.bpb"],"local-context counterexample")
    print("VERDICT=PASS READ_ONLY_FORENSIC_CHECKS; G2/G4/G5/G6 FALSE_BEDROCK_SUSPECT")


if __name__ == "__main__":
    main()
