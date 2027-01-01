// excerpt: namespace cfg constants through retain, plus Model::fit

namespace cfg {
constexpr int focusAfter=115;
constexpr int peak=90;
constexpr float shrink=1.1f;
constexpr int early=1220, simax=3072;
constexpr int expand=7;
constexpr float cpuct=0.48f, noise=0.001f;
constexpr float bias=0.039f, temperature=0.83f;
constexpr float equiv=630, priorGames=28;
constexpr float bonus=0.26f;
constexpr float amafSlope=0.85f;
constexpr float localMix=0.89f;
constexpr float raveWeight=1.0f;
constexpr int LG=94, attacking=52, defending=61, randomWeight=19;
constexpr int ladderDepth=2;
constexpr bool reuse=true;
constexpr float learned=0.89f;
constexpr int policy=94, globalPct=64;
constexpr int radius=4;
constexpr float settled=0.048f, areaScale=1.39f;
constexpr float directLocal=0.47f;
constexpr float directWeight=1.f;
constexpr float firstBias=0.18f;
constexpr float balance=0.35f;
constexpr float disturbed=0.85f;
constexpr float plan=0.22f;
constexpr float response=1.0f;
constexpr float center=.0f;
constexpr float critical=.0f;
constexpr float priorSlope=.0f;
constexpr int priority=84, favorite=20;
constexpr float explore=.0f;
constexpr int depthPool=80;
constexpr int replies=88, nakade=85, localSkip=100;
constexpr int saveProb=99, capProb=97, globalAtari=84, bestOf=0;
constexpr int protect=80;
constexpr float rescueUrgency=0.f;
constexpr float cutUrgency=0.f;
constexpr float penalty=.0f;
constexpr int extra=-1;
constexpr int guided=0;
constexpr float tenuki=6.8f;
constexpr float detail=1.f;
constexpr float threshold=.0f;
constexpr float confidence=.0f;
constexpr float endgame=1.f;
constexpr float priorClip=12.f;
constexpr float lossPenalty=.0f;
constexpr float replyBias=0.2f;
constexpr float estimate=0.47f;
constexpr float staticBias=0.076f;
constexpr float tempo=4.f;
constexpr int shortRun=0;
constexpr int stopAfter=90;
constexpr int depthEval=96;
constexpr float keyPoints=0.f;
constexpr float tacticality=0.f;
constexpr float memory=0.f;
constexpr float memoryDecay=.55f;
constexpr int candidates=144;
constexpr float breadth=3.8f;
constexpr float puctBase=2.2f;
constexpr int updatePool=27;
constexpr float poolUrgency=1.f;
constexpr float timeWeight=0.008f;
constexpr float keyLocal=.55f;
constexpr float lateRave=.0f;
constexpr float endExplore=1.f;
constexpr bool clean=true;
constexpr int pairRate=0;
constexpr int pairRange=70;
constexpr int pairHorizon=110;
constexpr int keepFirst=182;
constexpr int shapeRate=93;
constexpr int shapeHorizon=110;
constexpr int replyRange=7;
constexpr bool punish=true;
constexpr bool checkShape=false;
constexpr float localReward=.0f;
constexpr float winBoost=1.55f;
constexpr float keepStone=0.61f;
constexpr float distDecay=.0f;
constexpr int openings=0;
constexpr int slow=0;
constexpr float variety=.89f;
constexpr float wide=.9f;
constexpr float retain=0.28f;
constexpr float priorDecay=.0f;
constexpr int openingVisits=0;
constexpr int fastTail=194;
constexpr int truncate=0;
constexpr int skipLast=0;
constexpr int boost=4;
constexpr int accel=0;
constexpr int attempts=40;
constexpr int longEnd=0;
constexpr float strategy=.0f;
constexpr float support=.0f;
constexpr float decayAMAF=.0f;
constexpr float latePolicy=.0f;
constexpr int ladderWindow=63;
constexpr float regional=0.48f;
constexpr float keepMargin=.0f;
constexpr int minSamples=620;

    void fit(const std::vector<task::Game>& games,uint64_t seed){
        // Fit one categorical distribution at a time by iterative proportional
        // fitting. Each position supplies one unit of mass, distributed over
        // available moves by the product of all current ratios.
        Random rng{mix(seed)|1};
        struct Row{ Feature f;float w; };
        struct Training {int begin,end;float mass;};
        ReplyFit replyFit;
        std::vector<Row> moves;
        std::vector<Training> examples;
        const int M=Feature::Z,K=Feature::K;
        std::vector<double> observed(M),expected(M);
        std::vector<float> rate(M,1.f);
        size_t ns=0;
        for(auto& game:games)ns+=game.moves.size();
        moves.reserve(std::min(ns*76, size_t(200000000)));
        for(const auto& game:games){
            Board b,fin;History h{};
            for(auto& m:game.moves)fin.play(m.played,h);
            for(auto& m:game.moves){
                int p=m.played;
                if(!p||b.ply>315||b.occupied>=282|| (b.ply>235 && rng.r(2))){
                    b.play(p,h);continue;
                }
                State st{};st.init(b);int s=b.us();
                float mass=1;
                if((game.margin_black>0)==(s==1))mass*=cfg::winBoost;
                if(fin.color[p]!=s)mass*=cfg::keepStone;
                int begin=moves.size();
                float v[N]{},total=0;
                for(auto x:m.visits){v[x.first]=std::sqrt(float(x.second))*x.second;total+=v[x.first];}
                for(int j=0;j<st.nb;j++){
                    int q=st.blanks[j],sf=st.ok(q,s);
                    if(!sf||st.pat(q).eye[s]||sf==1)continue;
                    int weight=1;
                    if(v[q]==0&&q!=p && dist(q,b.last)>5 && dist(q,b.prev)>5) {
                        weight=9;
                        if(rng.r(weight))continue;
                    }
                    Info z;z.inspect(st,q,s,sf,0);
                    Feature f;f.encode(st,q,s,z);
                    float freq=.50f*(q==p)+.5f*v[q]/std::max(total,1.f);
                    if(dist(q,b.last)<=3)replyFit.update(replyKey(st,q,s,dist(q,b.last)==3),freq);
                    float target=freq*mass;
                    if(target>0)for(auto k:f.id)observed[k]+=target;
                    moves.push_back({f,float(weight)});
                }
                if(begin<int(moves.size()))examples.push_back({begin,int(moves.size()),mass});
                b.play(p,h);
            }
        }
        constexpr float smooth[K]={40,40,13,9,9,10,9,8,14,7,9,8,9,12,12,10,10,13,12,11,10};
        for(int pass=0;pass<5;pass++)for(int k=0;k<K;k++){
            std::fill(expected.begin(),expected.end(),0.);
            for(auto e:examples){
                double sum=0;
                for(int i=e.begin;i<e.end;i++)sum+=moves[i].w;
                double inv=e.mass/sum;
                for(int i=e.begin;i<e.end;i++)expected[moves[i].f.id[k]]+=moves[i].w*inv;
            }
            for(int i=0;i<M;i++){
                if(expected[i]==0)continue;
                double old=rate[i];
                double replacement=(observed[i]+smooth[k]*cfg::shrink)/(expected[i]/old+smooth[k]*cfg::shrink);
                rate[i]=float(std::clamp(replacement,.008,160.));
                expected[i]=rate[i]/old;
            }
            for(auto& r:moves)r.w*=expected[r.f.id[k]];
        }
        moves.clear();moves.shrink_to_fit();
        auto old=std::move(lograte);
        auto oldReply=std::move(responses);
        replyFit.finish(responses);
        if(oldReply.size()==responses.size())for(size_t i=0;i<responses.size();i++)responses[i]=Byte(cfg::retain*oldReply[i]+(1-cfg::retain)*responses[i]+.5f);
        land.fit(games,rng);
        lograte.resize(M);
        for(int i=0;i<M;i++)lograte[i]=std::log(rate[i]);
        if(old.size()==lograte.size())for(int i=0;i<M;i++)lograte[i]+=cfg::retain*(old[i]-lograte[i]);
        prepare();
    }
