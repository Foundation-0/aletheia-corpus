#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <htslib/sam.h>
#include <limits>
#include <map>
#include <memory>
#include <mutex>
#include <condition_variable>
#include <exception>
#include <functional>
#if defined(__GLIBC__)
#include <malloc.h>
#endif
#include <vector>

namespace hap {
inline void release_unused_pages() {
#if defined(__GLIBC__)
    malloc_trim(0);
#endif
}

// Read size is a cost estimate, never an observation filter. Indexed BAM
// chunks use virtual offsets. A CRAM index supplies no such estimate;
// all tasks then have equal weight and are dispatched in request order.
using Charge=std::uint64_t;
inline Charge volume(samFile* fp,hts_idx_t* idx,int tid,std::int64_t lo,std::int64_t hi) {
    if(fp->format.format!=bam)return 1;
    std::unique_ptr<hts_itr_t,decltype(&hts_itr_destroy)> it(sam_itr_queryi(idx,tid,lo,hi),&hts_itr_destroy);
    if(!it || !it->off)return 1;
    Charge n=0;
    for(int j=0;j<it->n_off;++j){
        const auto& p=it->off[j];
        if(p.v>p.u)n+=p.v-p.u;
    }
    return std::max<Charge>(1,n);
}

// While the remaining capacity cannot accommodate another whole chart,
// idle workers can process independent likelihood windows of a chart
// already in memory. The worker keeps its own scratch and file handles.
class Fitter;
using Workers=std::vector<std::unique_ptr<Fitter>>;
class Dispatch {
    std::mutex mu;
    std::multimap<Charge,size_t> queue;
    long double target=0,live=0,resident=0;
    size_t outstanding=0; // termination never depends on rounded volume
    struct Batch {
        std::function<void(Workers&,size_t)> process;
        size_t n,next=0,active=0;
        std::exception_ptr failure{};
        bool waiting()const{return next<n && !failure;}
    };
    std::vector<Batch*> batches;
    std::condition_variable changed;
    bool stopped=false;
    void assist(Batch& batch,Workers& worker,std::unique_lock<std::mutex>& hold){
        const size_t k=batch.next++;
        ++batch.active;
        hold.unlock();
        std::exception_ptr error;
        try{batch.process(worker,k);}catch(...){error=std::current_exception();}
        hold.lock();
        if(error && !batch.failure)batch.failure=error;
        if(!--batch.active && !batch.waiting())changed.notify_all();
    }
    // A whole generation of the working set has become available for
    // reuse. Return free pages, including pages trapped behind a later
    // live object, without holding the ticket mutex.
    long double retired=0;
    bool returning=false;
    void restore(Charge x) {
        {
            std::lock_guard guard(mu);
            live=--outstanding?live-x:0;
            changed.notify_all();
            retired+=x;
            if(returning || retired<target)return;
            retired=0;
            returning=true;
        }
        release_unused_pages();
        std::lock_guard guard(mu);
        returning=false;
    }
public:
    explicit Dispatch(const std::vector<Charge>& work,int threads) {
        long double sum=0,square=0;
        for(size_t i=work.size();i--;) {
            const Charge n=std::max<Charge>(work[i],1);
            queue.emplace(n,i);
            target=std::max<long double>(target,n);
            sum+=n;
            square+=static_cast<long double>(n)*n;
        }
        // One largest chart plus one average chart per other worker.
        if(sum>0)resident=target+std::ceil(std::max(0,threads-1)*sum/work.size());
        if(sum>0) target=std::max(target,std::ceil(std::max(1,threads)*square/sum));
    }
    void abort(){std::lock_guard hold(mu);stopped=true;changed.notify_all();}
    struct Ticket {
        Dispatch& host;
        size_t index;
        Charge cost;
        Ticket(Dispatch& h,size_t i,Charge c):host(h),index(i),cost(c){}
        Ticket(const Ticket&)=delete;
        ~Ticket(){if(cost)host.restore(cost);}
        explicit operator bool()const{return cost!=0;}
    };
    template<class Process>
    void windows(Workers& local,size_t n,Process process){
        if(n==0)return;
        Batch batch{std::move(process),n};
        std::unique_lock hold(mu);
        batches.push_back(&batch);
        changed.notify_all();
        while(batch.waiting())assist(batch,local,hold);
        // New entrants can no longer join this batch. A borrowed worker
        // always returns before the owner retires the underlying reads.
        batches.erase(std::find(batches.begin(),batches.end(),&batch));
        changed.wait(hold,[&]{return !batch.active;});
        if(batch.failure)std::rethrow_exception(batch.failure);
    }
    Ticket take(Workers* local=nullptr){
        std::unique_lock hold(mu);
        for(;;) {
            if(stopped || (queue.empty() && (!local||!outstanding)))return {*this,0,0};
            const long double space=(local?resident:target)-live;
            if(!queue.empty() && (!local || !outstanding || space>=queue.begin()->first)) {
                auto it=queue.begin();
                if(!outstanding || space>=queue.rbegin()->first)it=std::prev(queue.end());
                else if(space>=it->first)it=std::prev(queue.upper_bound(static_cast<Charge>(space)));
                auto [cost,i]=*it;
                ++outstanding;live+=cost;queue.erase(it);
                return {*this,i,cost};
            }
            Batch* available=nullptr;
            for(auto* b:batches)if(b->waiting()){available=b;break;}
            if(available)assist(*available,*local,hold);
            else changed.wait(hold);
        }
    }
};
} // namespace hap
