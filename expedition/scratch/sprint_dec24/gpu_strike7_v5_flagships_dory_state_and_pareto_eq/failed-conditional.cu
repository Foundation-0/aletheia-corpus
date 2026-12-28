#include <cuda_runtime.h>
#include <vector>

// The score was computed by the two-pass prefix. Decide entirely on device.
__global__ void decide(cudaGraphConditionalHandle handle, const float* score,
                       float threshold, int* passes) {
    bool hard = !(*score < threshold);
    *passes = hard ? 4 : 2;
    cudaGraphSetConditional(handle, static_cast<unsigned>(hard));
}

#define TRY(call) do { cudaError_t status = (call); if (status != cudaSuccess) return static_cast<int>(status); } while (false)
extern "C" int extend(cudaGraph_t prefix, cudaGraph_t finish, cudaGraph_t refine,
                      const float* score, float threshold, int* passes) {
    size_t count = 0;
    TRY(cudaGraphGetNodes(prefix, nullptr, &count));
    if (count == 0) return -1;
    std::vector<cudaGraphNode_t> nodes(count);
    TRY(cudaGraphGetNodes(prefix, nodes.data(), &count));
    cudaGraphConditionalHandle handle{};
    TRY(cudaGraphConditionalHandleCreate(&handle, prefix, 0, 0));
    cudaKernelNodeParams setup{};
    setup.func = reinterpret_cast<void*>(decide);
    setup.gridDim = dim3(static_cast<unsigned>(1));
    setup.blockDim = dim3(1);
    void* args[] = {&handle, &score, &threshold, &passes};
    setup.kernelParams = args;
    cudaGraphNode_t gate{}, branch{}, child{};
    TRY(cudaGraphAddKernelNode(&gate, prefix, nodes.data(), count, &setup));
    cudaGraphNodeParams p{};
    p.type = cudaGraphNodeTypeConditional;
    p.conditional.handle = handle;
    p.conditional.type = cudaGraphCondTypeIf;
    p.conditional.size = 2;
    TRY(cudaGraphAddNode(&branch, prefix, &gate, nullptr, 1, &p));
    TRY(cudaGraphAddChildGraphNode(&child, p.conditional.phGraph_out[0], nullptr, 0, refine));
    TRY(cudaGraphAddChildGraphNode(&child, p.conditional.phGraph_out[1], nullptr, 0, finish));
    return 0;
}
