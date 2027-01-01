.intel_syntax noprefix
.global _start, pixels, clues, start_encoder,see
# Tiny matrix routines. A dot product is all they compute. Sizes in tiles.
# Requires request for xstate part 18 as on Linux >= 5.16.
.intel_syntax noprefix

allow_tiles:
    mov eax,158
    mov edi,0x1023
    push 18
    pop rsi
    syscall
    test eax,eax
    jne fail
    # configure all tiles to 16 x 64 bytes; no alignment required.
    sub rsp,64
    mov rdi,rsp
    push 1
    pop rax
    stosq
    xor eax,eax
    stosq
    mov al,64
    push 8
    pop rcx
    rep stosw
    xor eax,eax
    stosq
    stosq
    mov al,16
    mov cl,8
    rep stosb
    xor eax,eax
    stosq
    ldtilecfg [rsp]
    # 16 scatter offsets: transpose 4-byte pairs in a 16x16 tile
    sub rdi,64
    mov cl,16
1:  stosd
    add eax,64
    loop 1b
    vmovups zmm31,[rsp]
    add rsp,64
    ret

# FP32 input is tiled [M/16,K/16,16,16]. All matrices, including
# results below, are in this order. K is a multiple of 32.
#
# Given a tile and its right-hand neighbor, pack them as a 16x32 BF16
# AMX tile (left matrix for the product). Also transpose it in pairs
# to make the right matrix. No BLAS.
#
# rsi=input, rdi=left, rdx=right, ecx=size of FP32 input / 2048.
# Destroys rax, advances the pointers. zmm0, k1 scratch.
pack:
    push 16
    pop rax
1:  vmovups zmm0,[rsi+1024]
    vcvtne2ps2bf16 zmm0,zmm0,[rsi]
    vmovups [rdi],zmm0
    kxnorw k1,k1,k1
    vpscatterdd [rdx+zmm31]{k1},zmm0
    add rdi,64
    add rsi,64
    add rdx,4
    dec eax
    jnz 1b
    add rsi,1024
    add rdx,960
    loop pack
    ret

# Compute all pairs of row dot products.
# rsi=left A, rdx=right B, rdi=destination C.
# edi may be different from either input in every dimension.
# ecx=M/16, r8d=N/16, r9d=K/32.
# preserves r8, r9, rdx.
pairs:
    push 64
    pop r10
2:  push rdx
    mov ebx,r8d
3:  push rsi
    mov eax,r9d
    tilezero tmm0
4:  tileloadd tmm1,[rsi+r10]
    tileloadd tmm2,[rdx+r10]
    tdpbf16ps tmm0,tmm1,tmm2
    add rsi,1024
    add rdx,1024
    dec eax
    jnz 4b
    tilestored [rdi+r10],tmm0
    add rdi,1024
    mov r11,rsi
    pop rsi
    dec ebx
    jnz 3b
    mov rsi,r11
    pop rdx
    loop 2b
    ret

# Euclidean normalize one contiguous vector of length 16*rcx
# from [rsi] to [rdi] (may be in-place). zmm1 = resulting scale.
# zmm0, zmm2 scratch.
unit:
    vxorps zmm1,zmm1,zmm1
    push rsi
    push rcx
1:  vmovups zmm0,[rsi]
    vfmadd231ps zmm1,zmm0,zmm0
    add rsi,64
    loop 1b
    vextractf32x8 ymm0,zmm1,1
    vaddps ymm1,ymm0,ymm1
    vextractf128 xmm0,ymm1,1
    vaddps xmm1,xmm1,xmm0
    vhaddps xmm1,xmm1,xmm1
    vhaddps xmm1,xmm1,xmm1
    vmaxss xmm1,xmm1,[rip+epsilon]
    vbroadcastss zmm1,xmm1
    vrsqrt14ps zmm1,zmm1
    pop rcx
    pop rsi
1:  vmulps zmm0,zmm1,[rsi]
    vmovups [rdi],zmm0
    add rsi,64
    add rdi,64
    loop 1b
    ret
epsilon:
    .float 1.e-8

# The first native encoder for a single photo.
# All operations take place in this process. Even the all-pairs
# comparison consists of a few actual CPU instructions.
#
# Matrix tiles are [cell, position]. There are 16 cells in a patch,
# i.e. the different places to check for this mark. We visit 256
# valid patches in the scene. SIZE sets spacing between cells.
.intel_syntax noprefix
.equ Q,256
.ifndef H
.equ H,128
.endif
.equ Image,1024*4
.equ Table,Q*H*4
.equ Graph,H*H*4
.ifndef DEPTH
.equ DEPTH,6
.endif
.ifndef EXPAND
.equ EXPAND,0
.endif
.if H!=128*(1+EXPAND)
.error "H and EXPAND disagree"
.endif

build:
    call allow_tiles
    # A position cue. Samples relative to a paraboloid centered on
    # the photo jointly specify where a mark occurs.
    mov edi,offset paint+7*Image
    mov ecx,1024
1:  lea eax,[rcx-1]
    mov edx,eax
    and eax,31
    shr edx,5
    lea eax,[rax+rax-31]
    lea edx,[rdx+rdx-31]
    imul eax,eax
    imul edx,edx
    lea eax,[rax+rdx-640]
    vcvtsi2ss xmm0,xmm0,eax
    vmulss xmm0,xmm0,[rip+parabola]
    vmovd eax,xmm0
    stosd
    loop 1b
    ret

# Generate three kinds of paint from the photo. Integer sums are
# exact here. Until the last stage the photo is in byte-scale units.
dye:
    xor esi,esi
1:  vpmovzxbd zmm0,[pixels+rsi]
    vpmovzxbd zmm1,[pixels+rsi+1024]
    vpmovzxbd zmm2,[pixels+rsi+2048]
    vpaddd zmm3,zmm0,zmm2
    vpsubd zmm0,zmm0,zmm1
    vpsubd zmm2,zmm2,zmm1
    vpaddd zmm1,zmm1,zmm1
    vpaddd zmm3,zmm3,zmm1
    vcvtdq2ps zmm3,zmm3
    vmulps zmm3,zmm3,[rip+quarter]{1to16}
    vsubps zmm3,zmm3,[rip+grey]{1to16}
    vmovups [light+rsi*4],zmm3
    vmulps zmm3,zmm3,[rip+lum]{1to16}
    vcvtdq2ps zmm0,zmm0
    vcvtdq2ps zmm2,zmm2
    vmovups [paint+rsi*4],zmm3
    vmovups [paint+Image+rsi*4],zmm0
    vmovups [paint+2*Image+rsi*4],zmm2
    add esi,16
    cmp esi,1024
    jne 1b
    ret

# Four orientations. Opposite slope & failure of linear continuation
# are independent pieces of evidence. Compute their combined length.
strokes:
    mov edi,offset paint+3*Image
    mov esi,offset dirs
2:  movsx eax,byte ptr [rsi]
    imul eax,r12d               # r12d = stroke radius
    mov edx,offset light
    lea edx,[rdx+rax*4]
    neg eax
    lea eax,[light+rax*4]
    xor ecx,ecx
3:  vmovups zmm0,[rdx+rcx]
    vmovups zmm1,[rax+rcx]
    vsubps zmm2,zmm0,zmm1
    vaddps zmm0,zmm0,zmm1
    vmovups zmm1,[light+rcx]
    vaddps zmm1,zmm1,zmm1
    vsubps zmm0,zmm0,zmm1
    vmulps zmm2,zmm2,zmm2
    vfmadd231ps zmm2,zmm0,zmm0
    vsqrtps zmm0,zmm2
    vmovups [rdi],zmm0
    add edi,64
    add ecx,64
    cmp ecx,Image
    jne 3b
    inc esi
    cmp esi,offset dirs+4
    jne 2b
    ret

# Separable box filter. Only the interior (with valid
# contributions from all three samples in each direction) is used.
box:
    # input rsi, output rdi, step rdx (bytes)
    mov ecx,(8*1024)/16
1:  vmovups zmm0,[rsi]
    vaddps zmm0,zmm0,[rsi+rdx]
    vaddps zmm0,zmm0,[rsi+rdx*2]
    vmovups [rdi],zmm0
    add edi,64
    add esi,64
    loop 1b
    ret
wash:
    mov esi,offset paint
    mov edi,offset wet
    push 4
    pop rdx
    call box
    mov esi,offset wet
    mov edi,offset pooled
    mov dl,128
    call box
    # Reduce evidence that would have been available in every direction.
    mov edx,4
    mov r8d,Image
    mov ecx,64
    mov edi,offset pooled+3*Image
    vbroadcastss zmm4,[rip+angular]
2:  call suppress
    add edi,64
    loop 2b
    ret

# Remove some common information from a set of readings, in place.
# Uses rsi, eax, zmm0, zmm1 only.
suppress:
    vxorps zmm0,zmm0,zmm0
    mov esi,edi
    mov eax,edx
1:  vaddps zmm0,zmm0,[rsi]
    add esi,r8d
    dec eax
    jnz 1b
    vmulps zmm0,zmm0,zmm4
    mov al,dl
2:  sub esi,r8d
    vaddps zmm1,zmm0,[rsi]
    vmovups [rsi],zmm1
    dec eax
    jnz 2b
    ret

# Patch origins. First valid top-left is radius, last is
# 29 - radius - 3*cell_spacing. Sixteen evenly spaced samples.
# Reflected views sample in reverse and exchange two diagonal cues.
origins:
    lea ebx,[r13+r13*2]
    mov eax,29
    sub eax,ebx
    sub eax,r12d
    sub eax,r12d
    mov ebx,eax
    xor ecx,ecx
1:  mov eax,ecx
    imul eax,ebx
    add eax,7
    xor edx,edx
    push 15
    pop rsi
    div esi
    add eax,r12d
    mov [where+rcx*4],eax
    inc ecx
    cmp cl,16
    jne 1b
    vmovups zmm5,[where]
    test r14d,r14d
    jz 2f
    push 29
    pop rax
    vpbroadcastd zmm6,eax
    vpsubd zmm5,zmm6,zmm5
2:  # Offsets into the recorded cells.
    mov ecx,16
3:  lea eax,[rcx-1]
    mov edx,eax
    and eax,3
    and edx,-4
    test r14d,r14d
    jz 4f
    neg eax
4:  lea eax,[rax+rdx*8]
    imul eax,r13d
    mov [cell+rcx*4-4],eax
    loop 3b
    ret

assemble:
    call origins
    mov edi,offset scenes
    xor r9d,r9d
1:  mov r8d,r9d
    cmp r9d,5
    jb 2f
    cmp r9d,6
    ja 2f
    sub r8d,5
    xor r8d,r14d
    add r8d,5
2:  shl r8d,12
    add r8d,offset pooled
    xor ebp,ebp
3:  mov eax,[where+rbp*4]
    shl eax,7
    lea esi,[rax+r8]
    xor ecx,ecx
4:  movsxd rdx,dword ptr [cell+rcx*4]
    lea edx,[rsi+rdx*4]
    kxnorw k1,k1,k1
    vgatherdps zmm0{k1},[rdx+zmm5*4]
    vmovups [rdi],zmm0
    add edi,64
    inc ecx
    cmp cl,16
    jne 4b
    inc ebp
    cmp ebp,16
    jne 3b
    inc r9d
    cmp r9d,8
    jne 1b

    mov edi,offset scenes
    mov edx,16
    mov r8d,64
    mov ecx,8*(Q/16)
    vbroadcastss zmm4,[rip+against]
5:  call suppress
    add edi,1024
    loop 5b
    # normalize each patch so low-contrast parts can also vote
    mov edi,offset scenes
6:  vbroadcastss zmm1,[rip+epsilon]
    mov eax,edi
    mov ebx,8
7:  mov cl,16
8:  vmovups zmm0,[rax]
    vfmadd231ps zmm1,zmm0,zmm0
    add eax,64
    loop 8b
    add eax,(Q-16)*16*4
    dec ebx
    jnz 7b
    vrsqrt14ps zmm1,zmm1
    mov bl,8
9:  sub eax,(Q-16)*16*4
    mov cl,16
10: sub eax,64
    vmulps zmm0,zmm1,[rax]
    vmovups [rax],zmm0
.if EXPAND
    vmulps zmm0,zmm0,zmm0
    vmulps zmm0,zmm0,[rip+strength]{1to16}
    vmovups [rax+Table/2],zmm0
.endif
    loop 10b
    dec ebx
    jnz 9b
    add edi,1024
    cmp edi,offset scenes+1024*(Q/16)
    jne 6b
    ret

# with a table of H descriptions over 32*r9 locations in rsi,
# make a graph measuring agreement. The table can itself be a graph.
overlap:
    mov ecx,H/16
    mov r8d,ecx
    imul ecx,r9d
    mov edi,offset left
    mov edx,offset right
    call pack
    mov ecx,r8d
    mov esi,offset left
    mov edx,offset right
    mov edi,offset new
    jmp pairs

# r14 indicates whether we are reading this photo in a mirror.
# Within one reading, start at several different scales.
read_scene:
    mov edi,offset graph
    mov ecx,Graph*2/8
    xor eax,eax
    rep stosq
    mov r15d,offset perspectives
1:  movzx r12d,byte ptr [r15]
    movzx r13d,byte ptr [r15+1]
    call strokes
    call wash
    call assemble
    mov r9d,Q/32
    mov esi,offset scenes
    call overlap
    mov rax,-Graph
2:  vmovups zmm0,[new+Graph+rax]
    vaddps zmm0,zmm0,[graph+Graph+rax]
    vmovups [graph+Graph+rax],zmm0
    add rax,64
    jnz 2b
    add r15d,2
    cmp r15d,offset end_views
    jne 1b

    mov esi,offset graph
    mov edi,esi
    mov ecx,Graph/64
    call unit

    mov ebp,DEPTH
    vbroadcastss zmm4,[rip+three]
    vbroadcastss zmm5,[rip+factor]
3:  mov esi,offset graph
    mov r9d,H/32
    call overlap
    mov eax,Graph
4:  sub eax,64
    vmovups zmm0,[graph+rax]
    vaddps zmm1,zmm0,[memory+rax]
    vmulps zmm1,zmm1,zmm5
    vmovups [memory+rax],zmm1
    vfmsub213ps zmm0,zmm4,[new+rax]
    vmovups [graph+rax],zmm0
    jnz 4b
    dec ebp
    jnz 3b
    ret

.if SPREAD
# From the graph of final evidence, keep a reproducible quarter.
# Each pair will be visited once per period. No table of pairs to ship.
.else
# From the graph of final evidence, keep one interleaved quarter.
.endif
encode:
    call dye
    mov edi,offset clues
    xor eax,eax
    mov ecx,Graph/16
    rep stosd
    xor r14d,r14d
1:  call read_scene
.if SPREAD
    xor ecx,ecx
    xor eax,eax
2:  imul ecx,ecx,1664525
    add ecx,1013904223
    and ecx,Graph/4-1
    vmovss xmm0,[graph+rcx*4]
    vaddss xmm0,xmm0,[memory+rcx*4]
    vaddss xmm0,xmm0,[clues+rax*4]
    vmovss [clues+rax*4],xmm0
    inc eax
    cmp eax,Graph/16
.else
    mov eax,0xaaaa
    kmovw k2,eax
    xor eax,eax
2:  vmovups zmm0,[graph+rax*4]
    vaddps zmm0,zmm0,[memory+rax*4]
    vcompressps zmm1{k2},zmm0
    vaddps ymm1,ymm1,[clues+rax]
    vmovups [clues+rax],ymm1
    add eax,32
    cmp eax,Graph/4
.endif
    jne 2b
    inc r14d
    cmp r14d,FLIPS
    jne 1b
    mov esi,offset clues
    mov edi,esi
    mov ecx,Graph/256
    jmp unit

dirs: .byte 1,32,33,31
lum: .float 0.36
grey: .float 128
parabola: .float 0.05
quarter: .float 0.25
three: .float 3
factor: .float 1.25
against: .float -0.05
angular: .float -0.20
strength: .float 5.4

.bss
.balign 64
pixels: .skip 3072
        .skip 4096
light:  .skip Image
        .skip 4096
paint:  .skip Image*8
wet:    .skip Image*8
pooled: .skip Image*8
where:  .skip 64
cell:   .skip 64
scenes: .skip Table
new:    .skip Graph
graph:  .skip Graph
memory: .skip Graph
clues:  .skip Graph/4
left:   .skip (Table+Graph)/2
right:  .skip (Table+Graph)/2
.text

perspectives:
    .byte 1,2,1,4,2,6
end_views:

start_encoder:
    push rbx
    call build
    pop rbx
    ret
see:
    push rbp
    push rbx
    push r12
    push r13
    push r14
    push r15
    call encode
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
_start:
    mov edi,[rsp]
    call run
fail:
    push 1
    pop rdi
    push 60
    pop rax
    syscall
.section .note.GNU-stack,"",@progbits
