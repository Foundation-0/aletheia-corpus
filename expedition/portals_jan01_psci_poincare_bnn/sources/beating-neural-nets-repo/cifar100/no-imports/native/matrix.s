# SysV entry points. Operands are row-major arrays of floats.
.intel_syntax noprefix
.section .text
.global tiles,pack,compare

# Input/output sizes are in individual elements, always multiples of
# 32. A single packed tile contains 32x32 bfloat16 readings. The first
# copy uses row order. The second takes pairs of consecutive columns.
#
# pack(left,right,source,m,k,ld)
#      di   si    dx     cx 8 9
pack:
    shl r9d,2
.Lrows:
    push rdx
    mov r10d,r8d
.Lcols:
    push rdx
    push 32
    pop rax
.Lpack:
    vmovups zmm0,[rdx+64]
    vcvtne2ps2bf16 zmm0,zmm0,[rdx]
    vmovups [rdi],zmm0
    kxnorw k1,k1,k1
    vpscatterdd [rsi+zmm31]{k1},zmm0
    add rdi,64
    add rsi,4
    add rdx,r9
    dec eax
    jnz .Lpack
    pop rdx
    add rdx,128
    add rsi,1920
    sub r10d,32
    jnz .Lcols
    pop rdx
    imul eax,r9d,32
    add rdx,rax
    sub ecx,32
    jnz .Lrows
    ret

# compare(C,L,R,m,n,k). Result has stride n, like a contiguous call to
# a textbook nested loop. A negative inner dimension adds to the output.
compare:
    push rbx
    push rbp
    push 64
    pop r10
    lea ebx,[r8*4]
    imul ebp,ebx,16
    add rbp,rdi
.Louter:
    push rcx
    push rdx
    mov ecx,r8d
.Linner:
    push rsi
    mov eax,r9d
    test eax,eax
    js .Ladd
    tilezero tmm0
    tilezero tmm1
    tilezero tmm2
    tilezero tmm3
    jmp .Lblock
.Ladd:
    neg eax
    tileloadd tmm0,[rdi+rbx]
    tileloadd tmm1,[rdi+rbx+64]
    tileloadd tmm2,[rbp+rbx]
    tileloadd tmm3,[rbp+rbx+64]
.Lblock:
    tileloadd tmm4,[rsi+r10]
    tileloadd tmm5,[rsi+r10+1024]
    tileloadd tmm6,[rdx+r10*2]
    tdpbf16ps tmm0,tmm4,tmm6
    tdpbf16ps tmm2,tmm5,tmm6
    tileloadd tmm7,[rdx+r10*2+64]
    tdpbf16ps tmm1,tmm4,tmm7
    tdpbf16ps tmm3,tmm5,tmm7
    add rdx,2048
    add rsi,2048
    sub eax,32
    jnz .Lblock
    tilestored [rdi+rbx],tmm0
    tilestored [rdi+rbx+64],tmm1
    tilestored [rbp+rbx],tmm2
    tilestored [rbp+rbx+64],tmm3
    mov r11,rsi
    pop rsi
    add rdi,128
    add rbp,128
    sub ecx,32
    jnz .Linner
    imul eax,ebx,31
    add rdi,rax
    add rbp,rax
    pop rdx
    pop rcx
    mov rsi,r11
    sub ecx,32
    jnz .Louter
    pop rbp
    pop rbx
    ret

tiles:
    mov eax,158
    mov edi,0x1023
    push 18
    pop rsi
    syscall
    test eax,eax
    jne 1f
    ldtilecfg [rip+config]
    vpmovzxbd zmm31,[rip+config+32+32]
    vpslld zmm31,zmm31,7
1:  ret

.section .rodata
config:
    .byte 1
    .zero 15
    .rept 8
    .short 64
    .endr
    .zero 16
    .quad 0x1010101010101010
    .zero 8
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
.section .note.GNU-stack,"",@progbits
