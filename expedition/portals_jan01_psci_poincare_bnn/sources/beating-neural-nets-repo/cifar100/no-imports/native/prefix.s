# A classifier you can cut at any byte once you have the interpreter.
# It reads itself for its program, stdin for pixels, and nothing else.
.intel_syntax noprefix
.section .text
codebase = 0x400000
# Map just this fixed prefix at load time. Everything else in the
# file, if present, consists of the program the prefix will run.
paper:
    .byte 0x7f,69,76,70,2,1,1
    .zero 9
    .short 2,62
    .long 1
    .quad codebase+start-paper,64
    .zero 12
    .short 64,56,1
    .zero 6
    .long 1,5
    .quad 0,codebase,codebase,end-paper,end-paper,4096
start:
    mov rdi,[rsp+8]
    xor esi,esi
    push 2
    pop rax
    mov edx,eax
    syscall                      # open our file
    mov r8d,eax
    xchg eax,edi
    push 8
    pop rax
    syscall                      # lseek; rdx is SEEK_END
    test eax,eax
    js failed
    mov rsi,rax
    push rdx
    pop r10
    xor r9d,r9d
    xor edi,edi
    add edx,3
    push 9
    pop rax
    syscall                      # map it read-only and executable
    test rax,rax
    js failed
    lea r14,[rax+end-paper]      # first record
    lea r15,[rax+rsi]            # first missing byte

.if RECORD
    sub rsp,65536
.else
    sub rsp,16896
.endif
    lea r12,[rsp+512]            # input
    lea r13,[r12+3072]           # regions
    # Three additional uniform regions, with 1024 bytes each.
    lea rdi,[r13+6144]
    xor eax,eax
1:  xor ecx,ecx
    mov ch,4
    rep stosb
    cmp al,255
    je photo
    shl al,4
    add al,15
    jmp 1b
.macro const3072
    xor edx,edx
    mov dh,12
.endm
failed:
    push 1
    pop rdi
done:
    push 60
    pop rax
    syscall
photo:
    mov rsi,r12
    const3072
    xor edi,edi
1:  xor eax,eax
    syscall
    test eax,eax
    jg got
    jl failed
    cmp rsi,r12
    setne dil
    jmp done
got:
    add rsi,rax
    sub edx,eax
    jnz 1b
    # A row across, then back again. Represent v as a byte
    # with round(v/32) ones, so popcount is a linear ruler.
    xor edi,edi
1:  movzx ecx,byte ptr [r12+rdi]
    add ecx,16
    shr ecx,5
    push 1
    pop rax
    shl eax,cl
    dec eax
    mov esi,edi
    and esi,-32
    add esi,edi
    mov [r13+rsi],al
    xor esi,63
    mov [r13+rsi],al
    inc edi
    mov ecx,edi
    shr ecx,10
    cmp cl,3
    jne 1b
    mov rdi,rsp
    mov cl,50
    xor eax,eax
    rep stosd
.if RECORD
    mov word ptr [rsp+300],0
.else
.endif
    mov rbp,r14
record:
    lea rsi,[rbp+19]
    cmp rsi,r15
    ja answer
    cmp byte ptr [rsi-1],0
    jne short_vote
    # This record adds a new operation. Don't use it
    # if even one byte of its implementation is missing.
    mov eax,[rbp]
    lea rbp,[rsi+rax]
    cmp rbp,r15
    ja answer
    call rsi
    jmp record

# Thirteen bytes say which classes this votes for. The next six
# describe an observation & how surprised to be by the answer.
short_vote:
    push 4
    pop rcx
place:
    movzx eax,byte ptr [rbp+rcx+12]
    mov edx,eax
    shr eax,5
    movzx esi,word ptr [codebase+fields-paper+rax*2]
    xchg eax,edx
    and eax,31
    cmp al,3
    jae 1f
    add eax,6
    shl eax,10
    jmp put
1:  sub al,7
    jnc from
    add al,4
    cmp al,3
    jne 1f
    mov al,1
1:  shl eax,11
    jmp regular
from:
    mov dl,5
    div dl
    movzx edx,ah
    movzx eax,al
    shl eax,6
    lea eax,[rax+rdx+1918]
regular:
    add eax,esi
put:
    add rax,r13
    push rax
    loop place
    pop r8
    pop r9
    pop r10
    pop r11

    # Count the difference of two amounts of ink. Also count
    # how many marks they supplied that disagreed.
    xor eax,eax
    xor edi,edi
    push 64
    pop rbx
readings:
    mov rdx,[r8+rdi]
    xor rdx,[r9+rdi]
    mov rsi,[r10+rdi]
    xor rsi,[r11+rdi]
    mov rcx,rdx
    xor rcx,rsi
    popcnt rdx,rdx
    popcnt rsi,rsi
    popcnt rcx,rcx
    add eax,edx
    sub eax,esi
    add ebx,ecx
    add edi,8
    test dil,16
    jz readings
    add edi,16
    test edi,1024
    jz readings

    shl eax,5
    call floor
    movzx edx,byte ptr [rbp+17]
    sub eax,edx
    add eax,32
    shl eax,2
    movzx ebx,byte ptr [rbp+18]
    call floor
    push -12
    pop rdx
    cmp eax,edx
    cmovl eax,edx
    neg edx
    cmp eax,edx
    cmovg eax,edx

.if RECORD
    movzx ecx,word ptr [rsp+300]
    mov [rsp+rcx+32768],al
    inc word ptr [rsp+300]
.else
.endif
    push 99
    pop rcx
1:  bt word ptr [rbp],cx
    jnc 2f
    add [rsp+rcx*2],ax
2:  dec ecx
    jns 1b
    add rbp,19
    jmp record
floor:
    cdq
    idiv ebx
    sar edx,31
    add eax,edx
    ret

answer:
.if RECORD
    lea rsi,[rsp+32768]
    movzx edx,word ptr [rsp+300]
    push 1
    pop rax
    mov edi,eax
    syscall
    cmp eax,edx
    jne failed
.else
    # Smallest class in a tie.
    push 99
    pop rcx
    mov dx,-32768
1:  cmp dx,[rsp+rcx*2]
    cmovle eax,ecx
    cmovle dx,[rsp+rcx*2]
    dec ecx
    jns 1b
    mov [rsp],al
    mov rsi,rsp
    push 1
    pop rax
    mov edi,eax
    mov edx,eax
    syscall
    dec eax
    jnz failed
.endif
    jmp photo
fields:
    .short 136,904,514,526,390,650,520,522
end:
