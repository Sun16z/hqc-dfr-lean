#!/usr/bin/env python3
"""Deterministic test-only SHAKE streams, not official full KeyGen."""
import hashlib, struct, sys
n,w={1:(17669,67),3:(35851,101),5:(57637,132)}[int(sys.argv[1])]
count=int(sys.argv[2])
lim=(1<<24)//n*n
for k in range(count):
    shake=hashlib.shake_256(k.to_bytes(32,"little"))
    size=2048
    buf=shake.digest(size)
    pos=0
    for _ in range(2):  # y then x
        support=[]
        seen=set()
        while len(support)<w:
            if pos+3>len(buf):
                size*=2
                buf=shake.digest(size)
            v=int.from_bytes(buf[pos:pos+3],"little")
            pos+=3
            if v>=lim or v%n in seen:
                continue
            seen.add(v%n); support.append(v%n)
        sys.stdout.buffer.write(struct.pack("<"+"I"*w,*support))
