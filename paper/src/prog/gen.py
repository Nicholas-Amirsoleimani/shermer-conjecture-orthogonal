"""Rooms for the test. Every generator returns a valid Room (or None)."""
import random
from geom import *
def cells_room(cells,rng):
    try: r=Room(from_cells(cells),rng)
    except Bad: return None
    return r
def blob(rng,W,H,p):
    """rectangle of squares, random rectangles taken out, repaired until clean and connected"""
    c={(x,y) for x in range(W) for y in range(H)}
    for _ in range(p):
        a,b=rng.choice(((1,1),(1,1),(1,2),(2,1),(2,2),(1,3),(3,1))); x=rng.randint(0,W-a);y=rng.randint(0,H-b)
        d=c-{(x+i,y+j) for i in range(a) for j in range(b)}
        if ok_cells(d): c=d
    return c
def ok_cells(c):
    if not c: return False
    for (x,y) in c:
        if (x+1,y+1) in c and (x+1,y) not in c and (x,y+1) not in c: return False
        if (x-1,y+1) in c and (x-1,y) not in c and (x,y+1) not in c: return False
    s=next(iter(c));st=[s];seen={s}
    while st:
        x,y=st.pop()
        for p in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if p in c and p not in seen: seen.add(p);st.append(p)
    return len(seen)==len(c)
def comb(k,rng):
    c={(x,0) for x in range(2*k+1)}|{(2*i,1) for i in range(k+1)}
    return c
def bricks(rng,a,b):
    """rows of pillars, shifted from row to row"""
    c={(x,y) for x in range(4*a+3) for y in range(2*b+1)}
    for j in range(b):
        o=rng.choice((1,2,3))
        for i in range(a):
            w=rng.randint(1,3); s=rng.randint(0,3-w)
            for t in range(w): c.discard((o+4*i+s+t,2*j+1))
    return c if ok_cells(c) else None
def spiral(rng,k):
    x=y=0;c={(0,0)};d=[(1,0),(0,1),(-1,0),(0,-1)];L=2
    for t in range(k):
        for _ in range(L): x+=d[t%4][0];y+=d[t%4][1];c.add((x,y))
        L+=1 if t%2 else (2 if t%4==0 else 1)
    return c if ok_cells(c) else None
def rand(rng):
    t=rng.random()
    if t<.55:
        W,H=rng.randint(3,12),rng.randint(3,12); c=blob(rng,W,H,rng.randint(1,W*H//3+2))
    elif t<.75: c=bricks(rng,rng.randint(1,4),rng.randint(1,4))
    elif t<.85:
        c=blob(rng,rng.randint(8,20),rng.randint(8,20),rng.randint(10,90))
    elif t<.92: c=comb(rng.randint(1,8),rng)
    else: c=spiral(rng,rng.randint(3,9))
    if c is None: return None
    r=cells_room(c,rng)
    if r is None: return None
    if rng.random()<.6: r=respace(r,rng)
    return r
def boxes(rng,h,extra=0,span=None):
    """rectangular room with h rectangular pillars in general position; extra: number of notches cut into walls"""
    m=2*h
    for _ in range(300):
        xs=rng.sample(range(1,m+1),m); ys=rng.sample(range(1,m+1),m)
        if span:                                                     # small pillars: pair neighbouring numbers
            xs=near_pairs(rng,h,span); ys=near_pairs(rng,h,span)
        B=[(min(xs[2*i:2*i+2]),max(xs[2*i:2*i+2]),min(ys[2*i:2*i+2]),max(ys[2*i:2*i+2])) for i in range(h)]
        if all(a[1]<b[0] or b[1]<a[0] or a[3]<b[2] or b[3]<a[2] for i,a in enumerate(B) for b in B[:i]):
            return Room([[(0,0),(m+1,0),(m+1,m+1),(0,m+1)]]+[[(a,c),(a,d),(b,d),(b,c)] for a,b,c,d in B],rng)
    return None
def near_pairs(rng,h,span):
    left=list(range(1,2*h+1)); out=[]
    while left:
        a=left.pop(0); b=left.pop(min(len(left)-1,int(rng.expovariate(1/span)))); out.append((a,b) if rng.random()<.5 else (b,a))
    rng.shuffle(out); return [v for p in out for v in p]
