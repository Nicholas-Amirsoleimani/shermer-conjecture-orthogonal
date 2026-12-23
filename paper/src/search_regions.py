"""small rooms with (a) a tree region with a four-way, (b) a region with a cycle without turns, (c) with turns"""
from figlib import *
def ring_of(C,m):
    M=set(m); inner=sum(1 for q in m for a in C.adj[q] if a and a[0] in M)//2
    if inner-len(m)+1!=1: return None
    live=set(m); ch=True
    while ch:
        ch=False
        for q in list(live):
            if sum(a is not None and a[0] in live for a in C.adj[q])<=1: live.discard(q); ch=True
    t=0
    for q in live:
        p=[i for i in range(4) if C.adj[q][i] and C.adj[q][i][0] in live]; assert len(p)==2; t+=(p[1]-p[0])!=2
    return live,t
A=[];B=[];E=[]
if __name__=='__main__':
    for seed in range(int(sys.argv[1]),int(sys.argv[2])):
        rng=random.Random(seed); random.seed(seed)
        if seed%2:
            r=gen.boxes(rng,rng.randint(2,5),span=rng.choice((None,2,4)))
            if r is None: continue
        else:
            rc=wheels.wheel(rng,0,0,1); rc=[[(8*x+rng.randint(-3,3),8*y+rng.randint(-3,3)) for x,y in ((a,b),(c,d))] for a,b,c,d in rc]
            try: r=Room([[(-9,-7),(197,-7),(197,198),(-9,198)]]+[[(a,b),(a,d),(c,d),(c,b)] for (a,b),(c,d) in rc],rng)
            except AssertionError: continue
            if not r.valid(): continue
        r=ranked(r)
        try: C=Cut(r,rng)
        except AssertionError as e: continue
        if C.fat()<.03: continue
        for m in C.regions:
            R=ring_of(C,m)
            if R: (B if R[1]==0 else E).append((len(m)-len(R[0]),-round(C.fat(),3),seed,r.n,r.h,len(m),R[1]))
            elif any(C.deg[q]==4 for q in m) and len(m)>=3: A.append((r.n,-round(C.fat(),3),seed,r.h,len(m)))
    for n,l in (('four-way',A),('ring 0 turns',B),('ring with turns',E)): l.sort(); print(n,len(l),*l[:12],sep='\n  ')
