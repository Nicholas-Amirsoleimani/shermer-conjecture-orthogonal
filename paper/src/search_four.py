"""regions with a four-way in real rooms, for figures 3 and 5: small, with fat quads"""
from figlib import *
import warnings
out=[]
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    rng=random.Random(seed); random.seed(seed)
    r=wheels.field(rng,2) if seed%3==0 else gen.rand(rng) if seed%3==1 else gen.boxes(rng,rng.randint(4,14),span=rng.choice((None,2,4)))
    if r is None or r.n>120: continue
    r=ranked(r)
    try: C=Cut(r,rng)
    except AssertionError: continue
    for j,m in enumerate(C.regions):
        fw=[q for q in m if C.deg[q]==4]
        if not fw or not 4<=len(m)<=7: continue
        P=[C.pt(v) for q in m for v in C.Q[q]]; mf=9
        for q in m:
            p=[C.pt(v) for v in C.Q[q]]
            for i in range(4):
                a,b,c=p[i-1],p[i],p[(i+1)%4]; ar=abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])); mf=min(mf,ar/max(math.dist(a,b),math.dist(b,c),math.dist(a,c))**2)
        ends=sum(C.adj[q][i] is not None and C.adj[q][i][0] not in m for q in m for i in range(4)); cl=sum(C.adj[q][i] is None for q in m for i in range(4))
        out.append((round(mf,3),seed,j,r.n,r.h,len(m),ends,cl))
out.sort(reverse=True); print(len(out),*out[:25],sep='\n')
