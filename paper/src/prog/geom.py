"""Rooms with horizontal and vertical walls, own code.
Room: closed wall curves, room on the LEFT of every directed wall (outer curve counterclockwise, pillars clockwise), whole-number coordinates.
Several walls may lie on one line; then ranks (tie-breaks) give a room in general position (part 1, section 5)."""
import random
class Bad(Exception): pass
class Room:
    def __init__(s,curves,rng=None,tie=None):
        """tie: optional (list for vertical walls, list for horizontal walls) of tie-break numbers per corner index; otherwise random."""
        s.curves=[list(map(tuple,c)) for c in curves]; s.h=len(curves)-1
        s.x=[];s.y=[];s.nx=[];s.pv=[]
        for c in s.curves:
            b=len(s.x);m=len(c); assert m>=4 and m%2==0
            for i,(x,y) in enumerate(c): s.x.append(x); s.y.append(y); s.nx.append(b+(i+1)%m); s.pv.append(b+(i-1)%m)
        n=s.n=len(s.x)
        s.black=[s.y[s.nx[i]]==s.y[i] for i in range(n)]            # wall that leaves the corner is horizontal
        for i in range(n):
            j=s.nx[i]; assert (s.x[i]==s.x[j])!=(s.y[i]==s.y[j]); assert s.black[i]!=s.black[j]
        rng=rng or random
        # ranks: one per vertical wall / horizontal wall, order of the coordinates, ties broken at random
        vw=[i for i in range(n) if not s.black[i]]; hw=[i for i in range(n) if s.black[i]]
        tv={i:(tie[0][i] if tie else rng.random()) for i in vw}; th={i:(tie[1][i] if tie else rng.random()) for i in hw}
        s.X=[0]*n; s.Y=[0]*n
        s.general=len({s.x[i] for i in vw})==len(vw) and len({s.y[i] for i in hw})==len(hw)
        for r,i in enumerate(sorted(vw,key=lambda i:(s.x[i],tv[i]))): s.X[i]=s.X[s.nx[i]]=r
        for r,i in enumerate(sorted(hw,key=lambda i:(s.y[i],th[i]))): s.Y[i]=s.Y[s.nx[i]]=r
        s.reflex=[]
        for v in range(n):
            a,b=s.pv[v],s.nx[v]; t=(s.x[v]-s.x[a])*(s.y[b]-s.y[v])-(s.y[v]-s.y[a])*(s.x[b]-s.x[v]); assert t; s.reflex.append(t<0)
        assert sum(-1 if r else 1 for r in s.reflex)==4-4*s.h,'turning numbers'
        # a true small move of the walls: coordinates scaled, rank added (walls on one line get different places)
        M=8*n; s.M=M
        if s.general: s.gx,s.gy=list(s.x),list(s.y)
        else: s.gx=[M*s.x[i]+s.X[i] for i in range(n)]; s.gy=[M*s.y[i]+s.Y[i] for i in range(n)]
    def area2(s,X=None,Y=None):
        X=X or s.x; Y=Y or s.y; return sum(X[i]*Y[s.nx[i]]-X[s.nx[i]]*Y[i] for i in range(s.n))
    def valid(s):
        """wall curves simple, disjoint (closed walls meet only at common corners), pillars inside, not nested"""
        H=[(min(s.x[i],s.x[s.nx[i]]),max(s.x[i],s.x[s.nx[i]]),s.y[i],i) for i in range(s.n) if s.black[i]]
        V=[(min(s.y[i],s.y[s.nx[i]]),max(s.y[i],s.y[s.nx[i]]),s.x[i],i) for i in range(s.n) if not s.black[i]]
        for a,b,y,i in H:
            for c,d,x,j in V:
                if a<=x<=b and c<=y<=d and not (s.nx[i]==j or s.nx[j]==i): return False
        for L in (H,V):
            by={}
            for a,b,y,i in L: by.setdefault(y,[]).append((a,b))
            for I in by.values():
                I.sort()
                if any(I[k][1]>=I[k+1][0] for k in range(len(I)-1)): return False
        A=[sum(p[0]*q[1]-q[0]*p[1] for p,q in zip(c,c[1:]+c[:1])) for c in s.curves]
        if A[0]<=0 or any(a>=0 for a in A[1:]): return False
        def inside(p,c):
            w=False
            for (x1,y1),(x2,y2) in zip(c,c[1:]+c[:1]):
                if x1==x2 and x1>p[0] and min(y1,y2)<=p[1]<max(y1,y2): w=not w
            return w
        for k,c in enumerate(s.curves[1:],1):
            if not inside(c[0],s.curves[0]): return False
            if any(inside(c[0],d) for l,d in enumerate(s.curves[1:],1) if l!=k): return False
        return True
def from_cells(cells):
    """cells: set of (x,y) floor squares, connected, no two squares touching only at a corner -> curves"""
    nxt={}
    for (x,y) in cells:
        if (x,y-1) not in cells: nxt[(x,y),(1,0)]=1
        if (x+1,y) not in cells: nxt[(x+1,y),(0,1)]=1
        if (x,y+1) not in cells: nxt[(x+1,y+1),(-1,0)]=1
        if (x-1,y) not in cells: nxt[(x,y+1),(0,-1)]=1
    start={}
    for (p,d) in nxt:
        if p in start: raise Bad('pinch')
        start[p]=d
    left=dict(start); curves=[]
    while left:
        p0=min(left); p=p0; c=[]; last=None
        while p in left:
            d=left.pop(p); c.append((p,d)); p=(p[0]+d[0],p[1]+d[1])
        assert p==p0
        cc=[p for k,(p,d) in enumerate(c) if c[k-1][1]!=d]; curves.append(cc)
    A=[sum(p[0]*q[1]-q[0]*p[1] for p,q in zip(c,c[1:]+c[:1])) for c in curves]
    out=[c for a,c in zip(A,curves) if a>0]; ho=[c for a,c in zip(A,curves) if a<0]
    if len(out)!=1: raise Bad('not connected')
    return out+ho
def respace(room,rng,big=6):
    """same order of all walls (ties broken as in the ranks), new random distances: a room in general position"""
    kx=sorted(set(room.X)); ky=sorted(set(room.Y)); mode=rng.random()
    def steps(k):
        t=0;o={}
        for v in k: t+=(1 if mode<.2 else rng.randint(1,big) if mode<.7 else int(1.0+rng.paretovariate(.7))%200+1); o[v]=t
        return o
    ox,oy=steps(kx),steps(ky); c=[];b=0
    for cu in room.curves: c.append([(ox[room.X[b+i]],oy[room.Y[b+i]]) for i in range(len(cu))]); b+=len(cu)
    r=Room(c); assert r.general and r.X==room.X and r.Y==room.Y
    return r
