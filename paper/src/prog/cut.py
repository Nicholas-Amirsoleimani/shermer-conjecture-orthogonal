"""T1: Lubiw's cutting in general position, as in PROOF.md section 1. Exact (Fractions only where a slanted edge is met).
Every claim of the proof is asserted: c lies on a ceiling, y(d) >= y(c), A is a rectangle between vertical edges, hull inside, the rest is again a slanted room (L2), (L3)."""
import sys, random
from fractions import Fraction as Fr
sys.dont_write_bytecode=True
from geom import *
def cutting(r,check=True,rng=None):
    X,Y=r.gx,r.gy; n=r.n; nx=list(r.nx); pv=list(r.pv)          # boundary walk, room on the left; slanted edge leaves a black corner
    alive=set(range(n)); quads=[]; black=r.black
    def slanted(): return [i for i in alive if black[i]]         # edge i -> nx[i]
    def isfloor(i): return X[nx[i]]>X[i]
    area=lambda a,b,c:(X[b]-X[a])*(Y[c]-Y[a])-(Y[b]-Y[a])*(X[c]-X[a])
    def xat(i,t):                                                 # x of the edge i -> nx[i] at height t (non-horizontal)
        j=nx[i]; return X[i] if X[i]==X[j] else X[i]+Fr((X[j]-X[i])*(t-Y[i]),Y[j]-Y[i])
    def chord(x,t):
        """horizontal chord at height t (no corner there) through or beside x: nearest edges left and right"""
        L=R=None
        for i in alive:
            j=nx[i]
            if min(Y[i],Y[j])<t<max(Y[i],Y[j]):
                z=xat(i,t)
                if z<x and (L is None or z>L[0]): L=(z,i)
                if z>x and (R is None or z<R[0]): R=(z,i)
                assert z!=x
        return L,R
    while alive:
        fl=[i for i in slanted() if isfloor(i)]; assert fl
        up=lambda i: max(Y[i],Y[nx[i]])
        top=max(up(i) for i in fl); f=[i for i in fl if up(i)==top]; f=(rng or random).choice(f)
        al,ar=f,nx[f]; b=al if Y[al]>=Y[ar] else ar; a=ar if b==al else al
        hs=sorted({Y[i] for i in alive})
        # a point just above b inside the room
        k=hs.index(Y[b]); t=Fr(hs[k]+hs[k+1],2) if k+1<len(hs) else None; assert t is not None
        if Y[a]==Y[b]: x0=Fr(X[a]+X[b],2)
        else:                                                     # (L2): the vertical edge at b goes up
            v=pv[b] if black[b] else nx[b]; assert X[v]==X[b] and Y[v]>Y[b],'L2'
            x0=None
        def chord_at(t):
            if x0 is not None: return chord(x0,t)
            inside=X[b]-Fr(1,10**6) if b==ar else X[b]+Fr(1,10**6)
            return chord(inside,t)
        L,R=chord_at(t); lam,rho=L[0],R[0]; eL,eR=L[1],R[1]
        for e in (eL,eR): assert X[e]==X[nx[e]],'side of A not vertical'
        # first corner on the closed chord
        c=None
        for h in hs[k+1:]:
            on=[i for i in alive if Y[i]==h and lam<=X[i]<=rho]
            # corners seen on the chord at height h: chord is still the rectangle, all of them count
            if on: c=on; break
        assert c
        cs=c; c=c[0]; i=c if black[c] else pv[c]; assert not isfloor(i),'c on a floor'
        cr,cl=i,nx[i]                                             # ceiling directed to the left
        assert all(v in (cr,cl) for v in cs)
        if len(cs)==1: d=cl if c==cr else cr
        else: c,d=cr,cl
        assert Y[d]>=Y[c],'d lower than c'
        q=(al,ar,cr,cl)
        assert all(area(q[i],q[(i+1)%4],q[(i+2)%4])>0 for i in range(4)),'not convex'
        assert all(lam<=X[v]<=rho for v in q),'corner outside the strip'
        if check:
            for v in alive:
                if v not in q: assert not all(area(q[i],q[(i+1)%4],v)>=0 for i in range(4)),'corner in quad'
        quads.append(q)
        # remove the quad: new edges cl -> al ... boundary: the rest on the left side of Q sees  al' : pv..  
        # old: .. -> al -> ar -> ..   and .. -> cr -> cl -> ..  ; new: .. -> al ... becomes  pv(al)->al ->(new) cl -> nx(cl)  and  pv(cr)->cr->ar->nx(ar)
        A,B=nx[ar],nx[cl]
        if B==al: alive-= {al,cl}                                 # left side of Q is a vertical edge
        else: nx[al]=cl; pv[cl]=al
        if A==cr: alive-= {ar,cr}
        else: nx[cr]=ar; pv[ar]=cr
        if check: check_rest(X,Y,nx,pv,alive,black,xat)
    return quads
def check_rest(X,Y,nx,pv,alive,black,xat):
    for i in alive:
        j=nx[i]
        if not black[i]: assert X[i]==X[j]; continue
        assert X[i]!=X[j]; fl=X[j]>X[i]
        if Y[i]==Y[j]: continue
        hi,lo=(i,j) if Y[i]>Y[j] else (j,i); v=hi if fl else lo; w=pv[v] if v==i else nx[v]
        assert X[w]==X[v] and ((Y[w]>Y[v]) if fl else (Y[w]<Y[v])),'L2 broken'
        # (L3): no corner in the shadow
        for c in alive:
            if c in (i,j) or not min(Y[i],Y[j])<Y[c]<max(Y[i],Y[j]): continue
            t=Y[c]; z=xat(i,t); left=(fl==(Y[j]>Y[i])) if fl else (Y[i]<Y[j]) 
            # side of the room beside the edge: left of direction i->j
            dx,dy=X[j]-X[i],Y[j]-Y[i]; left=dy>0                  # the room is to the left of the direction; at a rising edge it is on the side of smaller x
            if left and X[c]<z or (not left) and X[c]>z:
                # is there an edge strictly between c and z on this height?
                lo,hi=(X[c],z) if left else (z,X[c]); blocked=False
                for k in alive:
                    m=nx[k]
                    if k==i: continue
                    if Y[k]==Y[m]==t:
                        if min(X[k],X[m])<hi and max(X[k],X[m])>lo: blocked=True
                    elif min(Y[k],Y[m])<=t<=max(Y[k],Y[m]) and Y[k]!=Y[m]:
                        u=xat(k,t)
                        if lo<u<hi: blocked=True
                assert blocked,('L3 broken',i,j,c)
def check_cutting(r,Q):
    X,Y=r.gx,r.gy; n,nx=r.n,r.nx
    ar=lambda a,b,c:(X[b]-X[a])*(Y[c]-Y[a])-(Y[b]-Y[a])*(X[c]-X[a])
    assert len(Q)==n//2+r.h-1
    side={}; tot=0
    for k,q in enumerate(Q):
        assert len(set(q))==4 and [r.black[v] for v in q]==[True,False,True,False]
        assert all(ar(q[i],q[(i+1)%4],q[(i+2)%4])>0 for i in range(4))
        for i in range(4):
            e=(q[i],q[(i+1)%4]); assert e not in side; side[e]=(k,i)
        tot+=ar(q[0],q[1],q[2])+ar(q[0],q[2],q[3])
        for v in range(n): assert v in q or not all(ar(q[i],q[(i+1)%4],v)>=0 for i in range(4))
    assert tot==r.area2(X,Y)
    links={}
    for i in range(n): assert (i,nx[i]) in side
    for (a,b),kp in side.items():
        if nx[a]==b: continue
        assert (b,a) in side
        for i in range(n):
            j=nx[i]; assert not (len({a,b,i,j})==4 and ar(a,b,i)*ar(a,b,j)<0 and ar(i,j,a)*ar(i,j,b)<0)
        links[kp]=side[(b,a)]
    return links
if __name__=='__main__':
    import gen; seed,N=int(sys.argv[1]),int(sys.argv[2]); rng=random.Random(seed); done=0; nm=hm=0
    while done<N:
        r=gen.rand(rng)
        if r is None: continue
        if r.n>130: continue
        Q=cutting(r); check_cutting(r,Q); done+=1; nm=max(nm,r.n); hm=max(hm,r.h)
    print('cut.py seed',seed,'rooms',done,'max n',nm,'max h',hm,'no assertion failed')
