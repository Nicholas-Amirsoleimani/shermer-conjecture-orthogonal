"""Section 2 as a program: the sweep with chains, exactly as in the text (own code, whole numbers). Every claim of the section is asserted:
(M), (a)-(d), (C1), (C2), chains without common posts, convexity, and at the end links, fans, connected dual graph, Euler count.
usage: sweep.py first last   (seeds) ; keeps the states at ceilings for the figure"""
from figlib import *
def sweep(r,keep=None):
    X,Y=r.gx,r.gy; n=r.n; black=r.black; V=[v for v in range(n) if not black[v]]                       # post E = its white corner; bl(E) = next corner
    bl={E:r.nx[E] for E in V}; x={E:X[E] for E in V}; at={bl[E]:E for E in V}
    pair={b:r.nx[b] for b in range(n) if black[b]}; quads=[]; chains=[]                                  # pairing black -> white
    up=lambda v: Y[r.pv[v] if black[v] else r.nx[v]]>Y[v]                                               # the post at v goes up from v
    edge=lambda C,i:(bl[C[i-1]],C[i])                                                                   # e_i, white corner = post
    def corners(C): return [v for i in range(1,len(C)) for v in edge(C,i)]
    def top(C):
        """index of the top edge, or None"""
        for i in range(1,len(C)):
            a,b=edge(C,i); o=[v for j in range(1,len(C)) if j!=i for v in edge(C,j)]
            if all(min(Y[a],Y[b])>Y[v] for v in o) and (Y[a]==Y[b] or (Y[b]>Y[a] and i==len(C)-1) or (Y[b]<Y[a] and i==1)): return i
    def M(C): return all(x[a]<x[b] for a,b in zip(C,C[1:])) and all(top(C[i:j+1]) for i in range(len(C)) for j in range(i+1,len(C)))
    cr=lambda a,b,c:(X[b]-X[a])*(Y[c]-Y[a])-(Y[b]-Y[a])*(X[c]-X[a])
    def lemma(J,E,G,first=False):
        c,d=bl[E],G; low=[v for v in corners(J)]
        assert M(J) and all(min(Y[c],Y[d])>Y[v] for v in low); assert E==J[-1] or (x[E]<x[J[-1]] and up(c)); assert G==J[0] or (x[G]>x[J[0]] and up(d))
        assert (Y[c]==Y[d] and x[G]<x[E]) or (Y[c]<Y[d] and E==J[-1]) or (Y[d]<Y[c] and G==J[0]); assert pair[c]==d and all(pair[a]==b for a,b in (edge(J,i) for i in range(1,len(J))))
        if x[E]==x[G]: assert E==G and len(J)==1; return []
        if x[E]<x[G]: C=J+[G] if Y[c]<Y[d] else [E]+J; assert M(C); return [C]
        i=top(J); a,b=edge(J,i); assert all(cr(*t)>0 for t in ((a,b,c),(b,c,d),(c,d,a),(d,a,b))); quads.append((a,b,c,d)); pair[a]=d; pair[c]=b
        return lemma(J[:i],J[i-1],G)+lemma(J[i:],E,J[i])
    for s in sorted((b for b in range(n) if black[b]),key=lambda b:Y[b]):
        E,G=at[s],r.nx[s]; h=Y[s]
        if x[E]<x[G]:
            A=[C for C in chains if C[-1]==E]; B=[C for C in chains if C[0]==G]; assert len(A)==(not up(s)) and len(B)==(not up(G)); chains=[C for C in chains if C not in A+B]+[(A[0] if A else [E])+(B[0] if B else [G])]
        else:
            m=(x[G]+x[E])/2; J,=[C for C in chains if x[C[0]]<m<x[C[-1]]]; chains.remove(J)
            if keep is not None: keep.append(dict(E=E,G=G,J=list(J),pair=dict(pair),chains=[list(C) for C in chains],h=h,top=top(J) if len(J)>1 else None))
            new=lemma(J,E,G); assert {(C[0],C[-1]) for C in new}=={(J[0],G)}*(G!=J[0])|{(E,J[-1])}*(E!=J[-1]) if False else {(C[0],C[-1]) for C in new}==({(J[0],G)} if G!=J[0] else set())|({(E,J[-1])} if E!=J[-1] else set()); chains+=new
        P9=[p for C in chains for p in C]; assert len(P9)==len(set(P9)) and all(M(C) for C in chains) and all(Y[v]<=h for C in chains for v in corners(C))
        up_iv=[]; t=h+.5; cut=sorted((x[E9],E9) for E9 in V if min(Y[E9],Y[bl[E9]])<t<max(Y[E9],Y[bl[E9]])); assert all((Y[bl[e]]>Y[e])==(i%2==1) for i,(_,e) in enumerate(cut)); assert {(cut[i][1],cut[i+1][1]) for i in range(0,len(cut),2)}=={(C[0],C[-1]) for C in chains}
        rest=set(pair.items())-{(b,r.nx[b]) for b in range(n) if black[b] and Y[b]>h}-{edge(C,i) for C in chains for i in range(1,len(C))}; assert all(at[b]==w for b,w in rest)
    assert not chains and all(at[b]==w for b,w in pair.items()); return quads
def check(r,quads):
    """links and fans, connected dual graph, count"""
    side={}
    for q,Q in enumerate(quads):
        for i in range(4): side.setdefault(frozenset((Q[i],Q[(i+1)%4])),[]).append(q)
    walls={frozenset((v,r.nx[v])) for v in range(r.n)}; assert all(len(side[s])==(1 if s in walls else 2) for s in side) and walls<=set(side)
    link=[s for s in side if s not in walls]; n,q=r.n,len(quads); assert q==n//2+r.h-1 and len(link)-q+1==r.h
    par=list(range(q))
    def f(a):
        while par[a]!=a: a=par[a]
        return a
    for s in link: a,b=side[s]; par[f(a)]=f(b)
    assert len({f(a) for a in range(q)})==1
    for v in range(n):                                                                                  # fan: from the wall that leaves v round to the other wall
        at=[(Q[(Q.index(v)+1)%4],Q[Q.index(v)-1]) for Q in quads if v in Q]; nxt=dict(at); a=r.nx[v]; c=0
        while a!=r.pv[v]: a=nxt[a]; c+=1
        assert c==len(at)
    ar=lambda P:sum(P[i-1][0]*P[i][1]-P[i][0]*P[i-1][1] for i in range(len(P))); b0=0; tot=0
    for cu in r.curves: tot+=ar([(r.gx[b0+i],r.gy[b0+i]) for i in range(len(cu))]); b0+=len(cu)
    assert sum(ar([(r.gx[v],r.gy[v]) for v in Q]) for Q in quads)==tot
if __name__=='__main__':
    n=0; mx=(0,0)
    for seed in range(int(sys.argv[1]),int(sys.argv[2])):
        rng=random.Random(seed); random.seed(seed); r=None
        if seed%3==0: r=gen.boxes(rng,rng.randint(2,17),span=rng.choice((None,2,4)))
        elif seed%3==1: r=gen.cells_room(gen.blob(rng,rng.randint(4,12),rng.randint(4,12),rng.randint(3,60)),rng)
        else: r=gen.rand(rng)
        if r is None: continue
        r=ranked(r); check(r,sweep(r)); n+=1; mx=(max(mx[0],r.n),max(mx[1],r.h))
    print(n,'rooms, all claims hold; largest n, h:',mx)
