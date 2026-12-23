"""Section 9 as a program (regions with a cycle): opening at three T-quads, Lemma 9.1, and Steps 1 to 9 if all three cuts are obstructed.
Own code; prog/region.py gives the data of a region, k, w, the search for a fair assignment, and the final check from the definitions.
usage: ring_new.py seed number     random abstract regions with a cycle"""
import sys, os, random, itertools
sys.dont_write_bytecode=True
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'prog'))
from collections import Counter
from region import *
import ring_regions as RR
CN=Counter()
class Level:
    """K_i: the ring is opened at the link by which it leaves the T-quad Q (side 3 in, side 1 out, third side p)"""
    def __init__(L,K,ring,j,turn):
        L.K=K; L.Q=Q=ring[j][0]; L.p=ring[j][4]; x=K.side[Q][1]; assert x[0]=='L'; L.minus=(Q,1); L.plus=(x[1],x[2])
        o=Region(); o.side=[list(s) for s in K.side]; o.blocks=K.blocks; o.exits=K.exits; o.side[Q][1]=o.side[x[1]][x[2]]=('X',); L.o=o
        T=L.T=Tracks(o); L.c1,L.c2,L.r=T.of[L.minus],T.of[L.plus],T.of[Q,L.p]; assert not T.selfcross and len(T.quads)==T.n-1 and Q in T.closed[L.r] and L.r in T.adj[L.c1] and (L.c1!=L.c2)==turn
        L.real={t:set(v) for t,v in T.adj.items()}
        for t in range(T.n): assert len(T.open[t])+len(T.closed[t])+(t==L.c1)+(t==L.c2)==2
        if turn:
            for b in (L.c1,L.r): T.adj[L.c2].add(b); T.adj[b].add(L.c2)
    def key(L,t): return 'c' if t in (L.c1,L.c2) else frozenset(s for s,u in L.T.of.items() if u==t)
def close(L,S,case,col=None):
    """Lemma 9.1"""
    K,Q,p=L.K,L.Q,L.p; NE,NW,SE,SW=(2,3,1,0) if p==2 else (1,0,2,3); so=(p+2)%4
    put=lambda i,c: S.__setitem__((Q,i),(c[i],c[(i+1)%4])); get=lambda i:{i:S[Q,i][0],(i+1)%4:S[Q,i][1]}
    new=S[L.plus][::-1]; new={1:new[0],2:new[1]}                                  # the colours of l+ at the corners 1, 2 of Q
    if case==1:
        W=get(3); m,=set(W.values())&set(new.values()); a,=set(W.values())-{m}; b,=set(new.values())-{m}; u,=set(range(4))-{m,a,b}
        at=[v for v,c in ((NW,W[NW]),(NE,new[NE])) if c==m]
        if at: v=random.choice(at); n={v:m,NW+NE-v:u}; s={SW:W[SW],SE:new[SE]}
        else: n={NW:a,NE:b}; s=random.choice(({SW:m,SE:u},{SW:u,SE:m}))
        put(1,new); put(p,n); put(so,s); x=K.side[Q][p]
        assert len(set(n.values()))==len(set(s.values()))==2 and n[NW]^n[NE]==col[L.r]+1
        if x[0]=='L': S.update(paint(L.o,L.T,col,(x[1],x[2]),S[Q,p][::-1],{Q}))
    else:
        old=get(1); assert set(old.values())==set(new.values())
        if old!=new: W=get(3); c3=old[NE]; put(1,new); put(so,{SW:W[SW],SE:c3}); CN['closed by (ii), exchanged']+=1
        else: CN['closed by (ii), fits']+=1
    got=verify(K,S); assert got[0]<=1 and got[1]==0,got; return S
def propR(K,ring,t,rng):
    n=len(ring); TQ=[j for j in range(n) if ring[j][1]=='T']; assert len(TQ)>=3 and all(ring[j][2]==3 for j in range(n)); CN['regions with a cycle']+=1
    if t==0:
        L=Level(K,ring,rng.choice(TQ),False); o=L.o; o.side[L.Q][1]=o.side[L.plus[0]][L.plus[1]]=('C',); col=Tracks(o).solve(range(L.T.n)); assert col is not None; CN['no turn']+=1
        return close(L,paint(o,L.T,col,(L.Q,1)),2)
    Ls=[Level(K,ring,j,True) for j in rng.sample(TQ,3)]; done=None; stuck=0
    for L in Ls:
        col=L.T.solve(range(L.T.n))
        if col is None: stuck+=1; assert t>=2; continue
        assert len({col[L.c1],col[L.c2],col[L.r]})==3; done=close(L,paint(L.o,L.T,col,(L.Q,1)),1,col); CN['closed by (i)']+=1
    CN['obstructed cuts among three: %d'%stuck]+=1
    if done is not None: return done
    # Steps 1 to 7: the four tracks
    Z=[]
    for L in Ls:
        T=L.T; z=T.minimal(); assert len(z)==4 and {L.c1,L.c2,L.r}<z; v,=z-{L.c1,L.c2,L.r}; L.v=v; assert len(L.real[v]&z)==1 and all(T.k(x,z)==T.w(x,z)==3 for x in z)
        for x in z: assert all(set(T.of[q,h] for h in (0,1))<=z for q in T.closed[x])
        l=[j for j in range(len(T.supp)) if T.even[j] and T.supp[j] and T.supp[j]<=z]; assert sorted(map(sorted,(T.supp[j] for j in l)))==sorted(sorted((v,x)) for x in z-{v}-L.real[v])
        CN['v on '+('r' if v in L.real[L.r] else "c'" if v in L.real[L.c1] else "c''")]+=1; Z.append(z)
    # Step 8 at level 1
    A=Ls[0]; T=Tracks(A.o); d=rng.sample(range(3),3); pre={}; where={}
    for i,L in enumerate(Ls):
        f=lambda t:{T.of[s] for s,u in L.T.of.items() if u==t}; a,b=rng.sample([x for x in range(3) if x!=d[i]],2)
        for ts,x in ((f(L.c1)|f(L.c2),d[i]),(f(L.r),a),(f(L.v),b)):
            for t_ in ts: assert t_ not in pre; pre[t_]=x; where[t_]=i
    V=frozenset(pre); assert len(V)==10 and T.fair(pre,V) and all(where[a]==where[b] for a in V for b in T.adj[a]&V)
    W=set(range(T.n)); hist=[]
    while W!=V: t_=next(x for x in sorted(W-V) if T.k(x,frozenset(W))<=2); W.discard(t_); hist.append(t_)
    col=T.putback(dict(pre),V,hist); assert T.fair(col,frozenset(range(T.n)))
    # Step 9
    S=paint(A.o,T,col,(A.Q,1)); x,y=S[A.minus],S[A.plus][::-1]; D=x[0]^y[0]; assert D==x[1]^y[1]; CN['three obstructed']+=1
    if D in (0,d[0]+1): CN['closing at Q_1']+=1; return close(A,S,2)
    J=Ls[d.index(D-1)]; CN['closing at another Q_j']+=1; cutl={(A.Q,1),A.plus,J.minus,J.plus}; part={J.Q}; st=[J.Q]
    while st:
        q=st.pop()
        for i in range(4):
            s=K.side[q][i]
            if s[0]=='L' and (q,i) not in cutl and s[1] not in part: part.add(s[1]); st.append(s[1])
    assert len({A.Q in part,A.plus[0] in part})==2 and J.plus[0] not in part
    for q in part:
        for i in range(4): S[q,i]=tuple(c^D for c in S[q,i])
    assert S[A.minus]==S[A.plus][::-1]; return close(J,S,2)
if __name__=='__main__':
    seed,N=int(sys.argv[1]),int(sys.argv[2]); rng=random.Random(seed); random.seed(seed); mx=0
    for it in range(N):
        K,ring,t=RR.make(rng)
        if len(K.side)>60: continue
        CN['turns %d'%t]+=1; propR(K,ring,t,rng); mx=max(mx,len(K.side))
    print('seed',seed,'largest number of quads',mx,'no assertion failed')
    for k in sorted(CN): print('  ',k,CN[k])
