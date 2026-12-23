"""T6: Proposition R run as an algorithm on random regions with one cycle and arbitrary (also crossing) blocks; every claim of section 8 is asserted, the result is checked from the definitions."""
import sys, random, itertools
sys.dont_write_bytecode=True
from collections import Counter
from region import *
from tree_regions import arm, chain, lemma10, odd, ST
def vend(K,q,i,rng,dep):
    """close the track that leaves q through side i at a new quad N, crossed by a track with two exits"""
    a,b,_=chain(K,q,i,rng.choice((0,0,0,1)) if dep else 0,rng,dep,end=''); N=K.quad(); h=rng.randrange(4); K.link(a,b,N,h); e=[]
    for d in (1,3):
        x,y,_=chain(K,N,(h+d)%4,rng.choice((0,0,0,1)) if dep else 0,rng,dep); e.append(K.side[x][y][1])
    rng.shuffle(e); return e
def ends(K,q,i,rng,dep):
    x,y,_=chain(K,q,i,rng.choice((0,0,0,1)) if dep else 0,rng,dep); return K.side[x][y][1]
def make(rng):
    K=Region(); t=rng.choice((0,0,1,2,2,3,4,4,5,6,6,7,8)); dep=rng.choice((0,0,0,1,1,2)); tight=rng.random()<.75 and t>=2
    clo=rng.random()<.12
    port=[rng.choice(('prev','next')) for _ in range(t)]
    if clo and t: port[rng.randrange(t)]='none'
    nT=[0]*max(t,1); tot=rng.choice((4,4,4,6,6,8))
    for _ in range(tot): nT[rng.randrange(len(nT))]+=1
    ring=[]            # (quad, kind, entry side, exit side, third side or None, ring track index)
    seq=[]
    for h in range(max(t,1)):
        seq+=[('T',h)]*nT[h]
        if t: seq.append(('turn',h))
    for kind,h in seq:
        q=K.quad()
        if kind=='T': ring.append((q,'T',3,1,rng.choice((0,2)),h))
        else:
            x=rng.choice((0,2)); p={'prev':1,'next':(x+2)%4,'none':None}[port[h]]; ring.append((q,'turn',3,x,p,h))
    for i in range(len(ring)): a,b=ring[i],ring[(i+1)%len(ring)]; K.link(a[0],a[3],b[0],3)
    planted=[]; used=set()
    if not tight:
        for q,kind,e,x,p,h in ring:
            if p is not None: arm(K,q,p,rng,rng.choice((0,1,2,3)),force=True)
    else:
        # ends of ring track h: 'a' = at turn h-1 (port 'next'), 'z' = at turn h (port 'prev')
        E={}; todo=[]
        for q,kind,e,x,p,h in ring:
            if kind=='turn' and p is not None: E[(h+1)%t,'a'] if False else None; key=((h+1)%t,'a') if port[h]=='next' else (h,'z'); E[key]=(q,p)
        done=set(); Tq=[r for r in ring if r[1]=='T']; rng.shuffle(Tq); fin={}
        def openend(key):
            if key not in fin: fin[key]=('E',ends(K,*E[key],rng,dep))
            return fin[key][1] if fin[key][0]=='E' and fin[key][1] not in used else None
        def vat(key):
            if key not in fin: fin[key]=('V',vend(K,*E[key],rng,dep))
            return fin[key][1] if fin[key][0]=='V' and not set(fin[key][1])&used else None
        for q,kind,e,x,p,h in Tq:
            A,Z=(h,'a'),(h,'z'); r=rng.random()
            if r<.45 and A in E and Z in E:          # v crosses r
                if fin.get(A,('E',))[0]=='E' and fin.get(Z,('E',))[0]=='E':
                    a,z=openend(A),openend(Z)
                    if a is not None and z is not None:
                        v=vend(K,q,p,rng,dep); planted+=[(v[0],a),(v[1],z)]; used|={v[0],v[1],a,z}; continue
            elif r<.8 and A in E and Z in E:         # v crosses c' at its closed end beyond a turn
                if rng.random()<.5: A,Z=Z,A
                if fin.get(A,('E',))[0]=='E' and fin.get(Z,('V',))[0]=='V':
                    a=openend(A); v=vat(Z)
                    if a is not None and v is not None:
                        rr=ends(K,q,p,rng,dep); planted+=[(v[0],a),(v[1],rr)]; used|={v[0],v[1],a,rr}; continue
            elif t>=3:                               # v = the next ring track
                A1,Z1=((h+1)%t,'a'),((h+1)%t,'z')
                if A in E and Z not in E and A1 in E and Z1 in E and all(fin.get(u,('E',))[0]=='E' for u in (A,A1,Z1)):
                    a,b,c=openend(A),openend(A1),openend(Z1)
                    if None not in (a,b,c):
                        rr=ends(K,q,p,rng,dep); 
                        if rng.random()<.5: b,c=c,b
                        planted+=[(a,b),(c,rr)]; used|={a,b,c,rr}; continue
            if rng.random()<.5: ends(K,q,p,rng,dep)
            else: arm(K,q,p,rng,dep+1,force=True)
        for key in E:
            if key not in fin: (vend if rng.random()<.3 else ends)(K,*E[key],rng,dep)
        if rng.random()<.2: rng.shuffle(planted); planted=planted[:-1]
        used={e for p in planted for e in p}
    rest=[e for e in range(len(K.exits)) if e not in used]; rng.shuffle(rest); bl=[list(p) for p in planted]; ps=rng.choice(((2,),(2,2,2,4),(1,2,3,4,5,6)))
    while rest: k=min(len(rest),rng.choice(ps)); bl.append(rest[:k]); rest=rest[k:]
    if rng.random()<.15 and len(bl)>1: i,j=rng.sample(range(len(bl)),2); bl[i]=bl[i]+bl[j]; del bl[j]
    K.blocks=bl; assert sorted(e for B in bl for e in B)==list(range(len(K.exits)))
    for q in range(len(K.side)):
        o=[i for i in range(4) if K.side[q][i][0]!='C']; assert len(o)<4 and not(len(o)==2 and o[1]-o[0]==2)
    return K,ring,t
def qp(K,S,q,i):
    x=K.side[q][i]; return S[x[1],x[2]][::-1]
def closeT(K,T,col,Q,p):
    """Lemma 12 (i)"""
    x=K.side[Q][1]; S=paint(K,T,col,(x[1],x[2]),None,{Q}); n=p; l1,l2=qp(K,S,Q,(n-1)%4); r1,r2=qp(K,S,Q,(n+1)%4)
    m,=set((l1,l2))&set((r1,r2)); u,=set(range(4))-{l1,l2,r1,r2}
    if l2==m: th,cl=(m,u),(r2,l1)
    elif r1==m: th,cl=(u,m),(r2,l1)
    else: th,cl=(l2,r1),(m,u)
    S[Q,(n-1)%4]=(l1,l2); S[Q,(n+1)%4]=(r1,r2); S[Q,n]=th; S[Q,(n+2)%4]=cl; assert th[0]^th[1]==col[T.of[Q,n]]+1
    x=K.side[Q][n]
    if x[0]=='L': S.update(paint(K,T,col,(x[1],x[2]),th[::-1],{Q}))
    return S
def shift(K,T,col,Q,x):
    """turn Q with ring sides 3 and x: the colouring outside Q (main part) and the shift"""
    y=K.side[Q][3]; S=paint(K,T,col,(y[1],y[2]),None,{Q}); a,b=(x,3) if x==2 else (3,x)      # b=a+1 mod 4, common corner b
    A,B=qp(K,S,Q,a),qp(K,S,Q,b); return S,a,b,A,B,A[1]^B[0]
def closeturn(K,T,col,Q,x,p):
    S,a,b,A,B,D=shift(K,T,col,Q,x); q,xx=A; y,m=B; u,=set(range(4))-{q,xx,y,m}
    S[Q,a]=A; S[Q,b]=B; S[Q,(a+2)%4]=(m,u); S[Q,(b+2)%4]=(u,q)
    if p is not None:
        ring=a if p==(a+2)%4 else b
        assert set(S[Q,p])==set(range(4))-set(S[Q,ring]),'Lemma 12 (iii)'
        z=K.side[Q][p]
        if z[0]=='L': S.update(paint(K,T,col,(z[1],z[2]),S[Q,p][::-1],{Q}))
    return S
class Stuck: pass
def analyse(K,ring,Q,T,Z):
    """step 1 for a stuck set"""
    o=Stuck(); o.T=T; o.Z=Z; c1,c2,r=T.cut; assert {c1,c2,r}<=Z
    G={t:T.gadj[t]&Z for t in Z}; o.G=G; par={}
    def comps(N):
        out=[]; seen=set()
        for x in N:
            if x in seen: continue
            C={x}; st=[x]
            while st:
                for u in G[st.pop()]&N:
                    if u not in C: C.add(u); st.append(u)
            seen|=C; out.append(frozenset(C))
        return out
    o.quads=[(q,a,b) for q,a,b in T.quads if a in Z and b in Z]; e=len(o.quads); i=len(comps(Z)); z=sum(len(T.closed[t]) for t in Z)
    assert e==len(Z)-i; loss=(z-e)+sum(T.w(t,Z)-T.k(t,Z) for t in Z)+sum(T.k(t,Z)-3 for t in Z); assert loss==3-i and i in (2,3) and all(T.k(t,Z)>=3 for t in Z)
    o.loss=loss; o.rt={T.of[q[0],s] for q in ring if q[0]!=Q[0] for s in (3,q[3])}|{c1,c2}
    if i==2: assert o.rt<=Z; ST['stuck, whole ring']+=1
    else: ST['stuck, no loss']+=1
    o.hang={}; o.rt0=o.rt; 
    for C in comps(Z-o.rt):
        zc=sum(len(T.closed[t]) for t in C); assert zc==len(C)-1 and all(T.k(t,Z)==T.w(t,Z)==3 for t in C)
        if r in C: o.Cr=C; assert C==Z&armof(K,T,Q); continue
        N=[q for q,a,b in T.quads if (a in C and b in o.rt&Z) or (b in C and a in o.rt&Z)]; assert len(N)==1; N=N[0]; ct=[t for t in T.of_quad(N) if t in o.rt][0]; assert N in T.closed[ct] and all(N not in T.closed[t] for t in C)
        assert N not in o.hang; o.hang[N]=C
        ST['a hanging component']+=1
    for Q2 in ring:
        if Q2[1]=='T' and Q2[0]!=Q[0]: assert not (Z&armof(K,T,Q2)),'arm of another T-quad'
    # step 2
    c=[j for j in range(len(T.supp)) if T.even[j] and T.supp[j] and T.supp[j]<=Z and T.supp[j]&o.Cr and T.supp[j]-o.Cr]; assert c,'step 2'
    o.B=random.choice(c); o.y=random.choice(sorted(T.supp[o.B]-o.Cr))
    if o.y in o.rt: o.o=('E',[e for e in T.open[o.y] if e in K.blocks[o.B]][0])
    else: o.o=('C',[N for N,C in o.hang.items() if o.y in C][0])
    return o
def armof(K,T,Q):
    q0,p=Q[0],Q[4]; out={T.of[q0,p]}; x=K.side[q0][p]
    if x[0]!='L': return out
    st=[(x[1],q0)]
    while st:
        q,f=st.pop(); out|={T.of[q,0],T.of[q,1]}
        for i in range(4):
            y=K.side[q][i]
            if y[0]=='L' and y[1]!=f: st.append((y[1],q))
    return out
Tracks.of_quad=lambda T,q:(T.of[q,0],T.of[q,1])
def key(T,t): return frozenset(s for s,x in T.of.items() if x==t)      # the sides of a track, to compare different cuts
def has_end(o,e):
    """does Z contain the ring track with this end? and has it a loss there?"""
    T=o.T
    if e[0]=='E':
        t=T.track_of_exit[e[1]]
        if t not in o.Z: return False,None
        j=[j for j,B in enumerate(T.K.blocks) if e[1] in B][0]; return True,not(T.even[j] and t in T.supp[j] and T.supp[j]<=o.Z)
    t=[t for t in T.of_quad(e[1]) if t in o.rt]
    if not t or t[0] not in o.Z: return False,None
    return True,e[1] not in o.hang
def propR(K,ring,t,rng):
    TQ=[r for r in ring if r[1]=='T']; assert len(TQ)>=3
    if t==0:
        T=Tracks(K); c=T.of[ring[0][0],3]; assert not T.open[c] and not T.closed[c]; sealed(T,{c}); z,a,b=rng.sample(range(3),3); R=[T.of[q[0],0] for q in ring]; assert set(R)==T.adj[c] and len(R)%2==0
        res=lemma10(T,{c},{c:z},c,R,a,b,rng)
        if res[0]=='A': ST['t=0 A']+=1; col=res[1]; want=(0,0)
        else:
            ST['t=0 B']+=1; _,L,fin=res; cR={}; j0=rng.choice(L)
            for j in L:
                if j!=j0: cR.update(odd(T.supp[j],a,b,rng))
            S0=sorted(T.supp[j0]); k=rng.choice(range(0,len(S0)+1,2)); x=set(rng.sample(S0,k)); cR.update({r:a if r in x else b for r in S0}); col=fin(cR); want=(0,1)
        S=paint(K,T,col,(ring[0][0],3)); got=verify(K,S); assert got[0]==0 and got[1]<=want[1]; return S
    T=Tracks(K)
    if t>=2 and any(r[1]=='turn' and r[4] is None for r in ring):
        ST['t>=2 closed turn']+=1; col=T.solve(range(T.n)); assert col is not None,'counting'; Q=rng.choice([r for r in ring if r[1]=='turn' and r[4] is None]); S=closeturn(K,T,col,Q[0],Q[3],None); got=verify(K,S); assert got[1]==0 and got[0]<=1; return S
    qs=TQ if t>=2 else [rng.choice(TQ)]; st=[]
    if len(qs)>6: qs=rng.sample(qs,6)
    ok=0
    for Q in qs:
        TV=Tracks(K,cut=Q[0],w=3,n=Q[4]); col=TV.solve(range(TV.n))
        if col is not None:
            ok+=1; S=closeT(K,TV,col,Q[0],Q[4]); got=verify(K,S); assert got==(1,0),got; last=S
        else:
            assert t>=2,'t=1'; Z=TV.minimal(); st.append((Q,analyse(K,ring,Q,TV,Z)))
    ST['t=1' if t==1 else 't>=2']+=1; ST['number of stuck T-quads %d%s'%(len(st),' (all)' if not ok else '')]+=1
    for (Q,o),(Q2,o2) in itertools.permutations(st,2):
        for N in o.hang:
            if N in o2.hang: ST['two sets at one end']+=1; assert {key(o.T,t) for t in o.hang[N]}=={key(o2.T,t) for t in o2.hang[N]}
        h,l=has_end(o2,o.o); h0,l0=has_end(o,o.o); assert h0 and not l0
        if h: ST['loss at the foreign end']+=1; assert l,'loss'
        assert o.o!=o2.o
    if len(st)<3:
        return last
    ST['three stuck']+=1; st=rng.sample(st,3); D=set(); col={}; U=[]; axes=rng.sample(range(3),3)
    for (Q,o),ax in zip(st,axes):
        T1=o.T; c1,c2,r=T1.cut; assert o.loss==0 and len(o.Z)==4; v,=o.Z-{c1,c2,r}; f=lambda t:T.of[next(iter(key(T1,t)))]
        assert f(c1)==f(c2); u=(f(c1),T.of[Q[0],Q[4]],f(v)); assert len(set(u))==3; U.append(u); a,b=[x for x in range(3) if x!=ax]; 
        if rng.random()<.5: a,b=b,a
        col.update({u[0]:ax,u[1]:a,u[2]:b})
        ST["v is a ring track" if v in o.rt else "v crosses r" if v in T1.gadj[r] else "v crosses c"]+=1
    assert len(col)==9
    for x,y in itertools.combinations(U,2): assert not any(b in T.adj[a] for a in x for b in y)
    sealed(T,set(col)); full=T.solve(range(T.n),pre=col); assert full is not None,'Lemma 6'; assert all(T.ok(j,full,frozenset(range(T.n))) for j in range(len(T.supp)))
    turns=[r for r in ring if r[1]=='turn']; Ds={shift(K,T,full,r[0],r[3])[5] for r in turns}; assert len(Ds)==1; d=Ds.pop(); ST['shift %d'%(d>0)]+=1
    if d==0: Q=rng.choice(turns)
    else:
        c=U[axes.index(d-1)][0]; assert full[c]==d-1; Q=rng.choice([r for r in turns if T.of[r[0],r[4]]==c])
    S=closeturn(K,T,full,Q[0],Q[3],Q[4]); got=verify(K,S); assert got==(1 if d else 0,0),got; return S
def main(seed,N):
    rng=random.Random(seed); random.seed(seed); mx=0
    for it in range(N):
        K,ring,t=make(rng)
        if len(K.side)>60: continue
        ST['turns %d'%t]+=1; propR(K,ring,t,rng); ST['regions']+=1; mx=max(mx,len(K.side))
    print('seed',seed,'largest number of quads',mx)
    for k in sorted(ST): print('  ',k,ST[k])
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]))
