"""T7: the whole proof as an algorithm on real rooms: cutting (section 1), the induction of section 4 with Propositions T and R, Lemma 3 for the corridors;
the colouring is checked from the definitions, then floor((n+h)/4) guards are read off."""
import sys, random, itertools
sys.dont_write_bytecode=True
from collections import Counter
from region import *
import tree_regions as TR, ring_regions as RR, cut, gen, wheels
from geom import *
CT=Counter(); PERM=list(itertools.permutations(range(4))); dot=lambda u,v:sum(x*y for x,y in zip(u,v)); neg=lambda v:tuple(-x for x in v)
def linear(s): return all(s[a]^s[b]^s[c]^s[a^b^c]==0 for a in range(4) for b in range(4) for c in range(4))
assert all(linear(s) for s in PERM)
sg=lambda S,b,q,i: vec(S[q,i]) if (i+b[q])%2==0 else neg(vec(S[q,i]))
def count(S,qs):
    n=0
    for q in qs:
        s=[S[q,i] for i in range(4)]; assert {c for p in s for c in p}=={0,1,2,3} and all(p[0]!=p[1] for p in s); n+=sum(s[i][0]!=s[i-1][1] for i in range(4))
    return n
def last(A,B):
    """Lemma 3, m = 1: corners 1,2 on the link with colours A, corners 3,4 with B; returns wall pairs (2,3), (4,1)"""
    x1,x2=A; x3,x4=B; mis=sorted(set(range(4))-set(A)-set(B))
    if not mis: return (x2,x3),(x4,x1)
    if len(mis)==1:
        m=mis[0]
        if x4!=x1: return (m,x3),(x4,x1)
        return (x2,x3),(x4,m)
    return (mis[0],x3),(x4,mis[1])
def corridor(S,chain,p,pp,rng):
    """chain = [(quad, entry side)]; p, pp = coloured end sides"""
    pair=S[p][::-1]
    for q,i in chain[:-1]:
        x,y=pair; o=rng.choice([d for d in (1,2,3) if d!=x^y]); c={i:x,(i+1)%4:y,(i+2)%4:y^o,(i+3)%4:x^o}
        for h in range(4): S[q,h]=(c[h],c[(h+1)%4])
        pair=S[q,(i+2)%4][::-1]
    q,i=chain[-1]; B=S[pp][::-1]; S[q,i]=pair; S[q,(i+2)%4]=B; S[q,(i+1)%4],S[q,(i+3)%4]=last(pair,B)
def region(adj,mem,far,rng):
    """the Region object of K, with the sides of ring quads turned so that the ring enters through side 3; far: exit -> block key"""
    ms=set(mem); inner=sum(1 for q in mem for a in adj[q] if a and a[0] in ms)//2; h=inner-len(mem)+1; assert h in (0,1)
    rot={q:0 for q in mem}; ring=[]; fw=[q for q in mem if all(adj[q])]
    if h:
        live=set(mem); ch=True; assert not fw
        while ch:
            ch=False
            for q in list(live):
                if sum(a is not None and a[0] in live for a in adj[q])<=1: live.discard(q); ch=True
        q0=min(live); q=q0; pin=[p for p in range(4) if adj[q][p] and adj[q][p][0] in live][0]
        while True:
            po=[p for p in range(4) if p!=pin and adj[q][p] and adj[q][p][0] in live]; assert len(po)==1; rot[q]=(pin-3)%4; ring.append((q,(po[0]-rot[q])%4)); q,pin=adj[q][po[0]]
            if q==q0: break
    assert len(fw)<=1; idx={q:j for j,q in enumerate(mem)}; K=Region(); bl={}; ex=[]
    for q in mem: K.quad()
    for q in mem:
        for i in range(4):
            a=adj[q][(i+rot[q])%4]
            if a is None: continue
            if a[0] in ms: K.side[idx[q]][i]=('L',idx[a[0]],(a[1]-rot[a[0]])%4)
            else: K.exit(idx[q],i); e=(q,(i+rot[q])%4); ex.append(e); bl.setdefault(far[e],[]).append(len(ex)-1)
    K.blocks=list(bl.values())
    if h==0:
        X=idx[fw[0]] if fw else 0; od=TR.order(K,X); pos={e:i for i,e in enumerate(od)}; assert TR.noncross(K.blocks,pos),'blocks cross'
        if fw: CT['region T, four-way']+=1; T,col=TR.propT(K,X,pos,rng)
        else: CT['region T, no four-way']+=1; T=Tracks(K); col=T.solve(range(T.n)); assert col is not None
        S=paint(K,T,col,(X,0)); assert verify(K,S)==(0,0)
    else:
        rg=[]; t=0
        for q,x in ring:
            o=[i for i in range(4) if K.side[idx[q]][i][0]!='C' and i not in (3,x)]; assert len(o)<=1
            if x==1: assert len(o)==1; rg.append((idx[q],'T',3,1,o[0],0))
            else: t+=1; rg.append((idx[q],'turn',3,x,o[0] if o else None,0))
        CT['region R']+=1; CT['region R, turns %d'%t]+=1; assert sum(r[1]=='T' for r in rg)>=3; S=RR.propR(K,rg,t,rng); assert S is not None; v=verify(K,S); assert sum(v)<=1
    return {(q,(i+rot[q])%4):S[idx[q],i] for q in mem for i in range(4)},h
def solve(adj,b,rng):
    """adj: quad -> [(quad,side) or None]*4, connected, in the class C; returns a colouring with at most h breaks"""
    N=len(adj); H=sum(a is not None for q in adj for a in adj[q])//2-N+1; CT['complexes']+=1
    st=lambda q: sum(a is not None for a in adj[q])==2 and (adj[q][0] is None)==(adj[q][2] is None)
    ns=[q for q in adj if not st(q)]; S={}
    if not ns:
        CT['ring of straight quads']+=1; q=q0=min(adj); i=[p for p in range(4) if adj[q][p]][0]; pair=(0,1)
        while True:
            x,y=pair; c={i:x,(i+1)%4:y,(i+2)%4:y^2,(i+3)%4:x^2}
            for h in range(4): S[q,h]=(c[h],c[(h+1)%4])
            pair=S[q,(i+2)%4][::-1]; q,i=adj[q][(i+2)%4]
            if q==q0: break
        assert count(S,adj)==0; return S
    r0=rng.choice(ns); mem=[r0]; ms={r0}
    for x in mem:
        for a in adj[x]:
            if a and a[0] not in ms and not st(a[0]): ms.add(a[0]); mem.append(a[0])
    cor={}; used=set(ms)
    for q in mem:
        for i in range(4):
            a=adj[q][i]
            if a and a[0] not in ms:
                ch=[]
                while st(a[0]): ch.append(a); used.add(a[0]); a=adj[a[0]][(a[1]+2)%4]
                cor[q,i]=(ch,a)
    comp={}; parts=[]
    for q in adj:
        if q in used or q in comp: continue
        m=[q]; comp[q]=len(parts)
        for x in m:
            for a in adj[x]:
                if a and a[0] not in used and a[0] not in comp: comp[a[0]]=len(parts); m.append(a[0])
        parts.append(m)
    far={}
    for e,(ch,a) in cor.items(): far[e]=('R',comp[a[0]]) if a[0] in comp else ('K',min(e,a))
    SK,hK=region(adj,mem,far,rng); S.update(SK); bb={}
    for e in cor: bb.setdefault(far[e],[]).append(e)
    for key,B in bb.items():
        g=[sg(S,b,*e) for e in B]; ax={}
        for j,v in enumerate(g): ax.setdefault([h for h in range(3) if v[h]][0],[]).append(j)
        al=any(len(l)%2 for l in ax.values()); be=[l for l in ax.values() if len(l)==2 and g[l[0]]==neg(g[l[1]])]
        if key[0]=='K':
            assert len(B)==2; ch,a=cor[B[0]]; assert a==B[1]; corridor(S,ch,B[0],B[1],rng); CT['corridor K to K']+=1; assert count(S,[q for q,_ in ch])==1+dot(*g)<=(1 if al or be else 2); continue
        m=parts[key[1]]; far_=[cor[e][1] for e in B]; R={q:[a if a and a[0] in comp else None for a in adj[q]] for q in m}; hR=sum(a is not None for q in R for a in R[q])//2-len(R)+1
        if be and (not al or rng.random()<.5):
            CT['block beta']+=1; i,j=rng.choice(be); p,pp=far_[i],far_[j]; R2={q:list(l) for q,l in R.items()}; b2=dict(b); par=lambda x:(x[1]+b[x[0]])%2
            k=1 if par(p)==par(pp) else 2; new=[max(adj)+1+h for h in range(k)]; prev=p
            for q in new: R2[q]=[None]*4; b2[q]=(1-par(p))%2 if q==new[0] else par(p); 
            # new quad: entry side 0, exit side 2; side 0 has parity b2[q]; it must differ from the side it is glued to
            for q in new:
                assert (0+b2[q])%2!=(prev[1]+b2[prev[0]])%2; R2[q][0]=prev; R2[prev[0]][prev[1]]=(q,0); prev=(q,2)
            assert (prev[1]+b2[prev[0]])%2!=par(pp); R2[prev[0]][2]=pp; R2[pp[0]][pp[1]]=prev; assert len(R2)<N
            SR=solve(R2,b2,rng); y=[sg(SR,b,*x) for x in far_]; ky=dot(y[i],y[j]); assert count(SR,R)<=hR-ky; bound=ky-1
        else:
            CT['block alpha' if al else 'block bad']+=1; SR=solve(R,b,rng); y=[sg(SR,b,*x) for x in far_]; assert count(SR,R)<=hR; bound=-1 if al else 0
        best=None; l=PERM[:]; rng.shuffle(l)
        for s in l:
            w=0
            for v,(q,i) in zip(g,far_): z=vec(tuple(s[c] for c in SR[q,i])); w+=dot(v,z if (i+b[q])%2==0 else neg(z))
            if best is None or w<best[0]: best=(w,s)
        assert best[0]<=bound; s=best[1]
        for q in m:
            for i in range(4): S[q,i]=tuple(s[c] for c in SR[q,i])
        for e in B: ch,a=cor[e]; corridor(S,ch,e,a,rng)
        assert count(S,m)+count(S,[q for e in B for q,_ in cor[e][0]])<=hR+len(B)-(1 if al or be else 0)
    for q in adj:
        for i in range(4):
            if adj[q][i]: assert S[adj[q][i]]==S[q,i][::-1]
    assert len(S)==4*N and count(S,adj)<=H; return S
def room(r,rng):
    Q=cut.cutting(r,check=False,rng=rng); L=cut.check_cutting(r,Q); adj={q:[L.get((q,p)) for p in range(4)] for q in range(len(Q))}; h=len(r.curves)-1
    black=[r.Y[i]==r.Y[r.nx[i]] if hasattr(r,'Y') else r.y[i]==r.y[r.nx[i]] for i in range(r.n)] if False else None
    K=Region(); K.side=[[('L',a[0],a[1]) if a else ('C',) for a in adj[q]] for q in adj]; b=K.parity(); b={q:b[q] for q in adj}
    S=solve(adj,b,rng); lab={v:set() for v in range(r.n)}
    for q in adj:
        for i in range(4): lab[Q[q][i]].add(S[q,i][0]); lab[Q[q][(i+1)%4]].add(S[q,i][1])
    tot=sum(map(len,lab.values())); assert tot<=r.n+h; g=min(range(4),key=lambda c:sum(c in l for l in lab.values())); G={v for v in lab if g in lab[v]}; assert len(G)<=(r.n+h)//4 and all(set(q)&G for q in Q)
    CT['rooms']+=1; CT['sum of labels = n+h' if tot==r.n+h else 'sum of labels < n+h']+=1; return r.n,h
if __name__=='__main__':
    seed,N,kind=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; rng=random.Random(seed); random.seed(seed); d=0; mn=mh=0
    while d<N:
        if kind=='wheels': r=wheels.field(rng)
        else:
            r=gen.rand(rng) if rng.random()<.6 else gen.boxes(rng,rng.randint(4,40),span=rng.choice((None,2,4)))
            if r is not None and not r.general: r=gen.respace(r,rng)
        if r is None or r.n>220: continue
        n,h=room(r,rng); d+=1; mn=max(mn,n); mh=max(mh,h)
    print('endtoend',kind,'seed',seed,'rooms',d,'largest n',mn,'largest h',mh)
    for D in (CT,TR.ST):
        for k in sorted(D): print('  ',k,D[k])
