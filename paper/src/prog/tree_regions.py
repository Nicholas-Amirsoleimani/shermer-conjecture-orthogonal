"""T5: Proposition T run as an algorithm on random tree regions with one four-way and non-crossing blocks; the result is checked from the definitions."""
import sys, random, itertools
sys.dont_write_bytecode=True
from collections import Counter
from region import *
ST=Counter()
def arm(K,q,i,rng,depth,force=False):
    """something at side i of q: exit, closed, or a link to new quads"""
    x=rng.random()
    if x<.55 or depth<=0:
        if x<.12 and not force: return
        K.exit(q,i); return
    p=K.quad(); j=rng.randrange(4); K.link(q,i,p,j)
    kinds=rng.choice([(1,3)]*4+[(1,2),(2,3),(1,),(3,),()])
    for h in kinds: arm(K,p,(j+h)%4,rng,depth-1,force=True)
def chain(K,q,i,m,rng,depth,end='E',ex=.7):
    """go straight from side i of q through m new quads, each with something at one side; end: E exit, or C closed; returns last quad, entry side, new quads"""
    new=[]
    for _ in range(m):
        p=K.quad(); j=rng.randrange(4); K.link(q,i,p,j); h=(j+rng.choice((1,3)))%4
        if rng.random()<ex: K.exit(p,h)
        else: arm(K,p,h,rng,depth,force=True)
        q,i=p,(j+2)%4; new.append(p)
    if end=='E': K.exit(q,i)
    return q,i,new
def order(K,root):
    """exits counterclockwise round the tree K"""
    out=[]
    def go(q,i):
        x=K.side[q][i]
        if x[0]=='E': out.append(x[1])
        elif x[0]=='L':
            for h in (1,2,3): go(x[1],(x[2]+h)%4)
    for i in range(4): go(root,i)
    assert sorted(out)==list(range(len(K.exits))); return out
def noncross(bl,pos):
    lab=[None]*len(pos)
    for j,B in enumerate(bl):
        for e in B: lab[pos[e]]=j
    st=[]; last={j:max(pos[e] for e in B) for j,B in enumerate(bl)}; seen=set()
    for i,j in enumerate(lab):
        if j in seen:
            if st[-1]!=j: return False
        else: st.append(j); seen.add(j)
        while st and last[st[-1]]<=i and st[-1]==j: st.pop()
    return True
def blocks(K,od,planted,rng,pn):
    pos={e:i for i,e in enumerate(od)}; pl=[tuple(sorted((pos[a],pos[b]))) for a,b in planted]; used={e for p in planted for e in p}; face={}
    for e in od:
        if e in used: continue
        key=tuple(a<pos[e]<b for a,b in pl); st=face.setdefault(key,[[],[]])
        if st[0] and rng.random()>pn:
            d=0
            while d<len(st[0])-1 and rng.random()<.3: d+=1
            for _ in range(d): st[1].append(st[0].pop())
            st[0][-1].append(e)
            if len(st[0][-1])%2==0 and rng.random()<.6: st[1].append(st[0].pop())
        else: st[0].append([e])
    bl=[list(p) for p in planted]
    for a,b in face.values(): bl+=a+b
    return bl,pos
def make(rng):
    K=Region(); X=K.quad(); planted=[]
    mode=rng.choice(['s','s1','t1','free'])
    if mode=='free':
        for i in range(4):
            if rng.random()<.5: chain(K,X,i,rng.randint(1,3),rng,2)
            else: arm(K,X,i,rng,3,force=True)
    else:
        m=rng.choice((0,1,2,2,2,3,3,4,4,5,6,6,7,8)); dep=rng.choice((0,0,1,2)); lng=lambda: rng.choice((0,0,0,1,2)); mir=rng.random()<.5
        q,i,new=chain(K,X,3,m,rng,rng.choice((0,1,1,2)),end='',ex=rng.choice((.2,.5,.85))); N1=K.quad(); j=rng.randrange(4); K.link(q,i,N1,j)
        # N1 entered at side j from the east: its sides j+1 = north (ccw E,N,W,S), j+2 closed, j+3 south
        no,so=((j+1)%4,(j+3)%4); XN,XS,XE=2,0,1
        def ex(q,i): return K.side[q][i][1]
        def end(q,i,m): a,b,_=chain(K,q,i,m,rng,dep); return ex(a,b)
        def close(q,i,m):
            a,b,_=chain(K,q,i,m,rng,dep,end=''); N=K.quad(); h=rng.randrange(4); K.link(a,b,N,h); e1=end(N,(h+1)%4,lng()); e3=end(N,(h+3)%4,lng()); return e1,e3
        p=end(N1,no,lng()); pp=end(X,XN,lng())
        # e1 = right hand side when looking back... only the cyclic order matters: try both pairings
        if mode=='s': q1=end(N1,so,lng()); qq=end(X,XS,lng()); e=close(X,XE,lng()); pairs=[(q1,qq)]
        elif mode=='s1': q1=end(N1,so,lng()); se=end(X,XE,lng()); e=close(X,XS,lng()); pairs=[(q1,se)]
        else: qq=end(X,XS,lng()); se=end(X,XE,lng()); e=close(N1,so,lng()); pairs=[(qq,se)]
        a,b=pairs[0]; od=order(K,X); pos={x:i for i,x in enumerate(od)}
        for u,v in (e,e[::-1]):
            pl=[(p,pp),(a,u),(b,v)]
            if noncross([list(x) for x in pl]+[[x] for x in od if x not in {y for z in pl for y in z}],pos): planted=pl; break
        assert planted
        if rng.random()<.1: planted=rng.sample(planted,2)
    od=order(K,X); bl,pos=blocks(K,od,planted,rng,rng.choice((.2,.4,.6))); assert noncross(bl,pos)
    if planted and rng.random()<.35:
        K.blocks=bl; T=Tracks(K); c=[j for j in range(len(planted),len(bl)) if not T.supp[j]]; rng.shuffle(c)
        c=[bl[j] for j in c]
        for x in c[:rng.randint(1,3)]:
            tg=[0] if rng.random()<.4 else list(range(len(bl))); rng.shuffle(tg)
            for h in tg:
                if bl[h] is x or not bl[h] or not any(B is x for B in bl): continue
                b2=[B+x if g==h else B for g,B in enumerate(bl) if B is not x]
                if noncross([B for B in b2 if B],pos): bl=b2; break
    K.blocks=[B for B in bl if B]; assert noncross(K.blocks,pos) and sorted(e for B in bl for e in B)==list(range(len(K.exits)))
    for q in range(len(K.side)):
        o=[i for i in range(4) if K.side[q][i][0]!='C']; assert (len(o)==4)==(q==X) and not(len(o)==2 and o[1]-o[0]==2)
    return K,X,pos
def lemma10(T,D,cD,s,R,a,b,rng):
    """returns ('A',col) or ('B',[blocks],finish) with finish(colR,avoid) the extension"""
    V=frozenset(range(T.n)); D=frozenset(D); R=frozenset(R); dex=[j for j in range(len(T.supp)) if T.supp[j] and T.supp[j]<=D]; W=set(V); hist=[]; ch=True
    while ch:
        ch=False
        for t in list(W-D-R):
            if T.kplus(t,frozenset(W))<=2: W.discard(t); hist.append(t); ch=True
    W=frozenset(W); comp={}
    for x in W-D:
        if x in comp: continue
        comp[x]=x; st=[x]
        while st:
            y=st.pop()
            for u in T.adj[y]&(W-D):
                if u not in comp: comp[u]=x; st.append(u)
    for x in set(comp.values()):
        C={t for t in comp if comp[t]==x}; assert len(C&R)==1 and sum(T.w(t,W) for t in C)<=3*len(C)-1
    even=lambda col: sum(col[r]==a for r in R)%2==0
    for r in sorted(R):
        if T.k(r,W)<=1:
            col=T.solve(W-{r},cD,dex); assert col is not None,'Lemma 6'
            col[r]=a
            if not even(col): col[r]=b
            ST['L10 free root']+=1; T.putback(col,W,hist,dex); return 'A',col
    for t in W-D: assert T.k(t,W)==T.w(t,W)==(2 if t in R else 3) and T.kplus(t,W)==T.k(t,W)
    L=[j for j in range(len(T.supp)) if T.even[j] and T.supp[j] and T.supp[j]<=W and not T.supp[j]<=D]
    assert all(not T.supp[j]&D for j in L)
    if W-D!=R:
        ST['L10 parity lemma']+=1
        for par in (0,1):
            col=T.solve(W,cD,dex,extra=lambda c: sum(c[r]==a for r in R)%2==par); assert col is not None,'Lemma 9'
            if par==0: good=dict(col)
        T.putback(good,W,hist,dex); return 'A',good
    assert sorted(r for j in L for r in T.supp[j])==sorted(R) and all(len(T.open[r])==1 for r in R)
    def finish(cR,avoid=None):
        col=dict(cD); col.update(cR); assert set(cR)==set(R); T.putback(col,W,hist,dex+L,avoid); return col
    if len(L)%2==0:
        ST['L10 v even']+=1; cR={}
        for j in L: cR.update(odd(T.supp[j],a,b,rng))
        col=finish(cR); assert even(col); return 'A',col
    ST['L10 v odd']+=1
    return 'B',L,finish
def odd(S,a,b,rng):
    S=sorted(S); k=rng.choice(range(1,len(S),2)) if len(S)>1 else 1; c=set(rng.sample(S,k)); return {t:a if t in c else b for t in S}
def propT(K,X,pos,rng):
    T=Tracks(K); assert not T.selfcross and len(T.quads)==T.n-1
    U=T.minimal()
    if U is None: ST['fair at once']+=1; col=T.solve(range(T.n)); assert col is not None; return T,col
    ST['stuck']+=1
    # structure of U
    s,s1=T.of[X,1],T.of[X,0]; assert len(U)==4 and s in U and s1 in U and all(T.k(t,U)==T.w(t,U)==3 for t in U)
    qs={q:(a,b) for q,a,b in T.quads if a in U and b in U}; assert len(qs)==3
    o=[t for t in U if t not in (s,s1)]; t1=[t for t in o if T.adj[t]&{s,s1}]; t1=t1[0]; t2=[t for t in o if t!=t1][0]
    if s not in T.adj[t1]: s,s1=s1,s
    y,=T.adj[t2]&U; N1=[q for q in qs if set(qs[q])=={s,t1}][0]; N2=[q for q in qs if set(qs[q])=={y,t2}][0]
    for t in U: assert len(T.closed[t])==len(T.adj[t]&U)-1
    assert N2 in T.closed[y] and N1 in T.closed[s]; sealed(T,U,X)
    P1=[j for j in range(len(T.supp)) if T.supp[j]=={s1,t1}][0]; L=[j for j in range(len(T.supp)) if T.even[j] and T.supp[j] and T.supp[j]<=U]; assert len(L)==3
    z,a,b=rng.sample(range(3),3); cU={s:z,s1:a,t1:a,t2:b}; ST['y='+('s' if y==s else "s'" if y==s1 else 't1')]+=1
    if T.full[P1]:
        ST['case 1']+=1; col=dict(cU); W=set(range(T.n)); hist=[]
        while W!=U: t=rng.choice([t for t in W-U if T.w(t,frozenset(W))<=2]); W.discard(t); hist.append(t)
        T.putback(col,U,hist,L,{P1:a}); return T,col
    # case 2: walk along s from N1 to X; north = left of the direction
    side=[i for i in range(4) if T.of.get((N1,i))==s and K.side[N1][i][0]!='C'][0]; path=[(N1,side)]
    while path[-1][0]!=X: x=K.side[path[-1][0]][path[-1][1]]; path.append((x[1],(x[2]+2)%4))
    left=lambda q,i:(q,(i+1)%4); right=lambda q,i:(q,(i+3)%4)
    def endat(x):
        q,i=x
        while K.side[q][i][0]=='L': _,q,i=K.side[q][i]; i=(i+2)%4
        return K.side[q][i][1] if K.side[q][i][0]=='E' else None
    inP=lambda e: e is not None and e in K.blocks[P1]
    n=[inP(endat(left(*path[h]))) for h in (0,-1)]; so=[inP(endat(right(*path[h]))) for h in (0,-1)]; assert n==[True,True] and so==[False,False] or so==[True,True] and n==[False,False],'same side'
    north=left if n[0] else right
    if n[0]==False: ST['mirror']+=1
    mid=path[1:-1]; Rl=[T.of[q,(i+1)%4] for q,i in mid]; assert len(set(Rl))==len(Rl)
    res=lemma10(T,U,cU,s,Rl,a,b,rng)
    if res[0]=='A': ST['case 2 A']+=1; return T,res[1]
    _,L,fin=res; v=len(L); ST['v=%d'%v]+=1
    f=[j for j in L if T.full[j]]
    if f:
        ST['case 2 B(i)']+=1; j0=rng.choice(f); cR={t:a for t in T.supp[j0]}
        for j in L:
            if j!=j0: cR.update(odd(T.supp[j],a,b,rng))
        return T,fin(cR,{j0:a})
    ST['case 2 B(ii)']+=1; blk={t:j for j in L for t in T.supp[j]}; ns={}
    for (q,i),t in zip(mid,Rl): e1=endat(north(q,i)); ns[t]= e1 is not None; assert (e1 is not None)+(endat((right if north is left else left)(q,i)) is not None)==1
    for j in L: assert len({ns[t] for t in T.supp[j]})==1,'north or south'
    i,j=min(((i,j) for i in range(len(Rl)) for j in range(i+1,len(Rl)) if blk[Rl[i]]==blk[Rl[j]]),key=lambda x:x[1]-x[0]); B=blk[Rl[i]]
    be=[blk[t] for t in Rl[i+1:j]]; assert len(set(be))==len(be) and B not in be
    cR={t:(a if t in (Rl[i],Rl[j]) else b) for t in T.supp[B]}
    for h in L:
        if h!=B: cR.update(odd(T.supp[h],a,b,rng))
    if sum(cR[t]==a for t in Rl[i+1:j])%2:
        ST['swap']+=1; h=rng.choice(be)
        for t in T.supp[h]: cR[t]=a+b-cR[t]
    return T,fin(cR)
def main(seed,N):
    rng=random.Random(seed); random.seed(seed); mx=0
    for it in range(N):
        K,X,pos=make(rng)
        if len(K.side)>40: continue
        T,col=propT(K,X,pos,rng); assert set(col)==set(range(T.n))
        S=paint(K,T,col,(X,0)); br,bad=verify(K,S); assert br==0 and bad==0,(br,bad); mx=max(mx,T.n); ST['regions']+=1
    print('seed',seed,'largest number of tracks',mx); 
    for k in sorted(ST): print('  ',k,ST[k])
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]))
