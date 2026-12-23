"""An abstract region K: quads with sides 0..3 (counterclockwise; side i from corner i to i+1), each side a link, an exit or closed.
Tracks, fair colourings, k, w, sealed sets, and the final check from the definitions (breaks, signed pairs, good blocks)."""
import itertools, random
class Region:
    def __init__(s):
        s.side=[]            # side[q][i] = ('L',q2,i2) | ('E',exit id) | ('C',)
        s.blocks=[]          # lists of exit ids
        s.exits=[]           # exit id -> (q,i)
    def quad(s): s.side.append([('C',)]*4); return len(s.side)-1
    def link(s,q,i,p,j): s.side[q][i]=('L',p,j); s.side[p][j]=('L',q,i)
    def exit(s,q,i): s.exits.append((q,i)); s.side[q][i]=('E',len(s.exits)-1)
    def parity(s):
        """b[q]: side i of quad q is even iff (i+b[q])%2==0; links join even to odd"""
        b={0:0}; st=[0]
        while st:
            q=st.pop()
            for i in range(4):
                x=s.side[q][i]
                if x[0]=='L':
                    v=(1-(i+b[q])-x[2])%2
                    if x[1] in b: assert b[x[1]]==v,'parity of the ring'
                    else: b[x[1]]=v; st.append(x[1])
        assert len(b)==len(s.side); return b
class Tracks:
    """tracks of K; if cut = quad Q (passed straight by the ring from side w to side w+2, third side n, closed side n+2) the set V^Q"""
    def __init__(T,K,cut=None,w=None,n=None):
        T.K=K; N=len(K.side); par={(q,i):(q,i) for q in range(N) for i in range(4)}
        def find(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for q in range(N):
            for i in range(4):
                x=K.side[q][i]
                if x[0]=='L': par[find((q,i))]=find((x[1],x[2]))
            if q!=cut: par[find((q,0))]=find((q,2)); par[find((q,1))]=find((q,3))
        ids={}; T.of={}
        for x in par:
            if cut is not None and x==(cut,(n+2)%4): continue
            T.of[x]=ids.setdefault(find(x),len(ids))
        T.n=len(ids); T.open={t:[] for t in range(T.n)}; T.closed={t:[] for t in range(T.n)}; T.quads=[]
        for (q,i),t in T.of.items():
            x=K.side[q][i]
            if x[0]=='E': T.open[t].append(x[1])
            elif x[0]=='C': T.closed[t].append(q)
        T.adj={t:set() for t in range(T.n)}; T.selfcross=False
        for q in range(N):
            if q==cut: continue
            a,b=T.of[q,0],T.of[q,1]; T.quads.append((q,a,b))
            if a==b: T.selfcross=True
            else: T.adj[a].add(b); T.adj[b].add(a)
        T.cut=None
        if cut is not None:
            c1,c2,r=T.of[cut,w],T.of[cut,(w+2)%4],T.of[cut,n]; T.cut=(c1,c2,r); T.gadj={t:set(v) for t,v in T.adj.items()}
            for a,b in ((c1,c2),(c1,r),(c2,r)): T.adj[a].add(b); T.adj[b].add(a)
        T.track_of_exit={e:t for t in range(T.n) for e in T.open[t]}
        T.supp=[]; T.full=[]
        for B in K.blocks:
            c={}
            for e in B: t=T.track_of_exit[e]; c[t]=c.get(t,0)+1
            T.supp.append(frozenset(t for t in c if c[t]==1)); T.full.append(frozenset(t for t in c if c[t]==2))
        T.even=[len(B)%2==0 for B in K.blocks]
        T.sb={t:[j for j in range(len(K.blocks)) if t in T.supp[j]] for t in range(T.n)}
        T.fb={t:[j for j in range(len(K.blocks)) if t in T.full[j]] for t in range(T.n)}
    def served(T,t,U): return sum(1 for j in T.sb[t] if T.even[j] and T.supp[j]<=U)
    def k(T,t,U): return len(T.adj[t]&U)+T.served(t,U)+sum(1 for j in T.fb[t] if not T.supp[j])
    def kplus(T,t,U): return T.k(t,U)+sum(1 for j in T.fb[t] if T.supp[j])
    def w(T,t,U): return len(T.adj[t]&U)+len(T.open[t])
    def ok(T,j,col,U,exc=()):
        """conditions (F2), (F3) of block j on U"""
        S=T.supp[j]
        if S:
            if j in exc or not T.even[j] or not S<=U: return True
            return any(sum(col[t]==c for t in S)%2 for c in range(3))
        F=T.full[j]&U
        return not F or any(sum(col[t]==c for t in F)==1 for c in range(3))
    def fair(T,col,U,exc=()):
        return all(col[a]!=col[b] for a in U for b in T.adj[a]&U) and all(T.ok(j,col,U,exc) for j in range(len(T.supp)))
    def solve(T,U,pre=None,exc=(),extra=None,limit=[0]):
        """a fair colouring of U that extends pre, by backtracking, or None; extra(col) is a last condition"""
        U=frozenset(U); col=dict(pre or {}); hist=[]; W=set(U)
        # peel tracks with k<=2 (Lemma 5), only if no extra condition
        if extra is None:
            ch=True
            while ch:
                ch=False
                for t in list(W):
                    if t not in col and T.k(t,frozenset(W))<=2: W.discard(t); hist.append(t); ch=True
        order=[]; left=[t for t in W if t not in col]; done=set(col)
        while left:
            t=max(left,key=lambda x:(len(T.adj[x]&done)+sum(len(T.supp[j]&done)==len(T.supp[j])-1 for j in T.sb[x] if T.supp[j]<=W),x)); left.remove(t); order.append(t); done.add(t)
        W=frozenset(W); byl={t:[] for t in order}; pos={t:i for i,t in enumerate(order)}
        for j in range(len(T.supp)):
            S=T.supp[j]
            if S and T.even[j] and S<=W and j not in exc:
                l=[t for t in S if t in pos]
                if l: byl[max(l,key=pos.get)].append(('s',j))
                elif not T.ok(j,col,W,exc): return None
            elif not S and T.full[j]&W:
                l=[t for t in T.full[j]&W if t in pos]
                if l: byl[max(l,key=pos.get)].append(('f',j))
        def rec(i):
            if i==len(order): return extra is None or extra(col)
            t=order[i]
            for c in range(3):
                if any(col.get(u)==c for u in T.adj[t] if u in W): continue
                col[t]=c
                if all(T.ok(j,col,W,exc) for _,j in byl[t]) and rec(i+1): return True
                del col[t]
            return False
        for a in col:
            for b in T.adj[a]:
                if b in col and col[a]==col[b]: return None
        if not rec(0): return None
        T.putback(col,W,hist,exc); return col
    def putback(T,col,W,hist,exc=(),avoid=None):
        """Lemma 5; avoid = {block j: colour a on supp(j)}: Lemma 6 (iii)"""
        W=set(W); first={}
        for t in reversed(hist):
            W.add(t); U=frozenset(W); good=[]
            for c in range(3):
                if any(col.get(u)==c for u in T.adj[t] if u in W): continue
                col[t]=c
                if not all(T.ok(j,col,U,exc) for j in T.sb[t]+T.fb[t] if (t in T.supp[j] and T.supp[j]<=U) or not T.supp[j]): continue
                bad=False
                for j in T.fb[t]:
                    if avoid and j in avoid:
                        if c==(avoid[j] if j not in first else first[j]): bad=True
                if not bad: good.append(c)
            assert good,'Lemma 5 / 6 fails'
            col[t]=random.choice(good)
            for j in T.fb[t]: first.setdefault(j,col[t])
        return col
    def minimal(T):
        """a smallest (by inclusion) set without a fair colouring, or None"""
        U=set(range(T.n)); ch=True
        while ch:
            ch=False
            for t in list(U):
                if T.k(t,frozenset(U))<=2: U.discard(t); ch=True
        if not U or T.solve(U) is not None: return None
        l=list(U); random.shuffle(l)
        for t in l:
            if T.solve(U-{t}) is None: U.discard(t)
        return frozenset(U)
def sealed(T,D,fourway=None):
    D=frozenset(D)
    if fourway is not None: assert T.of[fourway,0] in D and T.of[fourway,1] in D
    seen=set(); 
    # G-D without cycle (count multi-edges)
    nodes=[t for t in range(T.n) if t not in D]; par={t:t for t in nodes}
    def find(x):
        while par[x]!=x: x=par[x]
        return x
    for q,a,b in T.quads:
        if a not in D and b not in D:
            x,y=find(a),find(b); assert x!=y,'cycle outside D'; par[x]=y
        for x,y in ((a,b),(b,a)):
            if x in D and y not in D: assert q in T.closed[y],'(b)'
    for t in D:
        for e in T.open[t]:
            j=[j for j,B in enumerate(T.K.blocks) if e in B][0]; assert t in T.supp[j] and T.supp[j]<=D,'(c)'
# ---- colours: pairs of vectors 0..3; axis i in 0..2 = vector i+1
def vec(p):
    a=p[0]^p[1]; v=[0,0,0]; v[a-1]=1 if 0 in p else -1; return tuple(v)
def paint(K,T,col,start,pair=None,skip=()):
    """colour all quads reachable from start without passing skip, without breaks, by the axes; returns {(q,i):(colour at corner i, at i+1)}"""
    S={}; st=[]
    def quad(q,i,p):
        x,y=p; o=col[T.of[q,(i+1)%4]]+1; cor={i:x,(i+1)%4:y,(i+2)%4:y^o,(i+3)%4:x^o}; assert x^y==col[T.of[q,i]]+1 and len(set(cor.values()))==4
        for h in range(4): S[q,h]=(cor[h],cor[(h+1)%4])
        st.append(q)
    q,i=start; quad(q,i,pair if pair else (0,col[T.of[q,i]]+1))
    while st:
        q=st.pop()
        for i in range(4):
            x=K.side[q][i]
            if x[0]=='L' and x[1] not in skip and (x[1],0) not in S: quad(x[1],x[2],S[q,i][::-1])
    return S
def verify(K,S):
    """from the definitions: colouring of K; returns (breaks, bad blocks)"""
    br=0; b=K.parity()
    for q in range(len(K.side)):
        s=[S[q,i] for i in range(4)]; assert {c for p in s for c in p}=={0,1,2,3} and all(p[0]!=p[1] for p in s)
        br+=sum(s[i][0]!=s[i-1][1] for i in range(4))
        for i in range(4):
            x=K.side[q][i]
            if x[0]=='L': assert S[x[1],x[2]]==S[q,i][::-1]
    bad=0
    for B in K.blocks:
        cnt={}
        for e in B:
            q,i=K.exits[e]; v=vec(S[q,i]); 
            if (i+b[q])%2: v=tuple(-x for x in v)
            a=[h for h in range(3) if v[h]][0]; cnt.setdefault(a,[]).append(v)
        if not (any(len(l)%2 for l in cnt.values()) or any(len(l)==2 and l[0]==tuple(-x for x in l[1]) for l in cnt.values())): bad+=1
    return br,bad
