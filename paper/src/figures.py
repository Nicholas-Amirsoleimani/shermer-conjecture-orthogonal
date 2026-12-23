"""All figures of the paper as TikZ. Rooms, cuttings and colorings are computed by the programs in src/prog."""
from figlib import *
def wr(C,q,i):
    """radius of the sector of a break: larger for a small angle"""
    v,a,b=C.pt(C.Q[q][i]),C.pt(C.Q[q][i-1]),C.pt(C.Q[q][(i+1)%4]); w=math.degrees(math.acos(((a[0]-v[0])*(b[0]-v[0])+(a[1]-v[1])*(b[1]-v[1]))/math.dist(a,v)/math.dist(b,v))); return min(5.5,2.5*math.sqrt(150/w))
def fig_room():
    cur=[[(0,0),(8,0),(8,7),(6,7),(6,5),(4,5),(4,8),(0,8)],[(1,3),(1,6),(2,6),(2,3)],[(3,1),(3,4),(7,4),(7,2),(5,2),(5,1)]]        # found by search_room.py, seed 20183
    r=stretched(cur,[0,12,26,39,51,60,71,85,99],[0,12,23,31,45,57,67,77,88]); C=Cut(r,random.Random(1)); best=None
    for t in range(200):
        random.seed(t); S,lab,br=C.colouring(random.Random(t)); cnt=[sum(c in l for l in lab.values()) for c in range(4)]
        if sum(cnt)==r.n+r.h and cnt==[5]*4 and len(br)==2:
            g=0; G=[v for v in lab if g in lab[v]]
            if best is None or len({C.pt(v)[1] for v in G})>len({C.pt(v)[1] for v in best[1]}): best=(lab,G,br)
    lab,G,br=best; assert len(G)==(r.n+r.h)//4==5 and all(set(q)&set(G) for q in C.Q); print('fig_room: n',r.n,'h',r.h,'quads',len(C.Q),'breaks',br,'regions',[len(m) for m in C.regions])
    s=.066; body=pic(draw_room(C,lab,[],scale=s,guards=G,labdist=3.6)+[wedge(C,q,i,lambda p:(p[0]*s,p[1]*s),wr(C,q,i)) for q,i in br])
    figure('fig_room.tex',body,'An orthogonal polygon with $n=18$ corners and $h=2$ holes (hatched), cut into $n/2+h-1=10$ convex quads by the dashed diagonals. Every diagonal joins a black and a white corner. The numbers are the colors of the corners. There are $h=2$ breaks, '
      'marked by black sectors; two corners carry two colors. Every quad has all four colors at its corners, and each color occurs $(n+h)/4=5$ times. The five encircled corners, those with color $1$, see the whole polygon. Quads that are not straight are gray; they form four regions of one quad each.','fig:room','t')
def fig_sweep():
    """a ceiling over a chain and the state after the sweep has passed it; polygon with n = 12, h = 1 (search_sweep.py, seed 551), states computed by sweep.py"""
    from sweep import sweep
    cur=[[(0,0),(5,0),(5,4),(4,4),(4,3),(1,3),(1,5),(0,5)],[(2,1),(2,2),(3,2),(3,1)]]; r=stretched(cur,[0,15,31,55,72,90],[0,14,31,51,68,76]); K=[]; Q=sweep(r,K); X,Y=r.gx,r.gy; k=.066; o=[]
    s=K[1]; J,E,G=s['J'],s['E'],s['G']; bl=lambda F:r.nx[F]; assert len(J)==4 and s['top']==2 and len(Q)==6; a,b=bl(J[1]),J[2]; c,d=bl(E),G; assert Q[1]==(a,b,c,d); h=Y[c]; new=K[1]['chains']
    done=Q[:1]; after=Q[1:4]; assert all(v in (a,b,c,d) or Y[v]<h for q in after for v in q)
    def poly(T,ts):
        f0=[]; b0=0
        for cu in r.curves: f0.append(path([T(b0+i) for i in range(len(cu))])); b0+=len(cu)
        return f0
    for n,t in enumerate((h-7,h+7)):
        T=lambda v:(X[v]*k+n*8.3,Y[v]*k); tt=lambda x,y:P((x*k+n*8.3,y*k))
        for q in done+(after if n else []): o.append('\\fill[lightq] %s;'%path([T(v) for v in q]))
        if n==0: o.append('\\fill[darkq] %s;'%path([T(v) for v in (a,b,c,d)]))
        for q in (after if n else []): o+=['\\draw[link] %s;'%path([T(q[i-1]),T(q[i])],False) for i in range(4) if q[i] not in (r.nx[q[i-1]],) and q[i-1]!=r.nx[q[i]]]
        for z in poly(T,t): o.append('\\draw[line width=0.4pt] %s;'%z)
        if n==0:
            chains=[J]; o+=['\\draw[link] %s;'%path([T(a),T(d)],False),'\\draw[link] %s;'%path([T(c),T(b)],False)]
        else: chains=[[J[0],G],[E,J[-1]]]
        for C in chains:
            for i,F in enumerate(C): 
                o.append('\\draw[wall,line width=1.8pt] %s;'%path([T(F),T(bl(F))],False))
            for i in range(1,len(C)): o.append('\\draw[line width=1.3pt] %s;'%path([T(bl(C[i-1])),T(C[i])],False))
        o.append('\\draw[line width=0.5pt,dash pattern=on 4pt off 2pt on 0.8pt off 2pt] %s -- %s; \\node[lab,anchor=east] at %s {$y=t$};'%(tt(-5,t),tt(95,t),tt(-5,t)))
        for v in range(r.n): o.append('\\node[%s] at %s {};'%('bc' if r.black[v] else 'wc',P(T(v))))
        L=lambda x,y,an,z:o.append('\\node[lab,anchor=%s] at %s {%s};'%(an,tt(x,y),z))
        if n==0:
            L(X[a],Y[a],'north west','$a$'); L(X[b],Y[b],'north east','$b$'); L(X[c],Y[c]+.5,'south east','$c$'); L(X[d],Y[d]+.5,'south west','$d$'); L((X[c]+X[d])/2,Y[c],'south','$s$')
            L(-1,30,'east','$F_0$'); L(X[a],(Y[a]+Y[J[1]])/2+1,'east','$F_1$'); L(X[b],(Y[a]+Y[J[1]])/2+1,'west','$F_2$'); L(91,30,'west','$F_3$'); L(X[c]+1,Y[c]+9,'west','$E$'); L(X[d]-1,Y[d]+17,'east','$G$')
        else:
            L(-1,30,'east','$F_0$'); L(91,30,'west','$F_3$'); L(X[c]+1,Y[c]+12,'west','$E$') ; L(X[d]-1,Y[d]+17,'east','$G$')
        o.append('\\node[lab] at (%s,-.55) {(%s)};'%(f(45*k+n*8.3),'ab'[n]))
    figure('fig_sweep.tex',pic(o),'The sweep in a polygon with $12$ corners and one hole, (a) just below and (b) just above the ceiling $s=cd$. Posts and edges of chains are thick; quads that have been cut off are light. (a) The interval at height $t$ has the chain $F_0F_1F_2F_3$ with the top edge $ab$; the first exchange cuts off the dark quad $abcd$ '
      'and leaves the chains $F_0F_1$ and $F_2F_3$ with the segments $ad$ and $cb$ above them. (b) After two more exchanges there are two intervals, with the chains $F_0G$ and $EF_3$.','fig:sweep','t')
def four_region():
    """region of kind (T) with a four-way, from try_four.py, seed 8864, region 2"""
    from try_four import get
    C=get(8864); return C,C.regions[2]
def fig_regions():
    from search_regions import ring_of
    o=[]; C,m=four_region(); ps=[C.pt(v) for q in m for v in C.Q[q]]; x0,y0=min(p[0] for p in ps),min(p[1] for p in ps); w=max(p[0] for p in ps)-x0; hh=max(p[1] for p in ps)-y0; k=3.9/w; print('region a',len(m),'quads',w,hh)
    o+=draw_region(C,m,scale=k,shift=(-k*x0,-k*y0+.2)); o.append('\\node[lab] at (1.95,-.75) {(a)};')
    data=[([[(0,0),(11,0),(11,11),(0,11)],[(2,1),(2,3),(7,3),(7,1)],[(8,2),(8,7),(10,7),(10,2)],[(4,8),(4,10),(9,10),(9,8)],[(1,4),(1,9),(3,9),(3,4)],[(5,5),(5,6),(6,6),(6,5)]],
      [0,7,14,23,31,42,58,69,77,86,93,100],[0,7,14,23,31,42,58,69,77,86,93,100],5.2,'(b)',(4,0)),
     ([[(0,0),(13,0),(13,13),(0,13)],[(2,1),(2,3),(9,3),(9,1)],[(10,2),(10,9),(12,9),(12,2)],[(4,10),(4,12),(11,12),(11,10)],[(1,4),(1,11),(3,11),(3,4)],[(5,6),(5,8),(6,8),(6,6)],[(7,5),(7,7),(8,7),(8,5)]],
      [0,6,13,21,28,37,46,56,65,73,80,87,94,100],[0,6,13,21,28,37,46,56,65,73,80,87,94,100],10.0,'(c)',(6,2))]
    for cur,xs,ys,sx,name,want in data:
        r=stretched(cur,xs,ys); best=None
        for t in range(60):
            C=Cut(r,random.Random(t)); R=[(m,ring_of(C,m)) for m in C.regions]; R=[(m,z) for m,z in R if z]
            if len(R)==1:
                n=len(R[0][0]); f0=C.fat()
                if best is None or (n,-f0)<best[0]: best=((n,-f0),C,R[0][0],R[0][1])
        _,C,m,z=best; print(name,'n',r.n,'h',r.h,'region',m,'ring',z,'fat',best[0]); k=.042
        o+=draw_room(C,None,[],scale=k,shift=(sx,0),fill=lambda q:False,dark=lambda q:q in m); o.append('\\node[lab] at (%s,-.75) {%s};'%(f(sx+50*k),name))
    figure('fig_regions.tex',pic(o),'(a) A region of kind~\\kT{} with a four-way, alone; the arrows show its exits. (b) An orthogonal polygon with $n=24$ and $h=5$: the four quads around the smallest hole (dark) form a region of kind~\\kR; the cycle passes straight through all four. '
      '(c) A polygon with $n=28$ and $h=6$; the cycle of the dark region passes straight through four quads and turns in two.','fig:regions','t')
def tracks_of(C,m):
    """tracks of the region m as lists of (quad, side entered, side left)"""
    M=set(m); done=set(); out=[]
    for q in m:
        for i in range(4):
            x=C.adj[q][i]
            if (q,i) in done or (x is not None and x[0] in M): continue
            a,j=q,i; t=[]
            while True:
                t.append((a,j,(j+2)%4)); y=C.adj[a][(j+2)%4]; done|={(a,j),(a,(j+2)%4)}
                if y is None or y[0] not in M: break
                a,j=y
            out.append(t)
    return out
def fig_tracks():
    C,m=four_region(); ps=[C.pt(v) for q in m for v in C.Q[q]]; x0,y0=min(p[0] for p in ps),min(p[1] for p in ps); w=max(p[0] for p in ps)-x0; k=5.2/w; tr=tracks_of(C,m); print(len(m),'quads',len(tr),'tracks')
    T=lambda p:(k*(p[0]-x0),k*(p[1]-y0)); o=draw_region(C,m,scale=k,shift=(-k*x0,-k*y0),tracks=True,arrow=.5); where={}
    for n,t in enumerate(tr):
        ends=[]
        for q,i in ((t[0][0],t[0][1]),(t[-1][0],t[-1][2])):
            a,b=T(C.pt(C.Q[q][i])),T(C.pt(C.Q[q][(i+1)%4])); c=mid(a,b); d=(b[1]-a[1],a[0]-b[0]); l=math.hypot(*d); e=C.adj[q][i] is not None; L=.72 if e else .3; ends.append((e,(c[0]+L*d[0]/l,c[1]+L*d[1]/l)))
        e=(ends[1] if n==0 else ends[1] if n==3 and ends[1][0] else sorted(ends,key=lambda z:-z[0])[0]); o.append('\\node[lab] at %s {$%s$};'%(P(e[1]),'t_%d'%(n+1)))
    ed=[(i,j,q) for i in range(len(tr)) for j in range(i) for q in m if any(z[0]==q for z in tr[i]) and any(z[0]==q for z in tr[j])]; X=[q for q in m if C.deg[q]==4]
    assert sorted((j+1,i+1) for i,j,_ in ed)==[(1,2),(2,3),(2,4),(2,6),(4,5)] and len(X)==1 and [(j+1,i+1) for i,j,q in ed if q==X[0]]==[(2,4)]
    c=mid(T(C.pt(C.Q[X[0]][0])),T(C.pt(C.Q[X[0]][2]))); o.append('\\node[lab] at %s {$X$};'%P((c[0]-.63,c[1]-.22)))
    at={2:(8.6,2.7),1:(7.7,3.9),3:(7.4,2.9),6:(7.9,1.4),4:(10.0,2.3),5:(11.2,2.3)}
    for i,j,q in ed: o.append('\\draw[line width=0.6pt] %s -- %s;'%(P(at[i+1]),P(at[j+1])))
    o.append('\\node[lab,anchor=south] at (9.3,2.5) {$X$};'); o.append('\\node[lab] at (9.3,.9) {$G$};')
    for n,p in at.items(): o.append('\\node[circle,draw,fill=white,line width=0.6pt,inner sep=1.3pt,font=\\footnotesize] at %s {$t_%d$};'%(P(p),n))
    figure('fig_tracks.tex',pic(o),'Left: the region of Figure~\\ref{fig:regions}(a) with its six tracks. An arrow marks an open end, a dot a closed end. Right: the crossing graph $G$; its five edges are the five quads. The tracks $t_2$ and $t_4$ cross at the four-way $X$.','fig:tracks','t')
def fig_corridor():
    """three chains of two straight quads between given sides, colored by prog/endtoend.py; columns x = 0 (p), 1, 2 (p')"""
    o=[]; W=1.15; H=1.05; SX=5.0
    for n,(pp,want) in enumerate((((1,0),0),((2,0),1),((3,2),2))):
        S={('L',1):(0,1),('R',3):pp}; E2E.corridor(S,[('A',3),('B',3)],('L',1),('R',3),random.Random(1)); x0=n*SX     # quad corners: 0 bottom left, 1 bottom right, 2 top right, 3 top left
        X=lambda c,y:(x0+c*W,y*H); at={('A',0):(0,0),('A',1):(1,0),('A',2):(1,1),('A',3):(0,1),('B',0):(1,0),('B',1):(2,0),('B',2):(2,1),('B',3):(1,1)}; lab={}; br=[]
        for (q,i),v in at.items():
            assert set(S[q,0]+S[q,1]+S[q,2]+S[q,3])=={0,1,2,3}; u,w=S[q,(i-1)%4][1],S[q,i][0]; l=lab.setdefault(v,[]); l+=[c for c in (u,w) if c not in l]
            if u!=w: br.append((q,i))
        for v,c in (((0,0),0),((0,1),1),((2,1),pp[0]),((2,0),pp[1])): assert c in lab[v]
        assert len(br)==want; print('corridor',n,'breaks',br,lab,'pairs',S['A',3],S['A',1],S['B',1])
        for c0,c1 in ((-.55,0),(2,2.55)): o.append('\\fill[lightq] %s;'%path([X(c0,0),X(c1,0),X(c1,1),X(c0,1)]))
        for q,i in br:
            v=X(*at[q,i]); A={0:0,1:90,2:180,3:270}[i]; o.append('\\fill[black] %s -- ++(%d:.24) arc[start angle=%d,end angle=%d,radius=.24] -- cycle;'%(P(v),A,A,A+90))
        for c in (0,1,2): o.append('\\draw[link] %s;'%path([X(c,0),X(c,1)],False))
        for y in (0,1): o.append('\\draw[wall] %s;'%path([X(0,y),X(2,y)],False))
        for (c,y),l in lab.items():
            o.append('\\node[%s] at %s {};'%('bc' if (c+y)%2==0 else 'wc',P(X(c,y)))); o.append('\\node[lab,anchor=%s] at %s {%s};'%('south' if y else 'north',P((X(c,y)[0],X(c,y)[1]+(.07 if y else -.07))),','.join(str(z+1) for z in sorted(set(l)))))
        o.append('\\node[lab] at %s {$p$};'%P((X(0,.5)[0]-.3,H/2))); o.append('\\node[lab] at %s {$p\'$};'%P((X(2,.5)[0]+.32,H/2)))
        o.append('\\node[lab] at %s {%s};'%(P((X(1,0)[0],-.85)),('no break: $\\langle g,g\'\\rangle=-1$','one break: $\\langle g,g\'\\rangle=0$','two breaks: $\\langle g,g\'\\rangle=1$')[n]))
    figure('fig_corridor.tex',pic(o),'Three corridors of two straight quads between sides $p$ and $p\'$ of quads that are not straight (gray). The colors at $p$ are $1,2$ each time; at $p\'$ they are $\\{1,2\\}$, $\\{1,3\\}$ and $\\{3,4\\}$. Black sectors are breaks.','fig:corridor','t')
def fig_stuck():
    """the region of stuck_example.py; the sets U_i are computed by prog/region.py; the drawing only puts the ring on an annulus"""
    from stuck_example import EXAMPLE; from region import Tracks
    K=Region(); K.side,K.blocks,K.exits,ring,tau=EXAMPLE; n=len(ring); r,R=2.0,3.5; w=[1.0 if x[1]=='T' else .95 for x in ring]; tot=sum(w); th=[90-360*sum(w[:k])/tot*-1 for k in range(n+1)]
    pol=lambda rad,g:(rad*math.cos(math.radians(g)),rad*math.sin(math.radians(g))); I=[k for k in range(n)]; O=[k for k in range(n)]          # classes of link ends
    for k in range(n):
        q,kind,e,x,p,h=ring[k]
        if kind=='turn':
            L=I if x==2 else O; a,b=L[k],L[(k+1)%n]; L[:]=[a if z==b else z for z in L]
    def place(L,rad):
        out={}
        for c in set(L):
            ks=[k for k in range(n) if L[k]==c]
            if max(ks)-min(ks)>n/2: ks=[k-n if k>n/2 else k for k in ks]
            g=sum(90+360*(sum(w[:k]) if k>=0 else -sum(w[k:]))/tot for k in ks)/len(ks); out[c]=(g,pol(rad,g))
        return out
    pi,po=place(I,r),place(O,R); cor={}; near=lambda g,h:g+360*round((h-g)/360)
    for k in range(n):
        q,kind,e,x,p,h=ring[k]; m=(k+1)%n; a,b,c,d=pi[I[k]],po[O[k]],po[O[m]],pi[I[m]]
        if kind=='T': cor[q]=[b[1],c[1],d[1],a[1]]                 # corner i = first end of side i; side 3 from inner to outer
        elif x==2: g=(b[0]+near(c[0],b[0]))/2; cor[q]=[b[1],pol(R*1.03,g),c[1],a[1]]
        else: g=(a[0]+near(d[0],a[0]))/2; cor[q]=[b[1],d[1],pol(r*.74,g),a[1]]
    todo=[x[0] for x in ring]
    for q in todo:
        for i in range(4):
            x=K.side[q][i]
            if x[0]=='L' and x[1] not in cor:
                A,B=cor[q][i],cor[q][(i+1)%4]; d=(B[1]-A[1],A[0]-B[0]); l=math.hypot(*d); d=(.72*d[0]/l,.72*d[1]/l); j=x[2]; c=[None]*4; m=mid(A,B); sh=lambda p:(m[0]+(p[0]-m[0])*.85+d[0],m[1]+(p[1]-m[1])*.85+d[1]); c[j],c[(j+1)%4],c[(j+2)%4],c[(j+3)%4]=B,A,sh(A),sh(B); cor[x[1]]=c; todo.append(x[1])
    assert len(cor)==len(K.side); T0=Tracks(K); U=[]; o=[]
    for q,kind,e,x,p,h in ring:
        if kind!='T': continue
        TV=Tracks(K,cut=q,w=3,n=p); Z=TV.minimal()
        if Z is None: continue
        c1,c2,rr=TV.cut; v,=Z-{c1,c2,rr}; whole=lambda t:{T0.of[s] for s in TV.of if TV.of[s]==t}
        vv,=whole(v); U.append(dict(q=q,c=T0.of[q,1],r=T0.of[q,p],v=vv)); assert len(Z)==4
    assert len(U)==3 and len({t for u in U for t in (u['c'],u['r'],u['v'])})==9; print('fig_stuck: quads',len(K.side),'T-quads',sum(x[1]=='T' for x in ring),'turns',tau,'tracks',T0.n,'blocks',K.blocks,'U',U)
    b=K.parity(); W={}; out={}
    for q in cor:
        o.append('\\fill[lightq] %s;'%path(cor[q]))
    for u in U: o.append('\\fill[darkq] %s;'%path(cor[u['q']]))
    for q in cor:
        for i in range(4):
            A,B=cor[q][i],cor[q][(i+1)%4]; x=K.side[q][i]; d=(B[1]-A[1],A[0]-B[0]); l=math.hypot(*d); out[q,i]=(mid(A,B),(d[0]/l,d[1]/l))
            if x[0]=='C': o.append('\\draw[wall] %s;'%path([A,B],False))
            elif x[0]=='E' or (q,i)<(x[1],x[2]): o.append('\\draw[link] %s;'%path([A,B],False))
    st={}
    for n0,u in enumerate(U):
        for z in 'crv': st[u[z]]=(n0,z)
    sty=['line width=1.5pt,black','line width=1.5pt,black!55','line width=1.5pt,black,dash pattern=on 4pt off 2pt']; blk={e:j for j,B in enumerate(K.blocks) for e in B}; name={}; done=set(); segs=[]
    for (q,i) in list(cor and [(q,i) for q in cor for i in range(4)]):
        x=K.side[q][i]
        if x[0]=='L' or (q,i) in done: continue
        ps=[]; a,j=q,i; en=[(q,i)]
        while True:
            ps.append(out[a,j][0]); C0=(sum(p[0] for p in cor[a])/4,sum(p[1] for p in cor[a])/4); ps.append(None); done.add((a,j)); j=(j+2)%4; done.add((a,j)); y=K.side[a][j]
            if y[0]!='L': ps.append(out[a,j][0]); en.append((a,j)); break
            a,j=y[1],y[2]
        ps=[p for p in ps if p]; t=T0.of[q,i]; ar=[]
        for z,(a,j) in ((0,en[0]),(-1,en[1])):
            c,d=out[a,j]; x=K.side[a][j]
            if x[0]=='E':
                e=(c[0]+.34*d[0],c[1]+.34*d[1]); ps=[e]+ps if z==0 else ps+[e]; o.append('\\node[slab] at %s {%s};'%(P((c[0]+.52*d[0],c[1]+.52*d[1])),'ABCDEFGHIJ'[blk[x[1]]])); ar.append('{Stealth[length=4.5pt]}')
            else: ar.append('{Circle[length=3.6pt]}')
        segs.append((t in st,'\\draw[%s,%s-%s,rounded corners=4pt] %s;'%(sty[st[t][0]] if t in st else 'line width=0.5pt,black!55',ar[0],ar[1],path(ps,False)),t,ps))
    for f0,l,t,ps in sorted(segs,key=lambda z:z[0]): o.append(l)
    walls=[(cor[q][i],cor[q][(i+1)%4]) for q in cor for i in range(4)]; allseg=[(ps[k],ps[k+1]) for _,_,_,ps in segs for k in range(len(ps)-1)]
    def dist(p,a,b): L=((b[0]-a[0])**2+(b[1]-a[1])**2); u=max(0,min(1,((p[0]-a[0])*(b[0]-a[0])+(p[1]-a[1])*(b[1]-a[1]))/L)); return math.dist(p,(a[0]+u*(b[0]-a[0]),a[1]+u*(b[1]-a[1])))
    put=[]
    for f0,l,t,ps in segs:
        if t not in st: continue
        best=None
        for k in range(len(ps)-1):
            a,c=ps[k],ps[k+1]; L=math.dist(a,c)
            for u in [z/12 for z in range(1,12)]:
                for sg in (1,-1):
                    p=(a[0]+u*(c[0]-a[0])-sg*.2*(c[1]-a[1])/L,a[1]+u*(c[1]-a[1])+sg*.2*(c[0]-a[0])/L)
                    v=min(min(dist(p,*z) for z in zip(ps,ps[1:]))/.2,min(dist(p,*z) for _,_,t9,p9 in segs if t9!=t for z in zip(p9,p9[1:]))/.33,min(dist(p,*z) for z in walls)/.2,min([math.dist(p,z)/.45 for z in put]+[9]),1); v=(round(v,2),u*(1-u))
                    if best is None or v>best[0]: best=(v,p)
        put.append(best[1]); o.append('\\node[lab,inner sep=0pt] at %s {$%s_%d$};'%(P(best[1]),st[t][1],st[t][0]+1))
    vs={}
    for q in cor:
        for i in range(4): vs[tuple(round(z,4) for z in cor[q][i])]=(i+b[q])%2
    for p,c in vs.items(): o.append('\\node[%s] at %s {};'%('wc' if c else 'bc',P(p)))
    figure('fig_stuck.tex',pic(o),'A region of kind~\\kR{} with eight turns and four T-quads, drawn as an abstract complex. Exits with the same letter form a block. The cuts at the three dark T-quads are obstructed; $Q_i$ is the one through which $r_i$ passes. '
      'The tracks of $Z_1$ are black, those of $Z_2$ gray, those of $Z_3$ dashed; the tracks that belong to none of them are thin. The figure shows the three possible positions of $v_i$: $v_1$ contains ring links and crosses $c_1$; $v_2$ contains none and crosses $c_2$; $v_3$ crosses $r_3$.','fig:stuck','t')
def fig_stubs():
    """schematic: the curve gamma and the three stubs for y = s, s', t_1"""
    o=[]; SX=5.15; aw='{Stealth[length=4.5pt]}'; cl='{Circle[length=3.6pt]}'; q=.27
    for n,name in enumerate(("$y=s$","$y=s'$","$y=t_1$")):
        X=lambda x,y:P((x+n*SX,y)); xN,xX=.75,2.35; N2={0:(3.35,0),1:(xX,-.95),2:(xN,-.95)}[n]
        g='\\draw[line width=1.4pt] '; th='\\draw[line width=0.7pt'
        o.append('\\fill[lightq] %s -- %s -- %s .. controls %s and %s .. %s -- cycle;'%(X(xX,1.0),X(xX,0),X(xN,0)+' -- '+X(xN,1.0),X(xN,2.0),X(xX,2.0),X(xX,1.0)))
        for c in ((xN,0),(xX,0),N2): o.append('\\fill[white] %s rectangle %s; \\draw[line width=0.4pt] %s rectangle %s;'%((X(c[0]-q,c[1]-q),X(c[0]+q,c[1]+q))*2))
        o.append('\\draw[line width=1.4pt] %s -- %s -- %s -- %s;'%(X(xX,1.0),X(xX,0),X(xN,0),X(xN,1.0)))
        o.append('\\draw[line width=1.2pt,dash pattern=on 1.2pt off 2pt] %s .. controls %s and %s .. %s;'%(X(xN,1.0),X(xN,2.0),X(xX,2.0),X(xX,1.0)))
        o.append('\\draw[wall,line width=1.6pt] %s -- %s;'%(X(xN-q,-q),X(xN-q,q)))                       # closed side of N_1, an end of s
        o.append(th+'] %s -- %s;'%(X(xN,0),X(xN-q,0)))
        S={'s':(xX,0,1,0),"s'":(xX,0,0,-1),'t':(xN,0,0,-1)}; y=("s","s'","t")[n]; E={}
        for k,(a,b,dx,dy) in S.items():
            if k==y: e=(N2[0]+q*dx,N2[1]+q*dy); o.append(th+'] %s -- %s;'%(X(a,b),X(*e))); o.append('\\draw[wall,line width=1.6pt] %s -- %s;'%(X(e[0]-q*dy,e[1]-q*dx),X(e[0]+q*dy,e[1]+q*dx)))
            else: e=(a+dx*(1.1 if dx else 1),b+dy*1.0); E[k]=e; o.append(th+',-%s] %s -- %s;'%(aw,X(a,b),X(*e)))
        if n==0:
            u,v=(N2[0],-.85),(N2[0],.85); o.append(th+',%s-%s] %s -- %s;'%(aw,aw,X(*u),X(*v)))
            o.append('\\draw[blk] %s .. controls %s and %s .. %s;'%(X(xX,-1.0),X(xX,-1.55),X(N2[0],-1.5),X(*u))); o.append('\\draw[blk] %s .. controls %s and %s .. %s .. controls %s and %s .. %s;'%(X(N2[0],.85),X(N2[0],1.5),X(4.25,1.3),X(4.25,0),X(4.25,-2.6),X(xN,-2.6),X(xN,-1.0)))
            lab=[(N2[0]+.24,.75,'t_2'),(xX+.3,-.8,"s'"),(xN-.28,-.75,'t_1'),(3.85,.2,None)]
        elif n==1:
            u,v=(xX-.8,-.95),(xX+.95,-.95); o.append(th+',%s-%s] %s -- %s;'%(aw,aw,X(*u),X(*v)))
            o.append('\\draw[blk] %s .. controls %s and %s .. %s;'%(X(xN,-1.0),X(xN,-1.6),X(xN+.55,-1.35),X(*u))); o.append('\\draw[blk] %s .. controls %s and %s .. %s;'%(X(*v),X(3.95,-.95),X(3.95,0),X(xX+1.1,0)))
            lab=[(xX+.75,-1.2,'t_2'),(xX+.95,.22,'s'),(xN-.28,-.75,'t_1')]
        else:
            u,v=(xN-.65,-.95),(xN+.85,-.95); o.append(th+',%s-%s] %s -- %s;'%(aw,aw,X(*u),X(*v)))
            o.append('\\draw[blk] %s .. controls %s and %s .. %s;'%(X(*v),X(xN+1.1,-1.5),X(xX,-1.6),X(xX,-1.0))); o.append('\\draw[blk] %s .. controls %s and %s .. %s .. controls %s and %s .. %s;'%(X(*u),X(-.35,-1.0),X(-.2,-2.1),X(1.7,-2.1),X(3.6,-2.1),X(4.2,0),X(xX+1.1,0)))
            lab=[(xN+.75,-.72,'t_2'),(xX+.95,.22,'s'),(xX+.28,-.8,"s'")]
        for x,y0,t in lab:
            if t: o.append('\\node[lab] at %s {$%s$};'%(X(x,y0),t))
        for x,y0,t in ((xN-.3,.75,'t_1'),(xX+.28,.75,"s'"),(1.55,.2,'s'),(1.55,1.45,'\\gamma'),(xN-.02,1.05,None)):
            if t: o.append('\\node[lab] at %s {$%s$};'%(X(x,y0),t))
        o.append('\\node[lab,anchor=east] at %s {$p$};'%X(xN-.04,1.13)); o.append("\\node[lab,anchor=west] at %s {$p'$};"%X(xX+.04,1.13))
        o.append('\\node[slab] at %s {$N_1$};'%X(xN+.47,-.19)); o.append('\\node[slab] at %s {$X$};'%X(xX+.42,-.19 if n!=0 else -.19)); d={0:(.0,.42),1:(-.45,-.42),2:(.45,-.42)}[n]
        o.append('\\node[slab] at %s {$N_2$};'%X(N2[0]+(.44 if n==0 else d[0]),N2[1]+(-.42 if n==0 else d[1]))); o.append('\\node[lab] at %s {%s};'%(X(1.75,-2.75),name))
    figure('fig_stubs.tex',pic(o),"The curve $\\gamma$ (thick; dotted outside $K$) and the three stubs, for the three possibilities for the track $y$ that $t_2$ crosses. Bold sides of $N_1$ and $N_2$ are closed. The thin dotted curves run through the parts of $S$ that belong to $Y_2$ and $Y_3$. All three stubs lie on the same side of $\\gamma$.",'fig:stubs','t')
def fig_sharp():
    """Hoffmann 1994, Fig. 1a, and two copies with one more room; corners, points and what they see: sharp.py"""
    from sharp import joined,names,PT,RP,W
    o=[]; k=5.487/24; T=lambda p:P((p[0]*k,p[1]*k)); O,H,=joined(1,0); d=names(O,H,1,0)
    for h in H: o.append('\\fill[hole] %s;'%path([(p[0]*k,p[1]*k) for p in h])); o.append('\\draw[wall] %s;'%path([(p[0]*k,p[1]*k) for p in h]))
    o.append('\\draw[wall] %s;'%path([(p[0]*k,p[1]*k) for p in O]))
    out={1:'north east',2:'north west',3:'north east',4:'south east',5:'south west',6:'north west',7:'north west',8:'north east',9:'south east',10:'south west',11:'north west',12:'north east',13:'south east',14:'south west'}
    for v,(_,a) in sorted(d.items(),key=lambda x:x[1]):
        o.append('\\fill %s circle (1.1pt);'%T(v)); o.append('\\node[slab,anchor=%s%s] at %s {$%d$};'%(out[a],',fill=white,inner sep=0.8pt,outer sep=1.6pt' if a>6 else ',inner sep=2pt',T(v),a))
    cross=lambda x,y,r:'\\draw[line width=0.7pt] (%s,%s) -- (%s,%s) (%s,%s) -- (%s,%s);'%tuple(f(z) for z in (x-r,y-r,x+r,y+r,x-r,y+r,x+r,y-r))
    side={1:(0,-1),2:(1,0),3:(1,0),4:(0,-1),5:(1,0),6:(0,-1),7:(1,0),8:(1,0)}
    for a,p in enumerate(PT,1):
        x,y=p[0]*k,p[1]*k; o.append(cross(x,y,.05)); dx,dy=side[a]; o.append('\\node[slab,anchor=%s] at (%s,%s) {$p_%d$};'%('west' if dx else 'north',f(x+.05*dx),f(y+.05*dy),a))
    o.append('\\node[lab] at (2.75,-.75) {(a)};')
    O,H=joined(2,1); k=2.552/24; sx=6.35; Q=lambda p:(p[0]*k+sx,p[1]*k)
    for h in H: o.append('\\fill[hole] %s;'%path([Q(p) for p in h])); o.append('\\draw[wall] %s;'%path([Q(p) for p in h]))
    o.append('\\draw[wall] %s;'%path([Q(p) for p in O]))
    for i in (0,1):
        for p in PT: o.append(cross(*Q((p[0]+W*i,p[1])),.035))
    for a,p in enumerate(RP,1):
        x,y=Q((p[0]+2*W,p[1])); o.append(cross(x,y,.035)); o.append('\\node[slab,anchor=%s] at (%s,%s) {$q_%d$};'%('north' if a==1 else 'north',f(x),f(y-.05),a))
    o.append('\\node[lab] at (%s,-.75) {(b)};'%f(sx+(max(p[0] for p in O))*k/2))
    figure('fig_sharp.tex',pic(o),r"""(a) The polygon of Hoffmann \cite[Fig.~1a]{Hoffmann94}, with $n=14$ and $h=2$, drawn with whole coordinates. The corners $1,\dots,6$ are $(12,0)$, $(12,10)$, $(0,10)$, $(0,21)$, $(24,21)$, $(24,0)$, and the holes are $[2,9]\times[12,19]$ and $[14,21]\times[5,16]$. The points
$p_1,\dots,p_8$ are $(1,13)$, $(5,11)$, $(4,20)$, $(13,6)$, $(18,4)$, $(22,8)$, $(10,13)$, $(16,17)$. (b) Two copies of it, joined as in \cite[Fig.~1b]{Hoffmann94} by a passage of height~$2$ and length~$19$, and a square with the side $15$ and a square hole with the side~$7$: $n=36$, $h=5$, and $10$ vertex guards are needed. The points $q_1,q_2$ lie at the height~$8$, in the middle between a side of the square and the hole.""",'fig:sharp','t')
if __name__=='__main__':
    for n in (sys.argv[1:] or [k for k in dict(globals()) if k.startswith('fig_')]): globals()[n]()
