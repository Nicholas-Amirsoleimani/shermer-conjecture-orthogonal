"""Helpers for the figures: rooms -> cutting -> colouring, and TikZ output. All rooms are computed, none is drawn by eye."""
import sys, os, random, math
sys.dont_write_bytecode=True
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,'prog')); FIG=os.path.join(HERE,'..','figs')
from geom import *; import gen, cut, wheels, endtoend as E2E
from region import Region
def ranked(r,stretch=None):
    """the same room with its wall lines at 0,1,2,... (order kept); stretch: optional dict rank->coordinate for x and y"""
    kx=sorted(set(r.X)); ky=sorted(set(r.Y)); fx={v:i for i,v in enumerate(kx)}; fy={v:i for i,v in enumerate(ky)}; c=[]; b=0
    for cu in r.curves: c.append([(fx[r.X[b+i]],fy[r.Y[b+i]]) for i in range(len(cu))]); b+=len(cu)
    return Room(c)
class Cut:
    """room r, quads Q (corner tuples, counterclockwise, black first), links, regions"""
    def __init__(s,r,rng):
        s.r=r; s.Q=cut.cutting(r,check=True,rng=rng); L=cut.check_cutting(r,s.Q); s.adj={q:[L.get((q,p)) for p in range(4)] for q in range(len(s.Q))}
        s.deg={q:sum(a is not None for a in s.adj[q]) for q in s.adj}; s.straight={q:s.deg[q]==2 and (s.adj[q][0] is None)==(s.adj[q][2] is None) for q in s.adj}
        s.region={}; s.regions=[]
        for q in s.adj:
            if s.straight[q] or q in s.region: continue
            m=[q]; s.region[q]=len(s.regions)
            for x in m:
                for a in s.adj[x]:
                    if a and not s.straight[a[0]] and a[0] not in s.region: s.region[a[0]]=len(s.regions); m.append(a[0])
            s.regions.append(m)
    def pt(s,v): return (s.r.gx[v],s.r.gy[v])
    def colouring(s,rng):
        K=Region(); K.side=[[('L',a[0],a[1]) if a else ('C',) for a in s.adj[q]] for q in s.adj]; b=K.parity(); b={q:b[q] for q in s.adj}
        S=E2E.solve(s.adj,b,rng); lab={v:set() for v in range(s.r.n)}; br=[]
        for q in s.adj:
            for i in range(4):
                lab[s.Q[q][i]].add(S[q,i][0]); lab[s.Q[q][(i+1)%4]].add(S[q,i][1])
                if S[q,i][0]!=S[q,(i-1)%4][1]: br.append((q,i))
        return S,lab,br
    def fat(s):
        """least ratio (smallest height / longest side) over the quads"""
        m=9
        for q in s.Q:
            P=[s.pt(v) for v in q]
            for i in range(4):
                a,b,c=P[i-1],P[i],P[(i+1)%4]; ar=abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])); m=min(m,ar/max(math.dist(a,b),math.dist(b,c),math.dist(a,c))**2)
        return m
def f(x): return ('%.3f'%x).rstrip('0').rstrip('.') if '.' in '%.3f'%x else '%.3f'%x
def P(p): return '(%s,%s)'%(f(p[0]),f(p[1]))
def path(ps,close=True): return ' -- '.join(P(p) for p in ps)+(' -- cycle' if close else '')
def mid(a,b): return ((a[0]+b[0])/2,(a[1]+b[1])/2)
def inward(prev,v,nxt,reflex,d):
    """point at distance d from corner v on the bisector of the angle inside the room"""
    u=lambda p:((p[0]-v[0])/math.dist(p,v),(p[1]-v[1])/math.dist(p,v)); a,b=u(prev),u(nxt); w=(a[0]+b[0],a[1]+b[1]); l=math.hypot(*w); s=-1 if reflex else 1
    return (v[0]+s*d*w[0]/l,v[1]+s*d*w[1]/l)
def wedge(C,q,i,T,d=.3):
    """small black sector at corner i of quad q: a break"""
    v,a,b=C.pt(C.Q[q][i]),C.pt(C.Q[q][i-1]),C.pt(C.Q[q][(i+1)%4]); h=lambda p:(v[0]+d*(p[0]-v[0])/math.dist(p,v),v[1]+d*(p[1]-v[1])/math.dist(p,v))
    A=math.degrees(math.atan2(b[1]-v[1],b[0]-v[0])); B=math.degrees(math.atan2(a[1]-v[1],a[0]-v[0]))
    while B<A: B+=360
    return '\\fill[black] %s -- %s arc[start angle=%s,end angle=%s,radius=%s] -- cycle;'%(P(T(v)),P(T(h(b))),f(A),f(B),f(math.dist(T(h(b)),T(v))))
def draw_room(C,lab=None,br=(),scale=.6,fill=lambda q:True,labdist=.33,guards=None,shift=(0,0),hatch=True,dark=lambda q:False):
    """TikZ lines for a room: quads (regions grey, straight quads white), links dashed, walls, corners; holes hatched"""
    o=[]; r=C.r; T=lambda p:((p[0]*scale+shift[0]),(p[1]*scale+shift[1])); pt=lambda v:T(C.pt(v))
    for q in range(len(C.Q)):
        if dark(q): o.append('\\fill[darkq] %s;'%path([pt(v) for v in C.Q[q]]))
        elif not C.straight[q] and fill(q): o.append('\\fill[lightq] %s;'%path([pt(v) for v in C.Q[q]]))
    b=len(r.curves[0])
    for cu in r.curves[1:]:
        if hatch: o.append('\\fill[hole] %s;'%path([pt(b+i) for i in range(len(cu))]))
        b+=len(cu)
    for q in C.adj:
        for i in range(4):
            a=C.adj[q][i]
            if a and (q,i)<tuple(a): o.append('\\draw[link] %s;'%path([pt(C.Q[q][i]),pt(C.Q[q][(i+1)%4])],False))
    for q,i in br: o.append(wedge(C,q,i,T))
    b=0
    for cu in r.curves: o.append('\\draw[wall] %s;'%path([pt(b+i) for i in range(len(cu))])); b+=len(cu)
    if lab is not None:
        for v in range(r.n):
            p=inward(C.pt(r.pv[v]),C.pt(v),C.pt(r.nx[v]),r.reflex[v],-labdist*(1.25 if len(lab[v])>1 else 1)); s=','.join(str(c+1) for c in sorted(lab[v])); o.append('\\node[slab,fill=white,inner sep=0.6pt] at %s {%s};'%(P(T(p)),s))
    for v in range(r.n):
        o.append('\\node[%s] at %s {};'%('bc' if r.black[v] else 'wc',P(pt(v))))
        if guards and v in guards: o.append('\\draw[line width=0.6pt] %s circle (3.7pt);'%P(pt(v)))
    return o
def standalone(bodies,name,cols=2):
    """a test page with several pictures"""
    pre=open(os.path.join(HERE,'p0_preamble.tex')).read()
    open(name,'w').write(pre+'\\begin{document}\n'+'\n\n\\bigskip\n'.join('\\begin{tikzpicture}\n'+'\n'.join(b)+'\n\\end{tikzpicture}' for b in bodies)+'\n\\end{document}\n')
def figure(name,body,caption,label,pos='ht'):
    open(os.path.join(FIG,name),'w').write('% computed; do not edit\n\\begin{figure}['+pos+']\n\\centering\n'+body+'\n\\caption{'+caption+'}\\label{'+label+'}\n\\end{figure}\n')
def pic(lines,opt=''): return '\\begin{tikzpicture}'+('['+opt+']' if opt else '')+'\n'+'\n'.join(lines)+'\n\\end{tikzpicture}'
def stretched(curves,xs,ys):
    """order-preserving change of the wall lines"""
    assert all(a<b for a,b in zip(xs,xs[1:])) and all(a<b for a,b in zip(ys,ys[1:]))
    r=Room([[(xs[x],ys[y]) for x,y in c] for c in curves]); assert r.general; return r
def draw_region(C,m,scale=1.,shift=(0,0),tracks=False,exits=True,arrow=.45,names=None,trackstyle='track'):
    """one region alone: quads grey, links inside dashed, walls bold, exits dashed with an arrow outwards; tracks as lines through the middles of the sides"""
    o=[]; T=lambda p:((p[0]*scale+shift[0]),(p[1]*scale+shift[1])); pt=lambda v:T(C.pt(v)); M=set(m); vs=set()
    for q in m: o.append('\\fill[lightq] %s;'%path([pt(v) for v in C.Q[q]])); vs|=set(C.Q[q])
    side=lambda q,i:(pt(C.Q[q][i]),pt(C.Q[q][(i+1)%4]))
    out={}
    for q in m:
        for i in range(4):
            a,b=side(q,i); x=C.adj[q][i]; d=((b[1]-a[1]),-(b[0]-a[0])); l=math.hypot(*d); d=(d[0]/l,d[1]/l); c=mid(a,b); out[q,i]=(c,d)
            if x is None: o.append('\\draw[wall] %s;'%path([a,b],False))
            elif x[0] not in M or (q,i)<tuple(x): o.append('\\draw[link] %s;'%path([a,b],False))
            if x is not None and x[0] not in M and exits and not tracks: o.append('\\draw[exit] %s -- %s;'%(P((c[0]+.06*d[0],c[1]+.06*d[1])),P((c[0]+arrow*d[0],c[1]+arrow*d[1]))))
    if tracks:
        done=set()
        for q in m:
            for i in range(4):
                x=C.adj[q][i]
                if (q,i) in done or (x is not None and x[0] in M): continue
                ps=[]; e=[('o' if x else 'c',q,i)]; a,j=q,i
                while True:
                    done.add((a,j)); ps.append(out[a,j][0]); j=(j+2)%4; y=C.adj[a][j]
                    if y is None or y[0] not in M: done.add((a,j)); ps.append(out[a,j][0]); e.append(('o' if y else 'c',a,j)); break
                    a,j=y
                for h,(k,a,j) in ((0,e[0]),(-1,e[1])):
                    c,d=out[a,j]
                    if k=='o': z=(c[0]+arrow*d[0],c[1]+arrow*d[1]); ps=[z]+ps if h==0 else ps+[z]
                s=('Stealth' if e[0][0]=='o' else 'Bar')+'-'+('Stealth' if e[1][0]=='o' else 'Bar')
                s=s.replace('Stealth','{Stealth[length=5pt]}').replace('Bar','{Circle[length=3.6pt]}')
                o.append('\\draw[%s,%s,rounded corners=3pt] %s;'%(trackstyle,s,path(ps,False)))
    for v in sorted(vs): o.append('\\node[%s] at %s {};'%('bc' if C.r.black[v] else 'wc',P(pt(v))))
    return o
