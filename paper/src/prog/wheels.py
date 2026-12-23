"""rooms in which regions with a cycle occur: pinwheels with something inside, distorted; optional further pillars and notches"""
import random
from geom import Room
def wheel(rng,x,y,s):
    """four pillars round a square centre, random sizes; returns list of rectangles (x1,y1,x2,y2) in a box of side 24*s"""
    R=lambda a,b: rng.randint(a,b)
    a,b,c,d=R(7,9),R(7,9),R(15,17),R(15,17)     # centre box (a..c) x (b..d)
    f=rng.random()<.5
    rc=[(R(1,5),R(1,5),c-R(0,1)-1,b-R(0,1)),       # south
        (c+R(0,1),R(1,5),R(19,23),d-R(1,2)),       # east
        (a+R(1,2),d+R(0,1),R(19,23),R(19,23)),     # north
        (R(1,5),b+R(1,2),a-R(0,1),R(19,23))]       # west
    k=rng.random()
    if k<.75:                                     # centre pillar(s)
        rc.append((R(a+2,a+3),R(b+2,b+3),R(c-3,c-2),R(d-3,d-2)))
    if k<.12: rc[-1]=(a+2,b+2,(a+c)//2-1,d-2); rc.append(((a+c)//2+1,b+2,c-2,d-2))
    if f: rc=[(24-x2,y1,24-x1,y2) for x1,y1,x2,y2 in rc]
    rc=[q for q in rc if q[2]-q[0]>=1 and q[3]-q[1]>=1]
    return [((x*24+x1),(y*24+y1),(x*24+x2),(y*24+y2)) for x1,y1,x2,y2 in rc]
def shape(rng,q):
    """rectangle pillar, perhaps with one or two bites (clockwise curve)"""
    x1,y1,x2,y2=q; w,h=x2-x1,y2-y1; t=rng.random()
    if t<.7 or w<8 or h<8: P=[(x1,y1),(x1,y2),(x2,y2),(x2,y1)]
    else:
        u,v=rng.randint(x1+2,x2-2),rng.randint(y1+2,y2-2); k=rng.randrange(4)
        P=[[(x1,y1),(x1,y2),(x2,y2),(x2,v),(u,v),(u,y1)],[(x1,v),(x1,y2),(x2,y2),(x2,y1),(u,y1),(u,v)],[(x1,y1),(x1,v),(u,v),(u,y2),(x2,y2),(x2,y1)],[(x1,y1),(x1,y2),(u,y2),(u,v),(x2,v),(x2,y1)]][k]
    return P
def field(rng,A=3):
    a,b=rng.randint(1,A),rng.randint(1,A); rc=[]
    for i in range(a):
        for j in range(b):
            if rng.random()<.85: rc+=wheel(rng,i,j,1)
            else: rc.append((i*24+3,j*24+4,i*24+20,j*24+19))
    if rng.random()<.5: rc=[q for q in rc if rng.random()<.95]
    m=8                                          # scale and shake every wall a little
    out=[]
    for q in rc:
        c=[(m*x,m*y) for x,y in shape(rng,q)]; xs={x:x+rng.randint(-3,3) for x,_ in c}; ys={y:y+rng.randint(-3,3) for _,y in c}
        out.append([(xs[x],ys[y]) for x,y in c])
    W,H=24*a*m,24*b*m; o=[(-9,-7),(W+5,-7),(W+5,H+6),(-9,H+6)]
    r=Room([o]+out,rng)
    if not r.valid(): return None
    # coordinates may still tie: use the moved ones
    if not r.general:
        c=[];k=0
        for cu in r.curves: c.append([(r.gx[k+i],r.gy[k+i]) for i in range(len(cu))]); k+=len(cu)
        r=Room(c); assert r.general
    return r
