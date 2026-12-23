"""Sharpness (Section 11): Hoffmann's polygon with whole coordinates (Fig. 1 of his paper on a small grid), chains of k copies, and for odd h one more room, a square with a square hole.
Exact visibility in whole numbers and fractions, written for this paper. Checks in each copy that the eight points of the table are seen from the four corners listed there and that nothing is seen
beyond the neighbouring piece of the passage, so that the numbers add up for every k. usage: sharp.py"""
import sys; from fractions import Fraction as F; from itertools import combinations
W=31                                                                      # from one copy to the next
HO=[[(2,19),(9,19),(9,12),(2,12)],[(14,16),(21,16),(21,5),(14,5)]]
def joined(k,e):
    """k copies of Hoffmann's polygon and e in {0,1} square rooms (side 15, hole with margin 4) on one passage of height 2; outer polygon, holes"""
    O,H=[],[]
    for i in range(k):
        x=W*i; O+=[(x+12,2 if i else 0),(x+12,10),(x,10),(x,21),(x+24,21),(x+24,2 if i<k+e-1 else 0)]; H+=[[(x+a,b) for a,b in h] for h in HO]
    if e: a=W*k+12; O+=[(a,2 if k else 0),(a,15),(a+15,15),(a+15,0)]; H.append([(a+4,11),(a+11,11),(a+11,4),(a+4,4)])
    return O,H
class Poly:
    def __init__(s,O,H):
        s.R=[O]+H; s.V=[v for r in s.R for v in r]; s.n=len(s.V); s.h=len(H); s.X=sorted({v[0] for v in s.V}); s.Y=sorted({v[1] for v in s.V})
        s.E=[(r[i-1],r[i]) for r in s.R for i in range(len(r))]; assert all((a[0]==b[0])!=(a[1]==b[1]) for a,b in s.E)
        s.c={(i,j):s.odd(F(s.X[i]+s.X[i+1],2),F(s.Y[j]+s.Y[j+1],2)) for i in range(len(s.X)-1) for j in range(len(s.Y)-1)}
    def odd(s,x,y): return sum(a[0]==b[0] and a[0]>x and min(a[1],b[1])<y<max(a[1],b[1]) for a,b in s.E)%2==1
    def near(s,A,v): return [i for i in range(len(A)-1) if A[i]<=v<=A[i+1]]
    def has(s,x,y): return any(s.c[i,j] for i in s.near(s.X,x) for j in s.near(s.Y,y))
    def sees(s,p,q):
        t={F(0),F(1)}
        for k,A in ((0,s.X),(1,s.Y)):
            if p[k]!=q[k]: t|={u for u in (F(a-p[k])/F(q[k]-p[k]) for a in A) if 0<u<1}
        t=sorted(t); return all(s.has(p[0]+(a+b)/2*(q[0]-p[0]),p[1]+(a+b)/2*(q[1]-p[1])) for a,b in zip(t,t[1:]))
    def section(s,p,x,lo,hi):
        """does p see a point of the vertical segment x, lo..hi? tries all places where visibility can change, and one point between any two"""
        y=sorted({F(lo),F(hi)}|{u for v in s.V if v[0]!=p[0] for u in [p[1]+F(x-p[0])*F(v[1]-p[1])/F(v[0]-p[0])] if lo<=u<=hi})
        return any(s.sees(p,(F(x),u)) for u in y+[(a+b)/2 for a,b in zip(y,y[1:])])
def hit(S,k):
    """can k corners hit all sets? (exact)"""
    if not S: return True
    if k==0: return False
    m=min(S,key=len); return any(hit([t for t in S if g not in t],k-1) for g in m)

# the eight points of a copy, and the corners that see them (outer corners 1..6 clockwise from the bottom left, holes 7..10 and 11..14 clockwise from the top left)
PT=[(1,13),(5,11),(4,20),(13,6),(18,4),(22,8),(10,13),(16,17)]
SEEN=[{3,4,7,10},{2,3,9,10},{4,5,7,8},{1,2,11,14},{1,6,13,14},{5,6,12,13},{2,8,9,11},{5,8,11,12}]
RP=[(14,8),(25,8)]; RS=[{1,2,5,8},{3,4,6,7}]                      # the square room: outer 1..4, hole 5..8
def names(O,H,k,e):
    """corner -> (room, number)"""
    d={}
    for i in range(k):
        x=W*i; out=[(12,0 if i==0 else 2),(12,10),(0,10),(0,21),(24,21),(24,0 if i==k-1 and not e else 2)]
        for a,v in enumerate(out): d[(v[0]+x,v[1])]=(i,a+1)
        for q in (0,1):
            for a,v in enumerate(H[2*i+q]): d[v]=(i,7+4*q+a)
    if e:
        x=W*k
        for a,v in enumerate([(12,2 if k else 0),(12,15),(27,15),(27,0)]): d[(v[0]+x,v[1])]=(k,a+1)
        for a,v in enumerate(H[2*k]): d[v]=(k,5+a)
    return d
if __name__=='__main__':
    assert not any(all(set(c)&s for s in SEEN) for c in combinations(range(1,15),3)) and not any(all(c in s for s in RS) for c in range(1,9))
    for k,e in ((1,0),(2,0),(3,0),(4,0),(0,1),(1,1),(2,1),(3,1)):
        O,H=joined(k,e); P=Poly(O,H); d=names(O,H,k,e); assert P.n==14*k+8*e==len(d) and P.h==2*k+e and set(P.V)==set(d)
        for i in range(k+e):
            for p,s in zip(*((PT,SEEN) if i<k else (RP,RS))):
                q=(p[0]+W*i,p[1]); got={d[v] for v in P.V if P.sees(v,q)}; assert got=={(i,a) for a in s},(k,e,i,p,sorted(got))
                if i: assert not P.section(q,W*(i-1)+24,0,2)               # nothing beyond the passage: so the same holds for every k
                if i<k+e-1: assert not P.section(q,W*(i+1)+12,0,2)
        print('k',k,'square room',e,': n',P.n,'h',P.h,'needs',4*k+2*e,'= floor((n+h)/4) =',(P.n+P.h)//4)
