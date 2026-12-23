"""The whole proof of the paper as an algorithm: Section 2 (sweep.py), regions and corridors (Section 5), regions without a cycle (Sections 6 to 8),
regions with a cycle (ring_new.py, Section 9), and the colouring; everything is checked from the definitions and the guards are counted.
usage: whole.py seed number wheels|rooms"""
import ring_new                                                                 # first: sets the path
from figlib import *; import sweep, cut, gen, wheels, ring_regions as RR, endtoend as E2E
from collections import Counter
RR.propR=ring_new.propR; cut.cutting=lambda r,check=False,rng=None: sweep.sweep(r)
if __name__=='__main__':
    seed,N,kind=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; rng=random.Random(seed); random.seed(seed); d=0; mn=mh=0
    while d<N:
        r=wheels.field(rng) if kind=='wheels' else gen.rand(rng) if rng.random()<.6 else gen.boxes(rng,rng.randint(4,40),span=rng.choice((None,2,4)))
        if r is None or r.n>220: continue
        r=ranked(r); sweep.check(r,sweep.sweep(r)); n,h=E2E.room(r,rng); d+=1; mn=max(mn,n); mh=max(mh,h)
    print('whole.py',kind,'seed',seed,'rooms',d,'largest n',mn,'largest h',mh,'no assertion failed')
    for C in (E2E.CT,ring_new.CN,E2E.TR.ST):
        for k in sorted(C): print('  ',k,C[k])
