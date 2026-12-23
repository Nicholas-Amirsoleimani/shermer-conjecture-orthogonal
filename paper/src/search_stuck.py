"""small regions with a cycle in which three T-quads are stuck (Step 1 to 3 of the last case), from prog/ring_regions.py"""
from figlib import *
import ring_regions as RR, pickle
from region import Tracks
res=[]; rng=random.Random(int(sys.argv[1])); random.seed(int(sys.argv[1]))
for it in range(int(sys.argv[2])):
    K,ring,t=RR.make(rng)
    if len(K.side)>26 or t<3: continue
    b=RR.ST['three stuck']; RR.propR(K,ring,t,rng)
    if RR.ST['three stuck']>b:
        nT=sum(r[1]=='T' for r in ring); res.append((len(K.side),nT,t,len(res),K,ring))
res.sort(key=lambda z:z[:4]); print(len(res)); pickle.dump([(z[4].side,z[4].blocks,z[4].exits,z[5],z[2]) for z in res[:40]],open(sys.argv[3],'wb'))
for n,nT,t,_,K,ring in res[:12]:
    st=[]
    for Q in ring:
        if Q[1]!='T': continue
        TV=Tracks(K,cut=Q[0],w=3,n=Q[4]); Z=TV.minimal()
        if Z is None: st.append(None); continue
        c1,c2,r=TV.cut; v,=Z-{c1,c2,r}; st.append('ring' if any(TV.of[q[0],s]==v for q in ring if q[0]!=Q[0] for s in (3,q[3])) else 'x r' if v in TV.gadj[r] else 'x c')
    print(n,'quads,',nT,'T-quads,',t,'turns; v:',st,'ring',[(q[1],q[4]) for q in ring],'blocks',[len(b) for b in K.blocks])
