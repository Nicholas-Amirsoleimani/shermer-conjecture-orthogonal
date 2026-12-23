from figlib import *
def get(seed):
    rng=random.Random(seed); random.seed(seed); r=wheels.field(rng,2) if seed%3==0 else gen.rand(rng) if seed%3==1 else gen.boxes(rng,rng.randint(4,14),span=rng.choice((None,2,4))); return Cut(ranked(r),rng)
if __name__=='__main__':
    out=[]
    for a in sys.argv[2:]:
        s,j=map(int,a.split(':')); C=get(s); m=C.regions[j]; ps=[C.pt(v) for q in m for v in C.Q[q]]; w=max(max(p[0] for p in ps)-min(p[0] for p in ps),max(p[1] for p in ps)-min(p[1] for p in ps)); sc=4.6/w
        out.append(draw_region(C,m,scale=sc,shift=(-sc*min(p[0] for p in ps),-sc*min(p[1] for p in ps)))+draw_region(C,m,scale=sc,shift=(7-sc*min(p[0] for p in ps),-sc*min(p[1] for p in ps)),tracks=True)); print(a,sorted(set(ps)))
    standalone(out,sys.argv[1])
