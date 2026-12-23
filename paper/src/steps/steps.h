// Section 9 of the paper carried out step by step on one region, every intermediate claim asserted.
#pragma once
#include "close.h"
#include "gen.h"
#include <memory>
extern map<string,long long> C;   // counters
extern long long nFail; extern int maxPrint; extern bool control; 
inline void failure(const string&name,const Region&R){ nFail++; C["FAIL "+name]++; if(maxPrint-->0) printf("FAIL %s: %s\n",name.c_str(),R.str().c_str()); }
#define REQ(c,name) do{ C[string("claim ")+name]++; if(!(c)) failure(name,R); }while(0)
struct Obstr{ M Z; int kappa,x,lambda,eps; vector<array<int,3>> link; }; // link: (block, exit p in the arm, exit p' outside)
struct LevelData{ Level L; bool fairAll=false; vector<int> f; vector<Obstr> Zs; vector<M> dense; bool skipped=false; };
inline int kOf(const Tracks&K,const Level&L,int a){ return K.tr[L.t[a].q[0]][L.t[a].s[0]]; }
inline M toK(const Tracks&K,const Level&L,M Z){ M r=0; for(;Z;Z&=Z-1) r|=1ull<<kOf(K,L,LOW(Z)); return r; }
inline M toL(const Tracks&K,const Level&L,M Zk){ M r=0; for(int a=0;a<L.nt;a++) if(Zk>>kOf(K,L,a)&1) r|=1ull<<a; return r; }
inline void denseSets(const Level&L,M U,bool ad,set<M>&out,size_t cap){ U=L.core(U,ad); if(!U||out.count(U)||out.size()>=cap) return; out.insert(U); for(M m=U;m;m&=m-1) denseSets(L,U&~(m&-m),ad,out,cap); }
inline Obstr measure(const Level&L,M Z){ Obstr o; o.Z=Z; o.kappa=L.comps(Z); o.x=L.loose(Z,Z); o.lambda=L.loss(Z,Z,true); o.eps=((Z>>L.c1&1)&&(Z>>L.c2&1))+((Z>>L.c2&1)&&(Z>>L.r&1)); return o; }
// Lemma 9.2 for given W and Y (ad: with the additional crossings)
struct Bad{ int beta,rho,x,lambda; vector<array<int,3>> quads; };
inline Bad lemma92(const Level&L,M Y,M W,bool ad){ Bad b; b.beta=0; b.rho=ad&&(Y>>L.r&1); for(int q=0;q<L.R->n;q++){ int a=L.tr[q][0],c=L.tr[q][1]; bool ya=Y>>a&1,yc=Y>>c&1,wa=W>>a&1,wc=W>>c&1; if(ya==yc||!wa||!wc) continue; int t=ya?a:c,o=ya?c:a; if(!L.endClosed(t,q)){ b.beta++; b.quads.push_back({q,t,o}); } } b.x=L.loose(Y,W); b.lambda=L.loss(Y,W,ad); return b; }
inline bool allK3(const Level&L,M Y,M W,bool ad){ for(M m=Y;m;m&=m-1) if(L.k(W,LOW(m),ad)<3) return false; return true; }
inline void checkLemma92(const Region&R,const Level&L,Rng&g,int reps){ M A=L.all(); for(int i=0;i<reps;i++){ M W=A; if(rnd(g,3)) for(int a=0;a<L.nt;a++) if(coin(g,.2)) W&=~(1ull<<a); M Y=0; for(M m=W;m;m&=m-1){ int a=LOW(m); if(a!=L.c1&&a!=L.c2&&L.k(W,a,true)>=3) Y|=1ull<<a; } if(rnd(g,2)) for(M m=Y;m;m&=m-1) if(coin(g,.3)) Y&=~(m&-m); if(!Y) continue; Bad b=lemma92(L,Y,W,true); 
#ifdef CONTROL_RHO
    REQ(b.beta>=1+b.x+b.lambda,"Lemma 9.2 (control: without rho)");
#else
    REQ(b.beta+b.rho>=1+b.x+b.lambda,"Lemma 9.2");
#endif
 if(b.beta+b.rho==1+b.x+b.lambda) C["Lemma 9.2 tight"]++; } }
inline void finish(const Region&R,const Tracks&K,const Level&L,const Col&c,const vector<int>&f,const Level&H,int skip,const string&how){ // f: assignment at level H
  Verdict v=judge(R,c); REQ(v.valid,how+": is a colouring"); REQ(v.breaks<=1,how+": at most one break"); REQ(v.bad==0,how+": no bad block");
  bool ax=true; for(size_t e=0;e<R.exits.size();e++) if(v.axis[e]!=f[H.exitTrack(e)]) ax=false; REQ(ax,how+": axes of the exits"); REQ(endsOpposite(R,K,c,skip),how+": opposite ends"); C[how+" breaks="+to_string(v.breaks)]++; (void)L; }
inline Col startColouring(const Region&R,const Level&L,const vector<int>&f,Rng&g){ Col c(R.n); int q=rnd(g,R.n); int x=rnd(g,4); paint(R,L,f,c,q,0,x,x^f[L.tr[q][0]],-1); return c; }
inline void analyse(const Region&R,const Tracks&K,LevelData&D,Rng&g,bool full){ Level&L=D.L; M A=L.all(); bool turn=L.turn; D.f.assign(L.nt,0);
  // G_i is a tree
  { int e=0; for(int a=0;a<L.nt;a++) e+=PC(L.adj[a]); REQ(L.nt==R.n+1&&L.comps(A)==1&&e==2*R.n,"G_i is a tree"); for(auto&t:L.t) if(t.nEnds!=2) failure("two ends",R); }
  vector<int> ord; M U=L.core(A,turn,&ord); vector<int> f(L.nt,0);
  if(!turn){ REQ(U==0,"no turn: always fair"); }
  if(U&&full){ set<M> ds; denseSets(L,U,true,ds,1500); if(ds.size()<1500) D.dense.assign(ds.begin(),ds.end()); }
  if(U){ if(L.solve(U,f,turn,g)) D.fairAll=true; else D.fairAll=false; } else D.fairAll=true;
  if(D.fairAll){ M W=U; for(int i=(int)ord.size()-1;i>=0;i--){ W|=1ull<<ord[i]; bool ok=L.extend(W,ord[i],f,turn,g); REQ(ok,"Lemma 6.1 extends"); if(!ok) return; } D.f=f;
    Col c=startColouring(R,L,f,g);
    if(turn){ REQ(f[L.c1]!=f[L.c2]&&f[L.c1]!=f[L.r]&&f[L.c2]!=f[L.r],"three axes at Q_i"); bool ok=closeI(R,L,f,c); REQ(ok,"Lemma 9.1(i) runs"); if(ok) finish(R,K,L,c,f,L,kOf(K,L,L.c1),"cut fair, 9.1(i)"); }
    else { bool ok=closeII(R,L,c); REQ(ok,"no turn: same pair at the cut"); if(ok) finish(R,K,L,c,f,L,-1,"no turn, 9.1(ii)"); }
    return; }
  if(!full) return;
  set<M> ds; denseSets(L,U,true,ds,3000); if(ds.size()>=3000){ D.skipped=true; C["skipped (many dense sets)"]++; return; }
  D.dense.assign(ds.begin(),ds.end()); sort(D.dense.begin(),D.dense.end(),[](M a,M b){ return PC(a)<PC(b)||(PC(a)==PC(b)&&a<b); });
  int best=99; vector<int> h; for(M Z:D.dense){ if(PC(Z)>best) break; if(!L.solve(Z,h,true,g)){ best=PC(Z); D.Zs.push_back(measure(L,Z)); } }
  if(D.Zs.empty()){ failure("a smallest set exists",R); return; }
  C["obstructed cuts"]++;
}
inline void steps1to4(const Region&R,const Tracks&K,LevelData&D,const vector<LevelData>&V){ Level&L=D.L; auto has=[](M m,int a){ return (m>>a&1)!=0; };
  for(Obstr&o:D.Zs){ M Z=o.Z; C["smallest sets"]++; REQ(R.tau>=2,"Step 1: more than one turn"); C["smallest set size "+to_string(PC(Z))+" kappa "+to_string(o.kappa)+" x "+to_string(o.x)+" lambda "+to_string(o.lambda)]++;
    int e=0; for(M m=Z;m;m&=m-1) e+=PC(L.adj[LOW(m)]&Z); e/=2; REQ(e==PC(Z)-o.kappa,"Step 1: e=|Z|-kappa");
    int z=0,open=0; for(M m=Z;m;m&=m-1) for(int i=0;i<2;i++){ int ty=L.t[LOW(m)].type[i]; z+=ty==1; open+=ty==0; } int delta=has(Z,L.c1)+has(Z,L.c2); REQ(z>=e+o.x,"Step 1: z>=e+x"); REQ(open==2*PC(Z)-delta-z,"Step 1: number of open ends");
    int sk=0; for(M m=Z;m;m&=m-1) sk+=L.k(Z,LOW(m),true)-3; REQ(o.kappa+o.x+o.lambda+sk<=2*o.eps-delta,"(9.1)"); REQ(has(Z,L.c1)&&has(Z,L.c2)&&has(Z,L.r),"Step 1: contains c',c'',r");
    M Zk=toK(K,L,Z); REQ(PC(Zk)==PC(Z)-1,"Step 1: |Z|-1 tracks of K"); bool some=false; for(auto&E:V) if(!has(Zk,kOf(K,E.L,E.L.c1))) some=true; if(some) REQ(o.kappa==2&&o.x==0&&o.lambda==0&&sk==0,"(9.2)"); REQ(o.x+o.lambda<=1,"(9.3)");
    M Y=Z&L.arm; Bad b=lemma92(L,Y,Z,true); REQ(b.beta==0&&b.lambda==0&&b.x==0,"Step 2");
    for(auto&E:V) if(E.L.pos!=L.pos) REQ((Z&L.armOf(E.L.pos))==0,"Step 3");
    o.link.clear(); for(size_t p=0;p<R.exits.size();p++) if(has(Y,L.exitTrack(p))&&L.even[R.blk[p]]) for(size_t q=0;q<R.exits.size();q++) if(R.blk[q]==R.blk[p]&&has(Z&~L.arm,L.exitTrack(q))) o.link.push_back({R.blk[p],(int)p,(int)q});
    REQ(!o.link.empty(),"Step 4: linking block"); for(auto&l:o.link) REQ((L.supp[l[0]]&~Z)==0&&has(L.supp[l[0]],L.exitTrack(l[1])),"Step 4: supp(B_i) in Z_i");
    // my own remark: with kappa=2, or kappa+x+lambda=2, the smallest set has four tracks
    if(o.kappa+o.x+o.lambda==2) REQ(PC(Z)==4,"remark: kappa+x+lambda=2 gives four tracks");
    if(o.kappa==2) REQ(!has(L.compOf(Z,L.c1),L.c2),"remark: kappa=2 separates c',c''");
    if(o.kappa==1&&o.x==1){ REQ(PC(Z)==4,"other Step 6: four tracks"); int v=LOW(Z&~(1ull<<L.c1)&~(1ull<<L.c2)&~(1ull<<L.r)); int kc=kOf(K,L,L.c1),kv=kOf(K,L,v),oc=0,ov=0; bool inB=true; for(size_t e2=0;e2<R.exits.size();e2++){ int tk=K.exitTrack(e2); if(tk==kc) oc++; if(tk==kv){ ov++; bool f=false; for(auto&l:o.link) if(l[2]==(int)e2) f=true; if(!f) inB=false; } } REQ(oc==0&&ov==1&&inB,"other Step 7: c_i and v_i have one open end together, in B_i"); REQ(R.tau==2,"other Step 7: two turns"); }
  } }
struct FJ{ M F; Bad b; };
inline FJ setF(const Tracks&K,const Level&Li,M Zi,const Level&Lj,M Zj){ M in=toL(K,Lj,toK(K,Li,Zi)); FJ r; r.F=Zj&~in&~Lj.arm; r.b=lemma92(Lj,r.F,Zj,true); return r; }
inline void pairStep5(const Region&R,const Tracks&K,const LevelData&A,const LevelData&B,const Obstr&oi,const Obstr&oj){ // cuts i=A and j=B both obstructed; c_j in Z_i ?
  M Zk=toK(K,A.L,oi.Z); int cj=kOf(K,B.L,B.L.c1); C["pairs"]++; for(auto&li:oi.link) for(auto&lj:oj.link) REQ(li[0]!=lj[0],"Step 4: B_i != B_j"); 
  for(auto&l:oj.link) if(oi.Z>>A.L.exitTrack(l[2])&1) REQ(!A.L.served(l[2],oi.Z),"(9.4)");
  if(!(Zk>>cj&1)) return; C["pairs with c_j in Z_i"]++;
  FJ f=setF(K,A.L,oi.Z,B.L,oj.Z); bool ne=f.F!=0; REQ(!(f.F>>B.L.c1&1)&&!(f.F>>B.L.c2&1)&&!(f.F>>B.L.r&1),"Step 5: F_j without c_j,r_j");
  if(ne) REQ(1+f.b.x+f.b.lambda<=f.b.beta&&f.b.beta<=oi.x,"(9.5)"); if(oi.x==0) REQ(!ne&&oi.lambda>=1,"Step 5: x=0 gives F_j empty and lambda>=1"); if(oi.x>=1) REQ(oi.lambda==0,"Step 5: x>=1 gives lambda=0");
  REQ(oi.x+oi.lambda==1&&oi.kappa==1,"Step 5: x+lambda=1"); C["pairs with c_j in Z_i, x="+to_string(oi.x)+" lambda="+to_string(oi.lambda)]++; 
  REQ(oi.x==0,"remark: two obstructed cuts and c_j in Z_i force x=0"); }
inline void tripleSteps(const Region&R,const Tracks&K,array<const LevelData*,3> A,array<const Obstr*,3> o,Rng&g){ C["triples with three obstructed cuts"]++; auto has=[](M m,int a){ return (m>>a&1)!=0; };
  array<M,3> Zk; int v[3]; for(int i=0;i<3;i++) Zk[i]=toK(K,A[i]->L,o[i]->Z);
  for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(i!=j) REQ(!has(Zk[i],kOf(K,A[j]->L,A[j]->L.c1)),"Step 5: c_j not in Z_i");
  for(int i=0;i<3;i++){ const Level&L=A[i]->L; M Z=o[i]->Z; REQ(o[i]->kappa==2&&o[i]->x==0&&o[i]->lambda==0,"after Step 5: kappa=2, no loose end, no loss"); REQ(PC(Z)==4,"Step 6: four tracks"); if(PC(Z)!=4) return; M rest=Z&~(1ull<<L.c1)&~(1ull<<L.c2)&~(1ull<<L.r); v[i]=LOW(rest); REQ(!has(L.compOf(Z,L.c1),L.c2),"Step 6: c',c'' in different components");
    int cr=PC(L.adj[v[i]]&Z); REQ(cr==1,"Step 6: v_i crosses exactly one"); int x=LOW(L.adj[v[i]]&Z); C[string("v_i crosses ")+(x==L.r?"r_i":x==L.c1?"c_i'":"c_i''")]++; M ringTracks=0; for(size_t q=0;q<R.ring.size();q++) ringTracks|=1ull<<K.tr[R.ring[q]][R.rout[q]]; C[string("v_i is ")+(has(ringTracks,kOf(K,L,v[i]))?"a track with ring links":"no track with ring links")]++;
    set<int> bl; for(M m=Z&~(1ull<<v[i])&~(1ull<<x);m;m&=m-1){ M s=(1ull<<v[i])|(m&-m); int cnt=0; for(int b=0;b<R.nB;b++) if(L.even[b]&&L.supp[b]==s){ cnt++; bl.insert(b); } REQ(cnt==1,"Step 6: the two supports"); } bool in=true; for(size_t e=0;e<R.exits.size();e++) if(has(Z,L.exitTrack(e))&&!bl.count(R.blk[e])) in=false; REQ(in,"Step 6: open ends lie in the two blocks"); }
  for(int i=0;i<3;i++) for(int j=i+1;j<3;j++){ REQ((Zk[i]&Zk[j])==0,"Step 7: disjoint"); bool cross=false; for(M m=Zk[i];m;m&=m-1) if(K.adj[LOW(m)]&Zk[j]) cross=true; REQ(!cross,"Step 7: no crossing"); }
  // Step 8 at level 1
  const Level&L=A[0]->L; int perm[3]={1,2,3}; shuffle(perm,perm+3,g); vector<int> f(L.nt,0); M V=0; int d[3];
  for(int i=0;i<3;i++){ d[i]=perm[i];
#ifdef CONTROL_AXES
    if(i==2) d[i]=perm[1]; // control: only two different axes on c_1,c_2,c_3
#endif
    int o1=d[i]%3+1,o2=6-d[i]-o1; if(coin(g,.5)) swap(o1,o2); M m=toL(K,L,Zk[i]); V|=m; int kc=kOf(K,A[i]->L,A[i]->L.c1),kr=kOf(K,A[i]->L,A[i]->L.r); for(;m;m&=m-1){ int a=LOW(m),k=kOf(K,L,a); f[a]=k==kc?d[i]:k==kr?o1:o2; } }
  REQ(L.fair(V,f,false,V),"Step 8: fair on V");
  for(int rep=0;rep<3;rep++){ M W=V; for(int a=0;a<L.nt;a++) if(coin(g,.6)) W|=1ull<<a; if(W==V) continue; bool all=allK3(L,W&~V,W,false); REQ(!all,"Step 8: some k_W<=2 outside V"); }
  vector<int> ord; M U=L.core(L.all(),false,&ord,V); REQ(U==V,"Step 8: taking away reaches V"); if(U!=V) return; M W=V; for(int i=(int)ord.size()-1;i>=0;i--){ W|=1ull<<ord[i]; bool ok=L.extend(W,ord[i],f,false,g); REQ(ok,"Step 8: extension"); if(!ok) return; } REQ(L.fair(L.all(),f,false,L.all()),"Step 8: phi fair on all tracks of K_1");
  // Step 9
  Col c=startColouring(R,L,f,g); auto axis=[&](int q,int s){ return c[q][s][0]^c[q][s][1]; }; for(int i=0;i<3;i++){ const Level&Li=A[i]->L; REQ(axis(Li.Q,Li.E)==d[i]&&axis(Li.Q2,Li.E2)==d[i],"Step 9: axis of l_i"); }
  int D0=c[L.Q][L.E][0]^c[L.Q2][L.E2][1],D1=c[L.Q][L.E][1]^c[L.Q2][L.E2][0]; REQ(D0==D1,"Step 9: one vector Delta"); int J=0; for(int i=1;i<3;i++) if(D0==d[i]) J=i; if(D0==0||D0==d[0]) J=0; else REQ(J>0,"Step 9: Delta=d_j");
  C["Step 9: closed at "+string(D0==0?"Q_1, Delta=0":J==0?"Q_1, Delta=d_1":"Q_j, Delta=d_j")]++;
  if(J){ const Level&Lj=A[J]->L; vector<int> seen(R.n,0),st={L.Q2}; seen[L.Q2]=1; while(!st.empty()){ int q=st.back(); st.pop_back(); for(int s=0;s<4;s++) if(R.nb[q][s]>=0&&!L.isCut(q,s)&&!Lj.isCut(q,s)&&!seen[R.nb[q][s]]){ seen[R.nb[q][s]]=1; st.push_back(R.nb[q][s]); } } REQ(!seen[L.Q]&&seen[Lj.Q]!=seen[Lj.Q2],"Step 9: two parts"); for(int q=0;q<R.n;q++) if(seen[q]) for(int s=0;s<4;s++){ c[q][s][0]^=D0; c[q][s][1]^=D0; }
    REQ(c[L.Q][L.E][0]==c[L.Q2][L.E2][1]&&c[L.Q][L.E][1]==c[L.Q2][L.E2][0],"Step 9: fits at l_1"); }
  bool ok=closeII(R,A[J]->L,c); REQ(ok,"Step 9: same pair at l_j"); if(ok) finish(R,K,A[J]->L,c,f,L,-1,"three cuts obstructed, 9.1(ii)"); C["three cuts obstructed: tau="+to_string(R.tau)+" T="+to_string(R.T.size())]++; }
// Step 5 with weaker hypotheses: any sets D_i with k>=3 (they contain c',c'',r_i by Step 1), not only smallest sets without a fair assignment
inline void weakStep5(const Region&R,const Tracks&K,vector<LevelData>&V,Rng&g){ int n=V.size(); if(n<3) return; auto has=[](M m,int a){ return (m>>a&1)!=0; };
  auto linked=[&](const Level&L,M Z,vector<array<int,3>>&l){ l.clear(); for(size_t p=0;p<R.exits.size();p++) if(has(Z&L.arm,L.exitTrack(p))&&L.even[R.blk[p]]&&!(L.supp[R.blk[p]]&~Z)) for(size_t q=0;q<R.exits.size();q++) if(R.blk[q]==R.blk[p]&&has(Z&~L.arm,L.exitTrack(q))) l.push_back({R.blk[p],(int)p,(int)q}); return !l.empty(); };
  for(int rep=0;rep<6;rep++){ int p[3]; p[0]=rnd(g,n); do p[1]=rnd(g,n); while(p[1]==p[0]); do p[2]=rnd(g,n); while(p[2]==p[0]||p[2]==p[1]); LevelData*A[3]; M Z[3]; vector<array<int,3>> lk[3]; bool ok=true,li[3]; for(int i=0;i<3;i++){ A[i]=&V[p[i]]; if(A[i]->dense.empty()){ ok=false; break; } Z[i]=A[i]->dense[rnd(g,A[i]->dense.size())]; li[i]=linked(A[i]->L,Z[i],lk[i]); } if(!ok) continue; C["weak triples"]++;
    Obstr o=measure(A[0]->L,Z[0]); M Zk=toK(K,A[0]->L,Z[0]); bool j=has(Zk,kOf(K,A[1]->L,A[1]->L.c1)),h=has(Zk,kOf(K,A[2]->L,A[2]->L.c1)); REQ(o.x+o.lambda<=1&&has(Z[0],A[0]->L.c1)&&has(Z[0],A[0]->L.c2)&&has(Z[0],A[0]->L.r),"weak: Step 1"); if(j) C["weak: c_j in D_i, x="+to_string(o.x)+" lambda="+to_string(o.lambda)+(li[1]?" j linked":" j not linked")]++;
    if(j){ FJ f=setF(K,A[0]->L,Z[0],A[1]->L,Z[1]); if(f.F) REQ(1+f.b.x+f.b.lambda<=f.b.beta&&f.b.beta<=o.x,"weak: (9.5)"); if(li[1]&&o.x==0) REQ(!f.F&&o.lambda>=1,"weak: x=0");
      if(li[1]&&o.x==1){ bool out=true; for(auto&l:lk[1]) if(has(o.Z,A[0]->L.exitTrack(l[2]))) out=false; REQ(out,"weak: x=1: p_j' not on Z_i"); C["weak: x=1, c_j in D_i, linked: F_j not empty"]+=f.F!=0; }
      if(h&&o.x==1){ FJ f2=setF(K,A[0]->L,Z[0],A[2]->L,Z[2]); if(f.F&&f2.F){ C["weak: x=1, F_j and F_h not empty"]++; M Fk=toK(K,A[1]->L,f.F),Hk=toK(K,A[2]->L,Z[2]); REQ((Fk&~Hk)==0,"weak: F_j in Z_h"); M F2=toK(K,A[2]->L,f2.F); REQ((Fk&~F2)==0&&(F2&~Fk)==0,"weak: F_j = F_h"); } }
      if(h&&li[1]&&li[2]) failure("weak: Step 5 for linked sets",R); }
    if(li[0]&&li[1]&&li[2]){ C["weak: three linked sets"]++; } } }

// the same for pairs: D_i with k>=3 that contains c_j, D_j with k>=3 (and with a linking block, or without)
extern Region smpl; extern bool haveSample; extern string smplNote;
inline void weakPairs(const Region&R,const Tracks&K,vector<LevelData>&V){ int n=V.size(); auto has=[](M m,int a){ return (m>>a&1)!=0; };
  for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(i!=j) for(M Zi:V[i].dense){ const Level&L=V[i].L,&Lj=V[j].L; if(!has(toK(K,L,Zi),kOf(K,Lj,Lj.c1))) continue; Obstr o=measure(L,Zi); for(M Zj:V[j].dense){ bool li=false,on=false; for(size_t p=0;p<R.exits.size();p++) if(has(Zj&Lj.arm,Lj.exitTrack(p))&&Lj.even[R.blk[p]]&&!(Lj.supp[R.blk[p]]&~Zj)) for(size_t q=0;q<R.exits.size();q++) if(R.blk[q]==R.blk[p]&&has(Zj&~Lj.arm,Lj.exitTrack(q))){ li=true; if(has(Zi,L.exitTrack(q))) on=true; }
      FJ f=setF(K,L,Zi,Lj,Zj); C["weak pair: x="+to_string(o.x)+" lambda="+to_string(o.lambda)+(li?" linked":" not linked")+(f.F?" F_j not empty":" F_j empty")]++; if(f.F) REQ(1+f.b.x+f.b.lambda<=f.b.beta&&f.b.beta<=o.x,"weak pair: (9.5)"); if(li&&o.x==0) REQ(!f.F&&o.lambda>=1,"weak pair: x=0"); if(li&&o.x==1) REQ(!on&&f.F&&o.lambda==0,"weak pair: x=1, p_j' in F_j");
      if(li&&o.x==1&&(!haveSample||R.n<smpl.n)){ haveSample=true; smpl=R; smplNote="cut i at ring quad "+to_string(L.Q)+", cut j at ring quad "+to_string(Lj.Q)+", |D_i|="+to_string(PC(Zi))+", |D_j|="+to_string(PC(Zj))+", |F_j|="+to_string(PC(f.F)); } } } }
inline void runRegion(const Region&R,Rng&g,bool weak,int combos=4){ Tracks K; K.build(R,-1,-1); C["regions"]++; C["regions tau="+to_string(min(R.tau,9))]++; int dir=rnd(g,2); vector<LevelData> V(R.T.size()); bool anyFair=false; int ob=0;
  for(size_t i=0;i<V.size();i++){ V[i].L.make(R,R.T[i],dir); if(R.tau==0||R.tau>0){ REQ(V[i].L.turn==(R.tau>0),"c'=c'' exactly if no turn"); } if(rnd(g,4)==0) checkLemma92(R,V[i].L,g,3); analyse(R,K,V[i],g,true); if(V[i].fairAll) anyFair=true; else if(!V[i].skipped) ob++; }
  if(R.tau==0) return; for(auto&D:V) if(!D.fairAll&&!D.skipped) steps1to4(R,K,D,V);
  for(size_t i=0;i<V.size();i++)for(size_t j=0;j<V.size();j++) if(i!=j&&V[i].Zs.size()&&V[j].Zs.size()) for(auto&a:V[i].Zs) for(auto&b:V[j].Zs) pairStep5(R,K,V[i],V[j],a,b);
  if(ob==2) C["regions with two obstructed cuts"]++; if(ob>=3) C["regions with three or more obstructed cuts"]++; if(!anyFair) C["regions with all cuts obstructed"]++;
  if(ob>=3){ vector<int> id; for(size_t i=0;i<V.size();i++) if(V[i].Zs.size()) id.push_back(i); for(size_t a=0;a<id.size();a++)for(size_t b=a+1;b<id.size();b++)for(size_t c=b+1;c<id.size();c++) for(int q=0;q<combos;q++){ array<int,3> p={id[a],id[b],id[c]}; shuffle(p.begin(),p.end(),g); array<const LevelData*,3> A={&V[p[0]],&V[p[1]],&V[p[2]]}; array<const Obstr*,3> o; for(int i=0;i<3;i++) o[i]=&A[i]->Zs[rnd(g,A[i]->Zs.size())]; tripleSteps(R,K,A,o,g); } }
  if(weak){ weakStep5(R,K,V,g); weakPairs(R,K,V); } }
