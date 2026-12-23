// K cut at the link by which the (directed) ring leaves one T-quad: tracks, crossings, supports, k, w, fair assignments.
#pragma once
#include "region.h"
struct Track{ int kt; int nEnds=0; int type[2]={0,0}; int q[2]={0,0},s[2]={0,0}; }; // type: 0 open, 1 closed, 2 cut
struct Tracks{ // tracks of K without the link (cq,cs) (cq=-1: K itself)
  const Region*R; int cq=-1,cs=-1,dq=-1,ds=-1; int nt=0; vector<array<int,4>> tr; vector<Track> t; vector<M> adj; vector<M> supp,full; vector<int> even; vector<int> closedQ;
  bool isCut(int q,int s)const{ return (q==cq&&s==cs)||(q==dq&&s==ds); }
  void build(const Region&Rg,int q0,int s0){ R=&Rg; int n=Rg.n; cq=q0; cs=s0; if(q0>=0){ dq=Rg.nb[q0][s0]; ds=Rg.ns[q0][s0]; }
    tr.assign(n,{-1,-1,-1,-1}); nt=0; t.clear();
    for(int q=0;q<n;q++)for(int s=0;s<4;s++) if(tr[q][s]<0){ int id=nt++; t.push_back(Track()); vector<pair<int,int>> st={{q,s}}; tr[q][s]=id;
        while(!st.empty()){ auto [a,b]=st.back(); st.pop_back(); int o=(b+2)&3; if(tr[a][o]<0){ tr[a][o]=id; st.push_back({a,o}); }
          if(isCut(a,b)){ t[id].type[t[id].nEnds]=2; t[id].q[t[id].nEnds]=a; t[id].s[t[id].nEnds]=b; t[id].nEnds++; }
          else if(Rg.nb[a][b]<0){ if(t[id].nEnds>=2) abort(); t[id].type[t[id].nEnds]=Rg.nb[a][b]==EX?0:1; t[id].q[t[id].nEnds]=a; t[id].s[t[id].nEnds]=b; t[id].nEnds++; }
          else { int p=Rg.nb[a][b],r=Rg.ns[a][b]; if(tr[p][r]<0){ tr[p][r]=id; st.push_back({p,r}); } } } }
    if(nt>64) abort();
    adj.assign(nt,0); for(int q=0;q<n;q++){ int a=tr[q][0],b=tr[q][1]; if(tr[q][2]!=a||tr[q][3]!=b) abort(); adj[a]|=1ull<<b; adj[b]|=1ull<<a; }
    supp.assign(Rg.nB,0); full.assign(Rg.nB,0); even.assign(Rg.nB,0); vector<int> sz(Rg.nB,0); for(int b:Rg.blk) sz[b]++; for(int b=0;b<Rg.nB;b++) even[b]=!(sz[b]&1);
    for(size_t i=0;i<Rg.exits.size();i++){ int id=tr[Rg.exits[i].first][Rg.exits[i].second]; M m=1ull<<id; int b=Rg.blk[i]; if(supp[b]&m){ supp[b]^=m; full[b]|=m; } else supp[b]|=m; }
  }
  int exitTrack(int e)const{ return tr[R->exits[e].first][R->exits[e].second]; }
  int endClosed(int tk,int q)const{ for(int i=0;i<t[tk].nEnds;i++) if(t[tk].type[i]==1&&t[tk].q[i]==q) return 1; return 0; }
};
struct Level:Tracks{ int Q,E,W,N,S,Q2,E2; int c1,c2,r; vector<M> add; bool turn; bool twice=false; // c1=c', c2=c''. twice: the additional crossing c'c'' counts also if they cross at a quad already
  M arm=0; int pos;
  M all()const{ return nt==64?~0ull:((1ull<<nt)-1); }
  void make(const Region&Rg,int position,int dir){ pos=position; Q=Rg.ring[position]; E=dir?Rg.rin[position]:Rg.rout[position]; W=(E+2)&3; N=(E+1)&3; S=(E+3)&3; if(Rg.nb[Q][N]==CL) swap(N,S); if(Rg.nb[Q][S]!=CL||Rg.nb[Q][N]==CL) abort();
    build(Rg,Q,E); Q2=dq; E2=ds; c1=tr[Q][E]; c2=tr[Q2][E2]; r=tr[Q][N]; turn=c1!=c2; add.assign(nt,0); 
#ifdef CONTROL_ADD
    if(turn){ add[c2]|=1ull<<r; add[r]|=1ull<<c2; } else
#endif
    if(turn){ add[c1]|=1ull<<c2; add[c2]|=1ull<<c1; add[c2]|=1ull<<r; add[r]|=1ull<<c2; }
    arm=armOf(position); }
  M armOf(int position)const{ int q=R->ring[position]; int a=R->rin[position]; int n=(a+1)&3; if(R->nb[q][n]==CL) n=(a+3)&3; M m=1ull<<tr[q][n]; if(R->nb[q][n]>=0){ vector<int> st={R->nb[q][n]}; set<int> seen={q,st[0]}; while(!st.empty()){ int a2=st.back(); st.pop_back(); for(int s=0;s<4;s++){ m|=1ull<<tr[a2][s]; int p=R->nb[a2][s]; if(p>=0&&!seen.count(p)){ seen.insert(p); st.push_back(p); } } } } return m; }
  int k(M U,int x,bool ad)const{ int v=PC((adj[x]|(ad?add[x]:0))&U); if(ad&&twice) v+=PC(adj[x]&add[x]&U); M m=1ull<<x; for(int b=0;b<R->nB;b++){ if(even[b]&&(supp[b]&m)&&!(supp[b]&~U)) v++; if(!supp[b]&&(full[b]&m)) v++; } return v; }
  int w(M U,int x,bool ad)const{ int v=PC((adj[x]|(ad?add[x]:0))&U); if(ad&&twice) v+=PC(adj[x]&add[x]&U); for(int i=0;i<t[x].nEnds;i++) if(t[x].type[i]==0) v++; return v; }
  bool fair(M U,const vector<int>&f,bool ad,M part)const{ // conditions that are completely inside part (part: assigned tracks of U)
    for(M m=part;m;m&=m-1){ int x=LOW(m); for(M a=(adj[x]|(ad?add[x]:0))&part;a;a&=a-1) if(f[x]==f[LOW(a)]) return false; }
    for(int b=0;b<R->nB;b++){ if(even[b]&&supp[b]&&!(supp[b]&~U)&&!(supp[b]&~part)){ int c[4]={0,0,0,0}; for(M m=supp[b];m;m&=m-1) c[f[LOW(m)]]^=1; if(!c[1]&&!c[2]&&!c[3]) return false; }
      if(!supp[b]&&(full[b]&U)&&!(full[b]&U&~part)){ int c[4]={0,0,0,0}; for(M m=full[b]&U;m;m&=m-1) c[f[LOW(m)]]++; if(c[1]!=1&&c[2]!=1&&c[3]!=1) return false; } }
    return true; }
  bool solve(M U,vector<int>&f,bool ad,Rng&g)const{ vector<int> ord; for(M m=U;m;m&=m-1) ord.push_back(LOW(m)); if((int)f.size()!=nt) f.assign(nt,0);
    function<bool(size_t,M)> go=[&](size_t i,M part)->bool{ if(i==ord.size()) return true; int s=rnd(g,3); for(int a=0;a<3;a++){ f[ord[i]]=1+(a+s)%3; M p=part|(1ull<<ord[i]); bool ok=true; for(M b=(adj[ord[i]]|(ad?add[ord[i]]:0))&part;b;b&=b-1) if(f[LOW(b)]==f[ord[i]]) ok=false; if(ok&&fair(U,f,ad,p)&&go(i+1,p)) return true; } f[ord[i]]=0; return false; };
    return go(0,0); }
  M core(M U,bool ad,vector<int>*order=nullptr,M keep=0)const{ bool ch=true; while(ch){ ch=false; for(M m=U&~keep;m;m&=m-1){ int x=LOW(m); if(k(U,x,ad)<=2){ U&=~(1ull<<x); if(order) order->push_back(x); ch=true; } } } return U; }
  // Lemma 6.1: extend a fair assignment on U-{x} to U when k_U(x)<=2, by the choice of one of the axes that are not forbidden
  bool extend(M U,int x,vector<int>&f,bool ad,Rng&g)const{ int s=rnd(g,3); for(int a=0;a<3;a++){ f[x]=1+(a+s)%3; if(fair(U,f,ad,U)) return true; } return false; }
  int comps(M Z)const{ int c=0; while(Z){ c++; M q=Z&-Z; Z&=~q; while(q){ int x=LOW(q); q&=q-1; M n=adj[x]&Z; Z&=~n; q|=n; } } return c; }
  M compOf(M Z,int x0)const{ M q=1ull<<x0,res=q; Z&=~q; while(q){ int x=LOW(q); q&=q-1; M n=adj[x]&Z; Z&=~n; q|=n; res|=n; } return res; }
  int loose(M Y,M W)const{ int x=0; for(M m=Y;m;m&=m-1){ int a=LOW(m); for(int i=0;i<t[a].nEnds;i++) if(t[a].type[i]==1){ int q=t[a].q[i]; int o=tr[q][0]==a?tr[q][1]:tr[q][0]; if(!(W>>o&1)) x++; } } return x; }
  int loss(M Y,M W,bool ad)const{ int l=0; for(M m=Y;m;m&=m-1){ int a=LOW(m); l+=w(W,a,ad)-k(W,a,ad); } return l; }
  bool served(int e,M W)const{ int a=exitTrack(e),b=R->blk[e]; return (W>>a&1)&&even[b]&&(supp[b]>>a&1)&&!(supp[b]&~W); }
};
// colour all quads reached from (q,s), whose side s has colours x,y, without breaks, axes f; blocked link: the cut of L
inline void paint(const Region&R,const Tracks&L,const vector<int>&f,Col&c,int q,int s,int x,int y,int fromq){ int d=f[L.tr[q][(s+1)&3]]; int p[4]; p[s]=x; p[(s+1)&3]=y; p[(s+2)&3]=y^d; p[(s+3)&3]=x^d; for(int i=0;i<4;i++) c[q][i]={p[i],p[(i+1)&3]};
  for(int i=0;i<4;i++) if(R.nb[q][i]>=0&&R.nb[q][i]!=fromq&&!L.isCut(q,i)) paint(R,L,f,c,R.nb[q][i],R.ns[q][i],c[q][i][1],c[q][i][0],q); }
