// Abstract regions with one cycle. Written from the words of the paper (Sections 6 to 9). Exact integers only.
// quad q has corners 0..3 counterclockwise, side s joins corner s (first end) and corner s+1 (second end).
// off[q]=0: corner 0 is black. Side s is even iff its first end is black. Links join an even to an odd side, first end to second end.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <map>
#include <set>
#include <random>
#include <functional>
using namespace std;
typedef uint64_t M;
#define PC __builtin_popcountll
#define LOW(m) __builtin_ctzll(m)
const int CL=-1, EX=-2;
struct Region{
  int n=0; vector<array<int,4>> nb,ns,ex; vector<int> off;         // nb: neighbour quad, CL closed, EX exit
  vector<int> ring,rin,rout; vector<int> T; int tau=0;               // positions in ring that are T-quads
  vector<pair<int,int>> exits; vector<int> blk; int nB=0;
  int add(){ nb.push_back({CL,CL,CL,CL}); ns.push_back({-1,-1,-1,-1}); ex.push_back({-1,-1,-1,-1}); off.push_back(0); return n++; }
  void link(int a,int s,int b,int t){ nb[a][s]=b; ns[a][s]=t; nb[b][t]=a; ns[b][t]=s; }
  int par(int q,int s)const{ return (s+off[q])&1; }                 // 0 even, 1 odd
  void numberExits(){ exits.clear(); for(int q=0;q<n;q++)for(int s=0;s<4;s++) if(nb[q][s]==EX){ ex[q][s]=exits.size(); exits.push_back({q,s}); } }
  string str()const{ string r="ring="; char b[64]; for(size_t i=0;i<ring.size();i++){ snprintf(b,64,"%d(%d>%d) ",ring[i],rin[i],rout[i]); r+=b; }
    for(int q=0;q<n;q++){ snprintf(b,64,"| %d[",q); r+=b; for(int s=0;s<4;s++){ if(nb[q][s]==CL) r+="- "; else if(nb[q][s]==EX){ snprintf(b,64,"B%d ",blk.size()?blk[ex[q][s]]:-1); r+=b; } else { snprintf(b,64,"%d.%d ",nb[q][s],ns[q][s]); r+=b; } } r+="]"; } return r; }
};
// colours: col[q][s] = {colour at first end, colour at second end}, 0..3 = F_2^2, addition is xor
typedef vector<array<array<int,2>,4>> Col;
inline int corner1(int s,int e){ return (s+e)&3; }
struct Verdict{ bool valid; int breaks,bad; vector<int> axis; vector<int> sgn; };
inline void signedPair(const Region&R,const Col&c,int q,int s,int&ax,int&sg){ int x=c[q][s][0],y=c[q][s][1]; ax=x^y; bool z=(x==0||y==0); sg=z?1:-1; if(R.par(q,s)) sg=-sg; }
inline Verdict judge(const Region&R,const Col&c){ // from the definitions of Section 4 and 5
  Verdict v; v.valid=true; v.breaks=0; v.bad=0;
  for(int q=0;q<R.n;q++){ int seen=0; for(int s=0;s<4;s++){ if(c[q][s][0]==c[q][s][1]) v.valid=false; seen|=1<<c[q][s][0]; seen|=1<<c[q][s][1];
      if(c[q][s][1]!=c[q][(s+1)&3][0]) v.breaks++;
      int p=R.nb[q][s]; if(p>=0){ int t=R.ns[q][s]; if(c[q][s][0]!=c[p][t][1]||c[q][s][1]!=c[p][t][0]) v.valid=false; if(R.par(q,s)==R.par(p,t)) v.valid=false; } }
    if(seen!=15) v.valid=false; }
  int E=R.exits.size(); v.axis.resize(E); v.sgn.resize(E);
  for(int i=0;i<E;i++) signedPair(R,c,R.exits[i].first,R.exits[i].second,v.axis[i],v.sgn[i]);
  for(int b=0;b<R.nB;b++){ int cnt[4]={0,0,0,0},sum[4]={0,0,0,0}; for(int i=0;i<E;i++) if(R.blk[i]==b){ cnt[v.axis[i]]++; sum[v.axis[i]]+=v.sgn[i]; }
    bool good=false; for(int a=1;a<4;a++){ if(cnt[a]&1) good=true; if(cnt[a]==2&&sum[a]==0) good=true; } if(!good) v.bad++; }
  return v; }
typedef mt19937_64 Rng;
inline int rnd(Rng&g,int k){ return (int)(g()%(uint64_t)k); }
inline bool coin(Rng&g,double p){ return (g()>>11)*0x1.0p-53<p; }
