// Lemma 9.1 of the new text, carried out as worded. Col c is a colouring of K_i (level L) without breaks.
#pragma once
#include "level.h"
inline int colAt(const Col&c,int q,int s,int corner){ return corner==s?c[q][s][0]:c[q][s][1]; }
inline void setAt(Col&c,int q,int s,int corner,int v){ if(corner==s) c[q][s][0]=v; else c[q][s][1]=v; }
inline int common(int a,int b){ // common corner of two neighbouring sides
  if(((a+1)&3)==b) return b; if(((b+1)&3)==a) return a; abort(); }
// part (i): axes of c', c'', r different. Returns false if a claim of the proof fails.
inline bool closeI(const Region&R,const Level&L,const vector<int>&f,Col&c){
  int Q=L.Q,E=L.E,W=L.W,N=L.N,S=L.S; int NE=common(N,E),SE=common(S,E),NW=common(N,W),SW=common(S,W);
  // east side gets the colours of l+ (same ends: first end to second end)
  int e0=c[L.Q2][L.E2][1],e1=c[L.Q2][L.E2][0]; c[Q][E]={e0,e1};
  int wA=colAt(c,Q,W,NW),wB=colAt(c,Q,W,SW),eA=colAt(c,Q,E,NE),eB=colAt(c,Q,E,SE);
  int m=-1; for(int x=0;x<4;x++) if((x==wA||x==wB)&&(x==eA||x==eB)){ if(m>=0) return false; m=x; } if(m<0) return false;
  int x=wA==m?wB:wA,y=eA==m?eB:eA,u=6-m-x-y; int ar=f[L.r]; if((m^u)!=ar||(x^y)!=ar) return false;
  if(wA==m||eA==m){ if(wA==m){ setAt(c,Q,N,NW,m); setAt(c,Q,N,NE,u); } else { setAt(c,Q,N,NE,m); setAt(c,Q,N,NW,u); }
    if(wB==eB) return false; setAt(c,Q,S,SW,wB); setAt(c,Q,S,SE,eB); }
  else { setAt(c,Q,N,NW,x); setAt(c,Q,N,NE,y); setAt(c,Q,S,SW,m); setAt(c,Q,S,SE,u); }
  if(R.nb[Q][N]>=0) paint(R,L,f,c,R.nb[Q][N],R.ns[Q][N],c[Q][N][1],c[Q][N][0],Q);
  return true; }
// part (ii): l- and l+ have the same pair
inline bool closeII(const Region&R,const Level&L,Col&c){
  int Q=L.Q,E=L.E,W=L.W,N=L.N,S=L.S; int NE=common(N,E),SE=common(S,E),NW=common(N,W),SW=common(S,W);
  int a0=c[Q][E][0],a1=c[Q][E][1],b0=c[L.Q2][L.E2][1],b1=c[L.Q2][L.E2][0];
  if(a0==b0&&a1==b1) return true; if(!(a0==b1&&a1==b0)) return false;
  int p1=colAt(c,Q,W,SW),p3=colAt(c,Q,E,NE),p4=colAt(c,Q,E,SE); (void)NW;
  setAt(c,Q,E,NE,p4); setAt(c,Q,E,SE,p3); setAt(c,Q,S,SW,p1); setAt(c,Q,S,SE,p3); return true; }
// "the two ends of every track of K with two open ends (other than track skip) have opposite signed pairs"
inline bool endsOpposite(const Region&R,const Tracks&K,const Col&c,int skip){ for(int a=0;a<K.nt;a++){ const Track&t=K.t[a]; if(a==skip||t.nEnds!=2||t.type[0]||t.type[1]) continue; int x,s,y,u; signedPair(R,c,t.q[0],t.s[0],x,s); signedPair(R,c,t.q[1],t.s[1],y,u); if(x!=y||s!=-u) return false; } return true; }
