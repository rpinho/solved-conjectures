/* Exhaustive enumeration of 3-regular n x n 0/1 matrices (simple cubic bipartite graphs)
 * up to row/column permutation (doubly-lex-ordered representatives; every isomorphism class
 * has >=1 representative, duplicates are harmless because we only collect SETS of profiles).
 * For every graph and every column c (the "cap"), the three cofactors m(r,c) of its
 * neighbours r (= # perfect matchings through edge (r,c)) form a shore profile
 * (sorted triple; all 6 port labellings are attainable).
 * Flags per profile: 1=any graph, 2=connected graph, 4=3-edge-connected graph.
 * Output: one line per distinct profile: u v w flags rows(n hex masks, bit c = column c) capcol count
 * Usage: enum n > out
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64;
#ifndef SPLITK
#define SPLITK 5
#endif
#ifndef BRUTE
#define BRUTE 0
#endif
static int n, FULL;
static int rowm[16];           /* bit c set = column c */
static int colsum[16], tie[16];
static int cand[400], ncand;   /* 3-subsets as masks with column0 = MSB ordering key */
static int key2mask[1<<14];    /* not used */
/* ordering key: col 0 is MSB: key = bit-reverse of mask over n bits */
static int mask_of_key(int key){int m=0;for(int c=0;c<n;c++) if(key>>(n-1-c)&1) m|=1<<c;return m;}
static int keyc[400];
static u64 nleaves=0; static int part=0,nparts=1; static u64 splitctr=0;
/* hash table */
#define HB 22
#define HS (1<<HB)
typedef struct {u64 key; int flags; int rows[12]; int cap; u64 cnt;} Ent;
static Ent *tab;
static u64 nprof=0;
static int is_connected_adj(const uint32_t*adj,int V){
  uint32_t seen=1,fr=1;
  while(fr){uint32_t nf=0;for(int v=0;v<V;v++) if(fr>>v&1) nf|=adj[v];nf&=~seen;seen|=nf;fr=nf;}
  return seen==(uint32_t)((1u<<V)-1);
}
static int is_3ec(const int*rows){
  int V=2*n; uint32_t adj[24]; int er[40],ec[40],E=0;
  for(int v=0;v<V;v++)adj[v]=0;
  for(int r=0;r<n;r++)for(int c=0;c<n;c++)if(rows[r]>>c&1){adj[r]|=1u<<(n+c);adj[n+c]|=1u<<r;er[E]=r;ec[E]=c;E++;}
  if(!is_connected_adj(adj,V))return 0;
  for(int e1=0;e1<E;e1++)for(int e2=e1+1;e2<E;e2++){
    uint32_t a2[24];memcpy(a2,adj,sizeof(uint32_t)*V);
    a2[er[e1]]&=~(1u<<(n+ec[e1]));a2[n+ec[e1]]&=~(1u<<er[e1]);
    a2[er[e2]]&=~(1u<<(n+ec[e2]));a2[n+ec[e2]]&=~(1u<<er[e2]);
    if(!is_connected_adj(a2,V))return 0;
  }
  return 1;
}
static int is_conn(const int*rows){
  int V=2*n; uint32_t adj[24];for(int v=0;v<V;v++)adj[v]=0;
  for(int r=0;r<n;r++)for(int c=0;c<n;c++)if(rows[r]>>c&1){adj[r]|=1u<<(n+c);adj[n+c]|=1u<<r;}
  return is_connected_adj(adj,V);
}
static int f[1<<12], g[1<<12];
static void leaf(void){
  nleaves++;
  /* forward / backward DP */
  int N=1<<n; f[0]=1;
  for(int S=1;S<N;S++){int k=__builtin_popcount(S);int s=0;int m=S&rowm[k-1];
    while(m){int b=m&-m;s+=f[S^b];m^=b;} f[S]=s;}
  g[0]=1;
  for(int S=1;S<N;S++){int k=n-__builtin_popcount(S);int s=0;int m=S&rowm[k];
    while(m){int b=m&-m;s+=g[S^b];m^=b;} g[S]=s;}
  int cof[12][12];memset(cof,0,sizeof cof);
  for(int S=0;S<N;S++){int r=__builtin_popcount(S);if(r>=n)continue;
    int m=rowm[r]&~S;
    while(m){int b=m&-m;int c=__builtin_ctz(b);cof[r][c]+=f[S]*g[(N-1)^S^b];m^=b;}}
  int per=f[N-1];
  int cache3=-1,cacheC=-1;
  for(int c=0;c<n;c++){
    int vals[3],q=0;
    for(int r=0;r<n;r++)if(rowm[r]>>c&1)vals[q++]=cof[r][c];
    if(vals[0]+vals[1]+vals[2]!=per){fprintf(stderr,"BUG sum\n");exit(1);}
    /* sort */
    for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(vals[j]<vals[i]){int t=vals[i];vals[i]=vals[j];vals[j]=t;}
    u64 key=((u64)vals[0]<<40)|((u64)vals[1]<<20)|vals[2];
    u64 h=(key*0x9E3779B97F4A7C15ULL)>>(64-HB);
    while(tab[h].cnt && tab[h].key!=key)h=(h+1)&(HS-1);
    Ent*e=&tab[h];
    if(!e->cnt){e->key=key;e->flags=0;nprof++;if(nprof>HS*0.7){fprintf(stderr,"table full nprof=%llu key=%llx leaves=%llu\n",nprof,key,nleaves);exit(1);}
      memcpy(e->rows,rowm,sizeof(int)*n);e->cap=c;}
    e->cnt++;
    int want=0;
    if(!(e->flags&1)){e->flags|=1;}
    if(!(e->flags&2)){ if(cacheC<0)cacheC=is_conn(rowm); if(cacheC){e->flags|=2;memcpy(e->rows,rowm,sizeof(int)*n);e->cap=c;} }
    if(!(e->flags&4)){ if(cacheC<0)cacheC=is_conn(rowm); if(cacheC){ if(cache3<0)cache3=is_3ec(rowm); if(cache3){e->flags|=4;memcpy(e->rows,rowm,sizeof(int)*n);e->cap=c;} } }
    (void)want;
  }
}
static void rec(int k,int prevkey){
  if(k==SPLITK && nparts>1){ if((splitctr++ % (u64)nparts)!=(u64)part) return; }
  if(k==n){ for(int c=0;c<n;c++)if(colsum[c]!=3)return; leaf(); return; }
  int rem=n-k; /* rows remaining including this one */
  for(int i=0;i<ncand;i++){
    int key=keyc[i]; if(!BRUTE && key>prevkey)continue;
    int m=cand[i];
    int ok=1;
    for(int c=0;c<n&&ok;c++) if((m>>c&1)&&colsum[c]>=3) ok=0;
    if(!ok)continue;
    /* column deficit feasibility: after this row, deficit(c) <= rem-1 */
    for(int c=0;c<n&&ok;c++){int s=colsum[c]+(m>>c&1); if(3-s>rem-1) ok=0;}
    if(!ok)continue;
    /* column lex non-increasing */
    int savetie[16];memcpy(savetie,tie,sizeof(int)*n);
    for(int c=0;!BRUTE&&c+1<n&&ok;c++){ if(tie[c]){int b1=m>>c&1,b2=m>>(c+1)&1; if(b1<b2)ok=0; else if(b1>b2)tie[c]=0;} }
    if(ok){
      rowm[k]=m;for(int c=0;c<n;c++)colsum[c]+=m>>c&1;
      rec(k+1,key);
      for(int c=0;c<n;c++)colsum[c]-=m>>c&1;
    }
    memcpy(tie,savetie,sizeof(int)*n);
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); if(argc>3){part=atoi(argv[2]);nparts=atoi(argv[3]);} FULL=(1<<n)-1;
  tab=calloc(HS,sizeof(Ent));
  /* all 3-subsets sorted by key descending */
  int tmpk[400],tm[400],t=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){int m=(1<<a)|(1<<b)|(1<<c);int key=0;for(int x=0;x<n;x++)if(m>>x&1)key|=1<<(n-1-x);tm[t]=m;tmpk[t]=key;t++;}
  for(int i=0;i<t;i++)for(int j=i+1;j<t;j++)if(tmpk[j]>tmpk[i]){int a=tmpk[i];tmpk[i]=tmpk[j];tmpk[j]=a;a=tm[i];tm[i]=tm[j];tm[j]=a;}
  ncand=t;for(int i=0;i<t;i++){cand[i]=tm[i];keyc[i]=tmpk[i];}
  for(int c=0;c<n;c++){tie[c]=1;colsum[c]=0;}
  /* row 0 fixed = columns 0,1,2 */
  if(!BRUTE){rowm[0]=7;for(int c=0;c<3;c++)colsum[c]=1;}
  /* ties after row0: cols0..2 equal, col2 > col3 so tie[2]=0 ; cols>=3 equal (0) */
  for(int c=0;c+1<n;c++){int b1=rowm[0]>>c&1,b2=rowm[0]>>(c+1)&1;tie[c]=(b1==b2);}
  int key0=0;for(int x=0;x<n;x++)if(7>>x&1)key0|=1<<(n-1-x);
  if(BRUTE)rec(0,1<<30); else rec(1,key0);
  fprintf(stderr,"n=%d leaves=%llu profiles=%llu\n",n,nleaves,nprof);
  for(u64 h=0;h<HS;h++)if(tab[h].cnt){Ent*e=&tab[h];
    printf("%llu %llu %llu %d ",e->key>>40,(e->key>>20)&0xFFFFF,e->key&0xFFFFF,e->flags);
    for(int r=0;r<n;r++)printf("%x%s",e->rows[r],r+1<n?",":"");
    printf(" %d %llu\n",e->cap,e->cnt);}
  return 0;
}
