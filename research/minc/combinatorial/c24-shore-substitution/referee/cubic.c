// cubic.c -- direct (nauty-free) enumeration of connected simple cubic bipartite graphs on k+k vertices.
// Method: DFS over k x k 0/1 matrices, row sums = col sums = 3, rows lex non-increasing, columns lex
// non-increasing (doubly-lex; every iso class has a lex-max representative that is doubly-lex, so
// the search is complete).  Leaves are deduplicated by an exact canonical form (BFS-labelling minimum
// code over start vertices of minimal distance-histogram hash; full-graph isomorphism, colour swap allowed).
// For each class: per, per-edge PM counts, rooted triples, 3-edge-connectivity.
// usage: cubic k outprefix [part nparts]   (part/nparts splits prefixes after five rows)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXK 14
#define MAXN (2*MAXK)
static int K, N;
static int ncomb; static int combB[400]; // 3-subsets as column bitmasks, sorted by lex value descending (col0 = MSB)
static int rowB[MAXK];
static int cap[MAXK];
static long long leaves=0, nodes=0;

// ---------- canonical form ----------
static int adjv[MAXN][3];
static int labl[MAXN], ordv[MAXN];
static uint8_t cur[MAXN*3], best[MAXN*3]; static int havebest;
static int cN;
static void rec(int i,int nl,int cmp){
    if(i==cN){
        if(!havebest || memcmp(cur,best,cN*3)<0){memcpy(best,cur,cN*3);havebest=1;}
        return;
    }
    int v=ordv[i]; int U[3],t=0;
    for(int e=0;e<3;e++){int u=adjv[v][e]; if(labl[u]<0)U[t++]=u;}
    int perm[6][3]; int np=0;
    if(t==0){np=1;}
    else if(t==1){perm[0][0]=0;np=1;}
    else if(t==2){perm[0][0]=0;perm[0][1]=1;perm[1][0]=1;perm[1][1]=0;np=2;}
    else {int p[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};memcpy(perm,p,sizeof p);np=6;}
    for(int q=0;q<np;q++){
        for(int a=0;a<t;a++){labl[U[perm[q][a]]]=nl+a; ordv[nl+a]=U[perm[q][a]];}
        int r[3]; for(int e=0;e<3;e++)r[e]=labl[adjv[v][e]];
        if(r[0]>r[1]){int x=r[0];r[0]=r[1];r[1]=x;} if(r[1]>r[2]){int x=r[1];r[1]=r[2];r[2]=x;} if(r[0]>r[1]){int x=r[0];r[0]=r[1];r[1]=x;}
        int c2=cmp;
        if(havebest && cmp==0){
            const uint8_t*b=best+i*3;
            if(r[0]!=b[0]) c2 = (r[0]<b[0])?-1:2; else if(r[1]!=b[1]) c2=(r[1]<b[1])?-1:2; else if(r[2]!=b[2]) c2=(r[2]<b[2])?-1:2;
        }
        if(c2!=2){ cur[i*3]=r[0];cur[i*3+1]=r[1];cur[i*3+2]=r[2]; rec(i+1,nl+t,c2); }
        for(int a=0;a<t;a++){labl[U[perm[q][a]]]=-1;}
    }
}
// returns 0 if disconnected; else fills code (N*3 bytes)
static int canon(uint8_t*code){
    cN=N;
    // vertex signatures by BFS
    uint64_t sig[MAXN]; int connected=1;
    for(int s=0;s<N;s++){
        int dist[MAXN]; for(int v=0;v<N;v++)dist[v]=-1;
        int q[MAXN],h=0,tl=0; q[tl++]=s; dist[s]=0; int cnt[MAXN]; memset(cnt,0,sizeof cnt);
        while(h<tl){int v=q[h++]; cnt[dist[v]]++; for(int e=0;e<3;e++){int u=adjv[v][e]; if(dist[u]<0){dist[u]=dist[v]+1;q[tl++]=u;}}}
        if(tl<N){connected=0;return 0;}
        uint64_t hh=1469598103934665603ULL; for(int d=0;d<N;d++){hh^=cnt[d]+1;hh*=1099511628211ULL;}
        sig[s]=hh;
    }
    uint64_t mn=sig[0]; for(int s=1;s<N;s++) if(sig[s]<mn)mn=sig[s];
    havebest=0;
    for(int s=0;s<N;s++) if(sig[s]==mn){
        for(int v=0;v<N;v++)labl[v]=-1;
        labl[s]=0; ordv[0]=s;
        rec(0,1,0);
    }
    memcpy(code,best,N*3);
    return connected;
}

// ---------- hash set of canonical codes ----------
static uint8_t *store; static uint32_t *tab; static uint64_t tabsz, nstore=0, storecap;
static uint64_t hcode(const uint8_t*c){uint64_t h=1469598103934665603ULL;for(int i=0;i<N*3;i++){h^=c[i];h*=1099511628211ULL;}h^=h>>29;h*=0x9E3779B97F4A7C15ULL;return h;}
static int insert(const uint8_t*c){
    uint64_t h=hcode(c)&(tabsz-1);
    while(tab[h]){ if(!memcmp(store+(uint64_t)(tab[h]-1)*N*3,c,N*3))return 0; h=(h+1)&(tabsz-1);}
    if(nstore>=storecap){storecap*=2; store=realloc(store,storecap*N*3);}
    memcpy(store+nstore*N*3,c,N*3); nstore++; tab[h]=(uint32_t)nstore; return 1;
}

// ---------- leaf processing ----------
static void process(void){
    uint8_t code[MAXN*3];
    // vertices: cols 0..K-1, rows K..2K-1
    for(int j=0;j<K;j++){int t=0; for(int r=0;r<K;r++) if(rowB[r]>>j&1){adjv[j][t++]=K+r;}}
    for(int r=0;r<K;r++){int t=0; for(int j=0;j<K;j++) if(rowB[r]>>j&1){adjv[K+r][t++]=j;}}
    if(!canon(code))return;
    if(insert(code)){ /* new class: nothing here; analysis done later from store */ }
}

static void dfs(int i,int prevIdx,int T,int part,int nparts){
    nodes++;
    if(i==K){leaves++; process(); return;}
    int rem=K-i-1;
    for(int ci=prevIdx; ci<ncomb; ci++){
        int B=combB[ci];
        if(i==1 && nparts>1 && (ci%nparts)!=part) continue;
        int ok=1;
        for(int j=0;j<K;j++) if((B>>j&1) && cap[j]==0){ok=0;break;}
        if(!ok)continue;
        int Bn=B>>1;
        if(T & ~B & Bn)continue;
        int newT = T & ~(B^Bn);
        for(int j=0;j<K;j++) if(B>>j&1)cap[j]--;
        for(int j=0;j<K;j++) if(cap[j]>rem){ok=0;break;}
        if(ok){rowB[i]=B; dfs(i+1,ci,newT,part,nparts);}
        for(int j=0;j<K;j++) if(B>>j&1)cap[j]++;
    }
}

// ---------- analysis ----------
static int bridgesfree_without(int *eu,int *ev,int ne,int skip1,int skip2){
    // is graph with edges skip1,skip2 removed connected? (skip2<0 : only skip1)
    int p[MAXN]; for(int v=0;v<N;v++)p[v]=v;
    int comps=N;
    for(int e=0;e<ne;e++){ if(e==skip1||e==skip2)continue;
        int a=eu[e],b=ev[e]; while(p[a]!=a)a=p[a]=p[p[a]]; while(p[b]!=b)b=p[b]=p[p[b]]; if(a!=b){p[a]=b;comps--;}}
    return comps==1;
}
typedef struct {long long per; long long n[MAXK*3]; } Res;

int main(int argc,char**argv){
    K=atoi(argv[1]); N=2*K; const char*pre=argv[2];
    int part=0,nparts=1; if(argc>=5){part=atoi(argv[3]);nparts=atoi(argv[4]);}
    ncomb=0; // all 3-subsets, sorted by lex value (col 0 MSB) descending
    int tmp[400],tv[400],nt=0;
    for(int B=0;B<(1<<K);B++) if(__builtin_popcount(B)==3){int rv=0;for(int j=0;j<K;j++) if(B>>j&1) rv|=1<<(K-1-j); tmp[nt]=B;tv[nt]=rv;nt++;}
    for(int a=0;a<nt;a++)for(int b=a+1;b<nt;b++) if(tv[b]>tv[a]){int x=tv[a];tv[a]=tv[b];tv[b]=x;x=tmp[a];tmp[a]=tmp[b];tmp[b]=x;}
    ncomb=nt; memcpy(combB,tmp,nt*sizeof(int));
    for(int j=0;j<K;j++)cap[j]=3;
    tabsz=1<<22; tab=calloc(tabsz,4); storecap=1<<16; store=malloc(storecap*N*3);
    dfs(0,0,(1<<(K-1))-1,part,nparts);
    fprintf(stderr,"k=%d part %d/%d: dfs nodes=%lld leaves(doubly-lex)=%lld connected classes=%llu\n",K,part,nparts,nodes,leaves,(unsigned long long)nstore);
    // analysis: write per class line:  per ec3 | for col j in 0..K-1: its 3 rows' counts (sorted by adjacency order) | for rows
    char fn[512]; snprintf(fn,sizeof fn,"%s_k%d_p%d.txt",pre,K,part); FILE*fo=fopen(fn,"w");
    // also write raw classes for later merging
    for(uint64_t c=0;c<nstore;c++){
        uint8_t*code=store+c*N*3;
        // adjacency from canonical labelling: row i has neighbors code[3i..3i+2]
        int eu[MAXN*3/2+3],ev[MAXN*3/2+3],ne=0; int A[MAXN][3];
        for(int v=0;v<N;v++)for(int e=0;e<3;e++)A[v][e]=code[v*3+e];
        // bipartition by BFS 2-colouring
        int col[MAXN];for(int v=0;v<N;v++)col[v]=-1; col[0]=0; int q[MAXN],h=0,t=0;q[t++]=0;
        while(h<t){int v=q[h++];for(int e=0;e<3;e++){int u=A[v][e]; if(col[u]<0){col[u]=1-col[v];q[t++]=u;}}}
        int cols[MAXK],rows[MAXK],nc=0,nr=0; int idx[MAXN];
        for(int v=0;v<N;v++){ if(col[v]==0){idx[v]=nc;cols[nc++]=v;} else {idx[v]=nr;rows[nr++]=v;} }
        if(nc!=K||nr!=K){fprintf(stderr,"bad bipartition\n");exit(1);}
        // edge list (col j,row r)
        int adjrow[MAXK]; for(int j=0;j<K;j++){adjrow[j]=0; for(int e=0;e<3;e++){ int u=A[cols[j]][e]; adjrow[j]|=1<<idx[u]; eu[ne]=cols[j]; ev[ne]=u; ne++;}}
        // 3-edge-connected?
        int ec3=1;
        for(int a=0;a<ne&&ec3;a++){ if(!bridgesfree_without(eu,ev,ne,a,-1)){ec3=0;break;}
            for(int b=a+1;b<ne;b++) if(!bridgesfree_without(eu,ev,ne,a,b)){ec3=0;break;} }
        // DP: f[mask]: ways to match cols 0..pop-1 onto rows in mask; g[S]: ways to match cols (K-|S|).. onto S
        static long long f[1<<MAXK], g[1<<MAXK];
        int full=(1<<K)-1;
        for(int m=0;m<=full;m++){f[m]=0;g[m]=0;}
        f[0]=1;
        for(int m=0;m<=full;m++){ if(!f[m])continue; int j=__builtin_popcount(m); if(j>=K)continue; int nb=adjrow[j]&~m; while(nb){int r=nb&-nb;nb^=r; f[m|r]+=f[m];} }
        g[0]=1;
        for(int S=1;S<=full;S++){ int j=K-__builtin_popcount(S); int nb=adjrow[j]&S; long long s=0; while(nb){int r=nb&-nb;nb^=r; s+=g[S^r];} g[S]=s; }
        long long per=f[full];
        long long ncount[MAXK][MAXK]; memset(ncount,0,sizeof ncount);
        for(int m=0;m<=full;m++){ if(!f[m])continue; int j=__builtin_popcount(m); if(j>=K)continue; int nb=adjrow[j]&~m; while(nb){int r=nb&-nb;nb^=r; int ri=__builtin_ctz(r); ncount[j][ri]+=f[m]*g[full^m^r];} }
        // output: per ec3 ; then for each col j: three counts ; for each row r: three counts
        fprintf(fo,"%016llx %lld %d",(unsigned long long)hcode(code),per,ec3);
        for(int j=0;j<K;j++){ for(int r=0;r<K;r++) if(adjrow[j]>>r&1) fprintf(fo," %lld",ncount[j][r]); }
        for(int r=0;r<K;r++){ for(int j=0;j<K;j++) if(adjrow[j]>>r&1) fprintf(fo," %lld",ncount[j][r]); }
        fprintf(fo,"\n");
    }
    fclose(fo);
    return 0;
}
