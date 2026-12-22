/* Round-robin sharding of the frozen compressed initial partition only.
 * Every class is still enumerated; skipped masses remain exactly checked. */
/* Partition builder with floating-point choice of valid branches.
 * Integer leaf signatures and exact partition masses are emitted for separate
 * interval evaluation. Floating comparisons choose among bounds; they never
 * certify an inequality. Every chosen branch must satisfy the same assertions.
 * Refinement of each old matching leaf by a chain of potential third edges.
 * Every branch has the old two-matching extraction available as a fallback.
 * The witness estimate is Corollary 16.11 of the manuscript.
 */
#include <cstdint>
#include <cassert>
#include <iostream>
#include <string>
#include <algorithm>
struct cpp_int {
 uint64_t a[8]{};
 cpp_int(uint64_t x=0){a[0]=x;}
 cpp_int operator<<(int k)const {assert(k>=0&&k<512);cpp_int z;for(int i=0;i<8;i++)if(a[i]){int j=i+k/64;assert(j<8);z.a[j]|=a[i]<<(k%64);if(k%64){assert(j+1<8||!(a[i]>>(64-k%64)));if(j+1<8)z.a[j+1]|=a[i]>>(64-k%64);}}return z;}
 cpp_int&operator+=(const cpp_int&b){__uint128_t carry=0;for(int i=0;i<8;i++){carry+=(__uint128_t)a[i]+b.a[i];a[i]=(uint64_t)carry;carry>>=64;}assert(!carry);return *this;}
 friend cpp_int operator+(cpp_int a,const cpp_int&b){a+=b;return a;}
 bool operator==(const cpp_int&b)const{for(int i=0;i<8;i++)if(a[i]!=b.a[i])return false;return true;}
 friend std::ostream&operator<<(std::ostream&o,cpp_int v){std::string s;while(!(v==cpp_int(0))){__uint128_t rem=0;for(int i=7;i>=0;i--){__uint128_t z=(rem<<64)+v.a[i];v.a[i]=z/10;rem=z%10;}s.push_back('0'+(unsigned)rem);}if(s.empty())s="0";std::reverse(s.begin(),s.end());return o<<s;}
};

#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NN 36
#define MM 1296
#define DD 80
static int n,m,adj[NN][NN],sig[NN][NN],eid[NN][NN],px[MM],py[MM];
static int st[MM],fx[NN],fy[NN],pres[MM],np,order[MM],rank_[MM];
static int maxdepth=0,candidate_order=0,plain=0;
static double rr,rf,eh,lfm[DD],lfr[DD];
static int allow_complete=0,emit_hist=0;
static int augment_depth=0;
static int augment_long_paths=0;
static int fourth_depth=0,fourth_free_limit=4;
static int retry_depth=0,retry_remaining=0,skipped[MM];
static cpp_int total_mass=0;
static long original_leaves=0,terminal=0,kcost_calls=0,improved=0;
static double original_total=0,refined_total=0;
static long result_n2=0,result_n3=0,result_n4=0;
static int cap[2*NN+2][2*NN+2],seen[2*NN+2],nv;

typedef struct {
    unsigned char k,mult; unsigned short ex; unsigned char signature[2*DD];
} Evidence;
/* Node defined after globals by the audit header */
struct Node;

/* ===== AUDIT INSTRUMENTATION ===== */
typedef struct { int valid; const void *evp; int k; int xs[4], ys[4]; uint64_t cxm, cym; int nord[4]; unsigned char ord[4][NN]; } AuditCert;
static AuditCert audit_last;
static cpp_int audit_skipped_mass=0;
static int audit_rec=0, audit_group=-1;
static FILE *audit_out=0;
static long audit_class_counter=0, audit_nodes=0, audit_leaves=0, audit_lo=0, audit_hi=1L<<60;
typedef struct Node { struct Node *left,*right; Evidence evidence; uint64_t P[8],A[8]; AuditCert cert; } Node;
static void audit_snapshot(Node *node){
    for(int i=0;i<8;i++){node->P[i]=0;node->A[i]=0;}
    for(int e=0;e<m;e++){ if(st[e]==1) node->P[e>>6]|=1ULL<<(e&63); else if(st[e]==0) node->A[e>>6]|=1ULL<<(e&63); }
}
static void audit_hex(const uint64_t *w){
    int words=(m+63)/64; fputc(' ',audit_out);
    for(int i=words-1;i>=0;i--) fprintf(audit_out,"%016llx",(unsigned long long)w[i]);
}
static void audit_state_line(char tag){
    uint64_t P[8]={0},A[8]={0};
    for(int e=0;e<m;e++){ if(st[e]==1) P[e>>6]|=1ULL<<(e&63); else if(st[e]==0) A[e>>6]|=1ULL<<(e&63); }
    fputc(tag,audit_out); audit_hex(P); audit_hex(A);
}
static void audit_dump_node(Node *node){
    audit_nodes++;
    if(node->left){ fputc('I',audit_out); audit_hex(node->P); audit_hex(node->A); fputc('\n',audit_out); return; }
    const Evidence *e=&node->evidence;
    if(!e->k){ fputc('X',audit_out); audit_hex(node->P); audit_hex(node->A); fputc('\n',audit_out); return; }
    audit_leaves++;
    const AuditCert *c=&node->cert; assert(c->k==e->k);
    fputc('L',audit_out); audit_hex(node->P); audit_hex(node->A);
    fprintf(audit_out," %d %d %d",e->k,e->mult,e->ex);
    for(int i=0;i<c->k;i++)fprintf(audit_out," %d",c->xs[i]);
    for(int i=0;i<c->k;i++)fprintf(audit_out," %d",c->ys[i]);
    fprintf(audit_out," %llx %llx",(unsigned long long)c->cxm,(unsigned long long)c->cym);
    for(int g=0;g<4;g++){ fprintf(audit_out," %d",c->nord[g]); for(int i=0;i<c->nord[g];i++)fprintf(audit_out," %d",c->ord[g][i]); }
    int ns=0; for(int j=0;j<2*DD;j++) ns+=e->signature[j]!=0;
    fprintf(audit_out," %d",ns);
    for(int j=0;j<2*DD;j++) if(e->signature[j]) fprintf(audit_out," %d %d",j,e->signature[j]);
    fputc('\n',audit_out);
}
/* ===== END AUDIT HEADER ===== */
typedef struct { double cost; long n2,n3,n4; cpp_int mass; Node *node; } Result;
typedef struct { Evidence evidence; uint64_t count; } Entry;
static Entry *table=0;static size_t table_size=0,table_used=0;
static uint64_t evidence_hash(const Evidence *e) {
    uint64_t h=1469598103934665603ULL;
    const unsigned char *p=(const unsigned char *)e;
    for(size_t i=0;i<sizeof(*e);i++){h^=p[i];h*=1099511628211ULL;}
    return h;
}
static void accumulate(const Evidence *e,uint64_t count) {
    if(!table_size||4*(table_used+1)>3*table_size){
        size_t old_size=table_size;Entry *old=table;
        table_size=old_size?2*old_size:65536;table=(Entry*)calloc(table_size,sizeof(*table));assert(table);table_used=0;
        for(size_t i=0;i<old_size;i++)if(old[i].count)accumulate(&old[i].evidence,old[i].count);
        free(old);
    }
    size_t i=evidence_hash(e)&(table_size-1);
    while(table[i].count&&memcmp(&table[i].evidence,e,sizeof(*e)))i=(i+1)&(table_size-1);
    if(!table[i].count){table[i].evidence=*e;table_used++;}
    assert(UINT64_MAX-table[i].count>=count);table[i].count+=count;
}
static void collect(Node *node) {
    assert(node);
    audit_dump_node(node);
    if(node->left){assert(node->right);collect(node->left);collect(node->right);}
    else{assert(!node->right);accumulate(&node->evidence,1);}
}
static int compare_entry(const void *a,const void *b) {
    const Entry *x=*(Entry *const *)a,*y=*(Entry *const *)b;
    return memcmp(&x->evidence,&y->evidence,sizeof(Evidence));
}
static void write_histogram(const char *path) {
    FILE *f=fopen(path,"w");assert(f);
    Entry **sorted=(Entry**)malloc(table_used*sizeof(*sorted));assert(sorted);
    size_t j=0;for(size_t i=0;i<table_size;i++)if(table[i].count)sorted[j++]=&table[i];assert(j==table_used);
    qsort(sorted,table_used,sizeof(*sorted),compare_entry);
    fprintf(f,"{\"format\":\"matching-leaf-signatures-v1\",\"n\":%d,\"m\":%d,\"DD\":%d,\"rows\":[\n",n,m,DD);
    for(size_t i=0;i<table_used;i++){
        Evidence *e=&sorted[i]->evidence;
        fprintf(f,"%s[%u,%u,%u,%llu,[",i?",\n":"",e->k,e->ex,e->mult,(unsigned long long)sorted[i]->count);
        int first=1;
        for(int j=0;j<2*DD;j++)if(e->signature[j]){fprintf(f,"%s[%d,%u]",first?"":",",j,e->signature[j]);first=0;}
        fprintf(f,"]]");
    }
    fprintf(f,"\n]}\n");assert(fclose(f)==0);free(sorted);
}
static void destroy(Node *p) { if(!p)return;destroy(p->left);destroy(p->right);free(p); }
static cpp_int class_mass(void) {
    int f=0;for(int e=0;e<m;e++)f+=st[e]<0;
    return cpp_int(1)<<f;
}
static Result singleton(double cost,Evidence *evidence) {
    Node *node=0;
    if(emit_hist){node=(Node*)calloc(1,sizeof(Node));assert(node);node->evidence=*evidence;audit_snapshot(node);if(evidence->k){assert(audit_last.valid&&audit_last.evp==evidence&&audit_last.k==evidence->k);node->cert=audit_last;}}
    audit_last.valid=0;
    Result r={cost,evidence->k==2,evidence->k==3,evidence->k==4,class_mass(),node};return r;
}
static Result add(Result a,Result b) {
    Node *node=0;
    if(emit_hist){node=(Node*)calloc(1,sizeof(Node));assert(node);node->left=a.node;node->right=b.node;audit_snapshot(node);}
    Result c={a.cost+b.cost,a.n2+b.n2,a.n3+b.n3,a.n4+b.n4,a.mass+b.mass,node};
    assert(c.mass==class_mass());return c;
}
static Result lesser(Result a,Result b) {
    assert(a.mass==b.mass);
    if(a.cost<=b.cost){destroy(b.node);return a;}
    destroy(a.node);return b;
}
static int status(int x,int y) { return eid[x][y]<0 ? 0:st[eid[x][y]]; }
static void setv(int e,int v) { assert(st[e]<0);st[e]=v;fx[px[e]]--;fy[py[e]]--;if(v)pres[np++]=e; }
static void unsetv(int e) { assert(st[e]>=0);if(st[e]){assert(pres[np-1]==e);np--;}st[e]=-1;fx[px[e]]++;fy[py[e]]++; }

static int augment(int u,int t,int f) {
    if(u==t)return f;
    seen[u]=1;
    for(int v=0;v<nv;v++)if(!seen[v]&&cap[u][v]>0){
        int z=augment(v,t,f<cap[u][v]?f:cap[u][v]);
        if(z){cap[u][v]-=z;cap[v][u]+=z;return z;}
    }
    return 0;
}

static double ordered_factors(uint64_t verts,uint64_t labelled,int *h,double *lf,unsigned char *counts) {
    double out=0;
    while(verts){
        int best=-1,bs=-1;
        for(int u=0;u<n;u++)if((verts>>u)&1){
            int s=h[u];
            for(int v=0;v<n;v++)if((labelled>>v)&1)s+=adj[u][v];
            if(s>bs){bs=s;best=u;}
        }
        assert(best>=0&&bs<DD);
        if(audit_rec&&audit_group>=0){audit_last.ord[audit_group][audit_last.nord[audit_group]++]=(unsigned char)best;}
        out+=lf[bs];if(counts)counts[bs]++;labelled|=1ULL<<best;verts^=1ULL<<best;
    }
    return out;
}

/* Kernel coefficient 2^blocks r^k. Returns cost divided by r^2. */
static double witness_cost(int *xs,int *ys,int k,int blocks,int *exp_out,Evidence *evidence) {
    kcost_calls++;
    uint64_t vm=0,wm=0,cxm=0,cym=0;
    for(int i=0;i<k;i++){vm|=1ULL<<xs[i];wm|=1ULL<<ys[i];}
    int wx[NN]={0},wy[NN]={0},forcex[NN]={0},forcey[NN]={0};
    int ex=2*blocks;
    for(int i=0;i<k;i++){
        ex+=fx[xs[i]]+fy[ys[i]];
        for(int j=0;j<i;j++)ex+=adj[xs[i]][xs[j]]+adj[ys[i]][ys[j]];
        for(int u=0;u<n;u++){
            if(!((vm>>u)&1))wx[u]+=adj[u][xs[i]];
            if(!((wm>>u)&1))wy[u]+=adj[u][ys[i]];
        }
    }
    for(int e=0;e<m;e++)if(st[e]!=0){
        int x=px[e],y=py[e],a=(vm>>x)&1,b=(wm>>y)&1;
        if(a&&b){assert(st[e]>=0);continue;}
        if(a)forcey[y]=1;
        if(b)forcex[x]=1;
    }
    for(int u=0;u<n;u++){
        if(forcex[u])ex+=wx[u];
        if(forcey[u])ex+=wy[u];
        if(!((vm>>u)&1)&&(forcex[u]||wx[u]==0))cxm|=1ULL<<u;
        if(!((wm>>u)&1)&&(forcey[u]||wy[u]==0))cym|=1ULL<<u;
    }
    nv=2*n+2;int s=2*n,t=2*n+1;
    memset(cap,0,sizeof(cap));
    for(int e=0;e<m;e++)if(st[e]!=0){
        int x=px[e],y=py[e];
        if(((vm>>x)&1)||((wm>>y)&1)||((cxm>>x)&1)||((cym>>y)&1))continue;
        cap[x][n+y]=1000;
    }
    for(int u=0;u<n;u++){cap[s][u]=((cxm>>u)&1)?0:wx[u];cap[n+u][t]=((cym>>u)&1)?0:wy[u];}
    while(1){memset(seen,0,sizeof(seen));int f=augment(s,t,1000);if(!f)break;ex+=f;}
    for(int u=0;u<n;u++){
        if(!((vm>>u)&1)&&wx[u]>0&&!seen[u])cxm|=1ULL<<u;
        if(!((wm>>u)&1)&&wy[u]>0&&seen[n+u])cym|=1ULL<<u;
    }
    int check=2*blocks;
    for(int i=0;i<k;i++){
        check+=fx[xs[i]]+fy[ys[i]];
        for(int j=0;j<i;j++)check+=adj[xs[i]][xs[j]]+adj[ys[i]][ys[j]];
    }
    for(int u=0;u<n;u++){if((cxm>>u)&1)check+=wx[u];if((cym>>u)&1)check+=wy[u];}
    assert(check==ex);
    for(int e=0;e<m;e++)if(st[e]!=0){
        int x=px[e],y=py[e];
        assert((((vm>>x)&1)&&((wm>>y)&1))||((cxm>>x)&1)||((cym>>y)&1));
    }
    if(exp_out)*exp_out=ex;
    assert(ex>=0&&ex<65536);
    double out=exp2(0.5*ex)*pow(rr,k-2);
    if(evidence){memset(evidence,0,sizeof(*evidence));evidence->k=k;evidence->ex=ex;evidence->mult=1;}
    if(!plain||evidence){
        uint64_t full=(1ULL<<n)-1;
        unsigned char *cm=evidence?evidence->signature:0,*cr=evidence?evidence->signature+DD:0;
        audit_rec=(evidence!=0);
        if(audit_rec){audit_last.valid=1;audit_last.evp=evidence;audit_last.k=k;for(int i=0;i<k;i++){audit_last.xs[i]=xs[i];audit_last.ys[i]=ys[i];}audit_last.cxm=cxm;audit_last.cym=cym;for(int g=0;g<4;g++)audit_last.nord[g]=0;}
        audit_group=0;double l0=ordered_factors(full&~(vm|cxm),vm|cxm,fx,lfm,cm);
        audit_group=1;double l1=ordered_factors(full&~(wm|cym),wm|cym,fy,lfm,cm);
        audit_group=2;double l2=ordered_factors(cym,0,fy,lfr,cr);
        audit_group=3;double l3=ordered_factors(cxm,0,fx,lfr,cr);
        audit_group=-1;audit_rec=0;
        double l=l0+l1+l2+l3;
        if(!plain)out*=rf*rf*pow(1-eh,-k)*exp(0.5*l);
        if(evidence){int num=0;for(int i=0;i<2*DD;i++)num+=evidence->signature[i];assert(num==2*(n-k));}
    }
    return out;
}

// Optional per-class search limit used by the dense certificate. Every early
// return retains the already constructed valid extraction at the current node.
static long per_class_limit = 0, class_start_calls = 0;
static bool search_limit_reached() {
    return per_class_limit > 0 && kcost_calls - class_start_calls >= per_class_limit;
}

static Result two(int *xs,int *ys) {
    int blocks=(status(xs[0],ys[1])==1&&status(xs[1],ys[0])==1);
    Evidence e;
    double cost=witness_cost(xs,ys,2,blocks,0,&e);
    return singleton(cost,&e);
}

static int three_blocks(int *xs,int *ys) {
    int reach[3][3];
    for(int i=0;i<3;i++)assert(status(xs[i],ys[i])==1);
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        int z=status(xs[i],ys[j]);assert(z>=0);reach[i][j]=(i==j)||z;
    }
    for(int z=0;z<3;z++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)reach[i][j]|=reach[i][z]&&reach[z][j];
    int b=0;
    for(int i=0;i<3;i++){
        int size=0;
        for(int j=0;j<3;j++)size+=reach[i][j]&&reach[j][i];
        if(size==3)return -1;
        if(size==2)b++;
    }
    return b/2;
}

/* The 3x3 rectangle is a valid fallback. Four-witness branches are
 * retained only after all connectors are decided and all SCCs have
 * size at most two. A bounded retry chain may seek a different third edge. */
static Result three(int *xs,int *ys) {
    int b=three_blocks(xs,ys);assert(b>=0);
    Evidence e;double cost=witness_cost(xs,ys,3,b,0,&e);
    return singleton(cost,&e);
}

static int four_blocks(int *xs,int *ys) {
    int reach[4][4];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int z=status(xs[i],ys[j]);assert(z>=0);assert(i!=j||z==1);
        reach[i][j]=(i==j)||z;
    }
    for(int h=0;h<4;h++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)
        reach[i][j]|=reach[i][h]&&reach[h][j];
    int b=0;
    for(int i=0;i<4;i++){
        int size=0;for(int j=0;j<4;j++)size+=reach[i][j]&&reach[j][i];
        if(size>2)return -1;b+=size==2;
    }
    return b/2;
}

static Result fourth_connectors(int *xs,int *ys,int *qs,int qn,int qi) {
    Result old=three(xs,ys);
    if (search_limit_reached()) return old;
    if(qi==qn){
        int b=four_blocks(xs,ys);
        if(b<0)return old;
        Evidence e;double cost=witness_cost(xs,ys,4,b,0,&e);
        return lesser(old,singleton(cost,&e));
    }
    int e=qs[qi];assert(st[e]<0);
    setv(e,1);Result a=fourth_connectors(xs,ys,qs,qn,qi+1);unsetv(e);
    setv(e,0);Result b=fourth_connectors(xs,ys,qs,qn,qi+1);unsetv(e);
    return lesser(old,add(a,b));
}

static Result fourth_present(int *oldxs,int *oldys,int e) {
    int xs[4],ys[4];
    for(int i=0;i<3;i++){xs[i]=oldxs[i];ys[i]=oldys[i];}
    xs[3]=px[e];ys[3]=py[e];assert(st[e]==1);
    int qs[6],qn=0;
    for(int i=0;i<3;i++){
        int a=eid[xs[i]][ys[3]],b=eid[xs[3]][ys[i]];
        if(a>=0&&st[a]<0)qs[qn++]=a;
        if(b>=0&&st[b]<0)qs[qn++]=b;
    }
    assert(qn<=fourth_free_limit);
    for(int i=0;i<qn;i++)for(int j=i+1;j<qn;j++)if(rank_[qs[j]]<rank_[qs[i]]){
        int z=qs[i];qs[i]=qs[j];qs[j]=z;
    }
    return fourth_connectors(xs,ys,qs,qn,0);
}

static Result fourth_refine(int *xs,int *ys,int depth) {
    Result old=three(xs,ys);
    if (search_limit_reached()) return old;
    if(!depth)return old;
    uint64_t vm=0,wm=0;for(int i=0;i<3;i++){vm|=1ULL<<xs[i];wm|=1ULL<<ys[i];}
    int best=-1,score=1<<30;
    for(int e=0;e<m;e++)if(st[e]!=0&&!((vm>>px[e])&1)&&!((wm>>py[e])&1)){
        int free=0;
        for(int i=0;i<3;i++){
            int a=status(xs[i],py[e]),b=status(px[e],ys[i]);
            free+=(a<0)+(b<0);
        }
        if(free>fourth_free_limit)continue;
        /* Present edges must not already force an SCC of size >=3. */
        int reach[4][4];
        for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            int x=i<3?xs[i]:px[e],y=j<3?ys[j]:py[e];
            reach[i][j]=(i==j)||(status(x,y)==1);
        }
        for(int h=0;h<4;h++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)
            reach[i][j]|=reach[i][h]&&reach[h][j];
        int valid=1;
        for(int i=0;i<4;i++){int size=0;for(int j=0;j<4;j++)size+=reach[i][j]&&reach[j][i];valid&=size<=2;}
        if(!valid)continue;
        int degree=0;for(int j=0;j<n;j++)degree+=adj[px[e]][j]+adj[py[e]][j];
        int key=(st[e]==1?-10000000:0)+free*100000+degree*1000+rank_[e];
        if(key<score){score=key;best=e;}
    }
    if(best<0)return old;
    if(st[best]==1)return lesser(old,fourth_present(xs,ys,best));
    setv(best,1);Result a=fourth_present(xs,ys,best);unsetv(best);
    setv(best,0);Result b=fourth_refine(xs,ys,depth-1);unsetv(best);
    return lesser(old,add(a,b));
}

static Result refine(int *xs,int *ys,int depth);

static Result connectors(int *xs,int *ys,int *qs,int qn,int qi) {
    Result old=two(xs,ys);
    if (search_limit_reached()) return old;
    if(qi==qn){
        int b=three_blocks(xs,ys),complete=1;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)complete&=status(xs[i],ys[j])==1;
        if(b<0&&!(allow_complete&&complete)){
            if(retry_remaining>0){
                int e=eid[xs[2]][ys[2]],xx[3],yy[3];assert(e>=0&&st[e]==1&&!skipped[e]);
                memcpy(xx,xs,3*sizeof(int));memcpy(yy,ys,3*sizeof(int));
                skipped[e]=1;retry_remaining--;
                Result next=refine(xx,yy,maxdepth);
                retry_remaining++;skipped[e]=0;
                return lesser(old,next);
            }
            return old;
        }
        Evidence e;
        double cost=witness_cost(xs,ys,3,b<0?0:b,0,&e);
        if(b<0){e.mult=10;cost*=10;}
        Result z=(fourth_depth&&b>=0)?fourth_refine(xs,ys,fourth_depth):singleton(cost,&e);
        return lesser(old,z);
    }
    int e=qs[qi];assert(st[e]<0);
    setv(e,1);Result a=connectors(xs,ys,qs,qn,qi+1);unsetv(e);
    setv(e,0);Result b=connectors(xs,ys,qs,qn,qi+1);unsetv(e);
    return lesser(old,add(a,b));
}

static Result present_third(int *xs,int *ys,int e) {
    xs[2]=px[e];ys[2]=py[e];
    int qs[4],qn=0;
    for(int i=0;i<2;i++){
        int a=eid[xs[i]][ys[2]],b=eid[xs[2]][ys[i]];
        if(a>=0&&st[a]<0)qs[qn++]=a;
        if(b>=0&&st[b]<0)qs[qn++]=b;
    }
    for(int i=0;i<qn;i++)for(int j=i+1;j<qn;j++)if(rank_[qs[j]]<rank_[qs[i]]){int z=qs[i];qs[i]=qs[j];qs[j]=z;}
    return connectors(xs,ys,qs,qn,0);
}

static Result augment_connectors(int *oldxs,int *oldys,int *xs,int *ys,int *qs,int qn,int qi) {
    Result old=two(oldxs,oldys);
    if (search_limit_reached()) return old;
    if(qi==qn){
        int b=three_blocks(xs,ys),complete=1;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)complete&=status(xs[i],ys[j])==1;
        if(b<0&&!(allow_complete&&complete))return old;
        Evidence e;double cost=witness_cost(xs,ys,3,b<0?0:b,0,&e);
        if(b<0){e.mult=10;cost*=10;}
        Result z=(fourth_depth&&b>=0)?fourth_refine(xs,ys,fourth_depth):singleton(cost,&e);
        return lesser(old,z);
    }
    int e=qs[qi];assert(st[e]<0);
    setv(e,1);Result a=augment_connectors(oldxs,oldys,xs,ys,qs,qn,qi+1);unsetv(e);
    setv(e,0);Result b=augment_connectors(oldxs,oldys,xs,ys,qs,qn,qi+1);unsetv(e);
    return lesser(old,add(a,b));
}

static Result augmented_present(int *oldxs,int *oldys,int i,int j,int u,int v) {
    int xs[3]={u,oldxs[i],oldxs[1-i]},ys[3]={oldys[i],v,oldys[1-i]};
    if(i!=j){assert(j==1-i);ys[1]=oldys[j];ys[2]=v;}
    int qs[6],qn=0;
    for(int a=0;a<3;a++)for(int b=0;b<3;b++){
        int e=eid[xs[a]][ys[b]];
        if(e>=0&&st[e]<0)qs[qn++]=e;
    }
    for(int a=0;a<qn;a++)for(int b=a+1;b<qn;b++)if(rank_[qs[b]]<rank_[qs[a]]){int z=qs[a];qs[a]=qs[b];qs[b]=z;}
    return augment_connectors(oldxs,oldys,xs,ys,qs,qn,0);
}

static Result augment_matching(int *xs,int *ys,int depth) {
    Result old=two(xs,ys);
    if (search_limit_reached()) return old;
    if(depth==0)return old;
    int bi=-1,bj=-1,bu=-1,bv=-1,ba=-1,bb=-1,score=1<<30;
    for(int i=0;i<2;i++)for(int j=0;j<2;j++)if(i==j||(augment_long_paths&&status(xs[i],ys[j])==1))
      for(int u=0;u<n;u++)if(u!=xs[0]&&u!=xs[1])
        for(int v=0;v<n;v++)if(v!=ys[0]&&v!=ys[1]){
            int a=eid[u][ys[i]],b=eid[xs[j]][v];
            if(a<0||b<0||st[a]==0||st[b]==0)continue;
            int pending=(st[a]<0)+(st[b]<0),q=0,d=0;
            q+=(status(u,ys[1-i])<0)+(status(xs[1-j],v)<0)+(status(u,v)<0);
            for(int z=0;z<n;z++)d+=adj[u][z]+adj[v][z];
            int rank=pending*10000000+q*100000+d*1000+rank_[a]+rank_[b];
            if(rank<score){score=rank;bi=i;bj=j;bu=u;bv=v;ba=a;bb=b;}
        }
    if(bi<0)return old;
    if(st[ba]==1&&st[bb]==1)return lesser(old,augmented_present(xs,ys,bi,bj,bu,bv));
    int e=st[ba]<0?ba:bb;
    setv(e,1);Result a=augment_matching(xs,ys,depth-1);unsetv(e);
    setv(e,0);Result b=augment_matching(xs,ys,depth-1);unsetv(e);
    return lesser(old,add(a,b));
}

static int third_score(int *xs,int *ys,int e) {
    if(candidate_order==0)return rank_[e];
    int q=0;
    for(int i=0;i<2;i++)q+=(status(xs[i],py[e])<0)+(status(px[e],ys[i])<0);
    int d=0;for(int u=0;u<n;u++)d+=adj[px[e]][u]+adj[py[e]][u];
    if(candidate_order==1)return q*100000+d*1000+rank_[e];
    if(candidate_order==2)return (4-q)*100000+d*1000+rank_[e];
    return d*100000+q*1000+rank_[e];
}

static Result refine(int *xs,int *ys,int depth) {
    Result old=two(xs,ys);
    if (search_limit_reached()) return old;
    if(depth==0)return old;
    int best=-1,score=1<<30;
    for(int e=0;e<m;e++)if(!skipped[e]&&st[e]!=0&&px[e]!=xs[0]&&px[e]!=xs[1]&&py[e]!=ys[0]&&py[e]!=ys[1]){
        int z=third_score(xs,ys,e);
        if(st[e]==1)z-=10000000;
        if(z<score){score=z;best=e;}
    }
    if(best<0){
        if(augment_depth)return lesser(old,augment_matching(xs,ys,augment_depth));
        return old;
    }
    if(st[best]==1)return lesser(old,present_third(xs,ys,best));
    setv(best,1);Result a=present_third(xs,ys,best);unsetv(best);
    setv(best,0);Result b=refine(xs,ys,depth-1);unsetv(best);
    return lesser(old,add(a,b));
}

static int best_old(int *xs,int *ys,double *val) {
    int found=0,be=1<<30;
    for(int i=0;i<np;i++)for(int j=i+1;j<np;j++){
        int a=px[pres[i]],b=py[pres[i]],c=px[pres[j]],d=py[pres[j]];
        if(a==c||b==d)continue;
        int u=status(a,d),v=status(c,b);if(u<0||v<0)continue;
        int xx[3]={a,c,0},yy[3]={b,d,0},ex;
        double z=witness_cost(xx,yy,2,u&&v,&ex,0);
        if(!found||ex<be){found=1;be=ex;xs[0]=a;xs[1]=c;ys[0]=b;ys[1]=d;*val=z;}
    }
    return found;
}

static int query(void) {
    int e=-1,br=1<<30;
    for(int i=0;i<np;i++)for(int j=i+1;j<np;j++){
        int a=px[pres[i]],b=py[pres[i]],c=px[pres[j]],d=py[pres[j]];
        if(a==c||b==d)continue;
        int es[2]={eid[a][d],eid[c][b]};
        for(int z=0;z<2;z++)if(es[z]>=0&&st[es[z]]<0&&rank_[es[z]]<br){br=rank_[es[z]];e=es[z];}
    }
    if(e>=0)return e;
    for(int i=0;i<m;i++)if(st[order[i]]<0)return order[i];
    return -1;
}


static long limit_classes=0;
static long initial_classes=0;
static unsigned char selected_classes[500000];
static bool use_selection=false;
static int num_shards=1,shard_id=0;
static cpp_int skipped_mass=0;
static double min_refine_cost=0;
static double cost_bin_sums[16]={0}; static long cost_bin_counts[16]={0};
static void emit_class(int *xs,int *ys) {
    long audit_cid=audit_class_counter++;
    long class_id=initial_classes++;
    assert(class_id<500000);
    if((use_selection&&!selected_classes[class_id])||class_id%num_shards!=shard_id){skipped_mass+=class_mass();return;}
    class_start_calls = kcost_calls;
    Evidence ev;double val=witness_cost(xs,ys,2,status(xs[0],ys[1])&&status(xs[1],ys[0]),0,&ev);
    retry_remaining=retry_depth;memset(skipped,0,sizeof(skipped));
    int cb=(int)floor(log10(val));if(cb<0)cb=0;if(cb>15)cb=15;cost_bin_sums[cb]+=val;cost_bin_counts[cb]++;
    if(audit_cid<audit_lo||audit_cid>=audit_hi){audit_skipped_mass+=class_mass();return;}
    fprintf(audit_out,"C %ld",audit_cid);{uint64_t P[8]={0},A[8]={0};for(int e=0;e<m;e++){if(st[e]==1)P[e>>6]|=1ULL<<(e&63);else if(st[e]==0)A[e>>6]|=1ULL<<(e&63);}audit_hex(P);audit_hex(A);}fprintf(audit_out," %d %d %d %d %.17g\n",xs[0],xs[1],ys[0],ys[1],val);
    Result r=refine(xs,ys,val>=min_refine_cost?maxdepth:0);
    assert(r.mass==class_mass());total_mass+=r.mass;
    if(emit_hist)collect(r.node);destroy(r.node);
    fprintf(audit_out,"E %ld\n",audit_cid);
    original_total+=val;refined_total+=r.cost;original_leaves++;
    result_n2+=r.n2;result_n3+=r.n3;result_n4+=r.n4;
    if(r.cost<val*(1-1e-12))improved++;
    if(original_leaves%1000==0)fprintf(stderr,"classes=%ld ratio=%.9f calls=%ld\n",original_leaves,refined_total/original_total,kcost_calls);
}
static void reset_state(void){
    np=0;memset(fx,0,sizeof(fx));memset(fy,0,sizeof(fy));
    for(int e=0;e<m;e++){st[e]=-1;fx[px[e]]++;fy[py[e]]++;}
}
/* Disjoint compressed A/B classes. In A there is no pair far from e1.
 * The first present row/column arms are e2/e3. In B e2 is the first
 * present edge disjoint from e1; every connector is separately decided. */
static void baseline(void) {
    for(int e1=0;e1<m;e1++){
        int x=px[e1],y=py[e1];
        for(int e2=e1+1;e2<m;e2++)if(px[e2]==x)
          for(int e3=e1+1;e3<m;e3++)if(py[e3]==y){
            reset_state();
            for(int e=0;e<m;e++){
                if(e==e1||e==e2||e==e3)setv(e,1);
                else if((px[e]!=x&&py[e]!=y)||e<e1||(px[e]==x&&e<e2)||(py[e]==y&&e<e3))setv(e,0);
            }
            int xs[3]={x,px[e3],0},ys[3]={py[e2],y,0};emit_class(xs,ys);
            if(limit_classes&&original_leaves>=limit_classes)return;
        }
        for(int e2=e1+1;e2<m;e2++)if(px[e2]!=x&&py[e2]!=y){
            reset_state();
            for(int e=0;e<m;e++){
                if(e==e1||e==e2)setv(e,1);
                else if(e<e1||(px[e]!=x&&py[e]!=y&&e<e2))setv(e,0);
            }
            int a=eid[x][py[e2]],b=eid[px[e2]][y],qs[2],qn=0;
            if(a>=0&&st[a]<0)qs[qn++]=a;
            if(b>=0&&st[b]<0)qs[qn++]=b;
            for(int mask=0;mask<(1<<qn);mask++){
                for(int i=0;i<qn;i++)setv(qs[i],(mask>>i)&1);
                int xs[3]={x,px[e2],0},ys[3]={y,py[e2],0};emit_class(xs,ys);
                for(int i=qn-1;i>=0;i--)unsetv(qs[i]);
                if(limit_classes&&original_leaves>=limit_classes)return;
            }
        }
    }
}

int main(int argc,char **argv) {
    if(argc!=9 && argc!=10){fprintf(stderr,"usage: refine graph order factors depth candidate_order plain allow_complete histogram_path_or_dash [per_class_search_limit]\n");return 2;}
    if (argc==10) { per_class_limit=std::stol(argv[9]); assert(per_class_limit>0); }
    FILE *f=fopen(argv[1],"r");assert(f);assert(fscanf(f,"%d",&n)==1&&n<=NN);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)assert(fscanf(f,"%d",&sig[i][j])==1);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)assert(fscanf(f,"%d",&adj[i][j])==1);
    fclose(f);memset(eid,-1,sizeof(eid));
    for(int j=0;j<n;j++)for(int i=0;i<n;i++)if(sig[i][j]){eid[i][j]=m;px[m]=i;py[m]=j;st[m]=-1;fx[i]++;fy[j]++;m++;}
    f=fopen(argv[2],"r");assert(f);int seenorder[MM]={0};
    for(int i=0;i<m;i++){assert(fscanf(f,"%d",&order[i])==1);assert(order[i]>=0&&order[i]<m&&!seenorder[order[i]]);seenorder[order[i]]=1;rank_[order[i]]=i;}fclose(f);
    f=fopen(argv[3],"r");assert(f);int d;
    assert(fscanf(f,"%lf%lf%lf%d",&rr,&rf,&eh,&d)==4&&d<DD);
    for(int i=0;i<=d;i++){double a,b;assert(fscanf(f,"%lf%lf",&a,&b)==2);lfm[i]=log(a);lfr[i]=log(b);}fclose(f);
    maxdepth=atoi(argv[4]);candidate_order=atoi(argv[5]);plain=atoi(argv[6]);
    allow_complete=atoi(argv[7]);emit_hist=strcmp(argv[8],"-")!=0;
    if(getenv("AUG_DEPTH"))augment_depth=atoi(getenv("AUG_DEPTH"));
    if(getenv("AUG_LONG_PATHS"))augment_long_paths=atoi(getenv("AUG_LONG_PATHS"));
    if(getenv("FOURTH_DEPTH"))fourth_depth=atoi(getenv("FOURTH_DEPTH"));
    if(getenv("FOURTH_FREE_LIMIT"))fourth_free_limit=atoi(getenv("FOURTH_FREE_LIMIT"));
    if(getenv("RETRY_DEPTH"))retry_depth=atoi(getenv("RETRY_DEPTH"));
    assert(fourth_free_limit>=0&&fourth_free_limit<=6);
    if(getenv("LIMIT_CLASSES"))limit_classes=atol(getenv("LIMIT_CLASSES"));
    if(getenv("MIN_REFINE_COST"))min_refine_cost=atof(getenv("MIN_REFINE_COST"));
    assert(m<512);
    audit_out=stdout;
    if(getenv("AUDIT_LO"))audit_lo=atol(getenv("AUDIT_LO"));if(getenv("AUDIT_HI"))audit_hi=atol(getenv("AUDIT_HI"));
    fprintf(audit_out,"G %d %d\n",n,m);
    for(int e=0;e<m;e++)fprintf(audit_out,"e %d %d %d\n",e,px[e],py[e]);
    fprintf(audit_out,"R");for(int i=0;i<m;i++)fprintf(audit_out," %d",rank_[i]);fprintf(audit_out,"\n");
    fprintf(audit_out,"P maxdepth=%d candidate_order=%d plain=%d allow_complete=%d aug=%d long=%d fourth=%d fourth_free=%d retry=%d\n",maxdepth,candidate_order,plain,allow_complete,augment_depth,augment_long_paths,fourth_depth,fourth_free_limit,retry_depth);
    if(getenv("CLASS_SELECTION")){
        FILE *sel=fopen(getenv("CLASS_SELECTION"),"r");assert(sel);long k;use_selection=true;
        while(fscanf(sel,"%ld",&k)==1){assert(k>=0&&k<500000&&!selected_classes[k]);selected_classes[k]=1;}
        assert(feof(sel));fclose(sel);
    }
    if(getenv("NUM_SHARDS"))num_shards=atoi(getenv("NUM_SHARDS"));
    if(getenv("SHARD_ID"))shard_id=atoi(getenv("SHARD_ID"));
    assert(num_shards>=1&&shard_id>=0&&shard_id<num_shards);
    baseline();
    long expected_terminal=1+m;
    for(int i=0;i<n;i++){
        int row=0,col=0;for(int j=0;j<n;j++){row+=sig[i][j]!=0;col+=sig[j][i]!=0;}
        expected_terminal+=(1L<<row)-1-row+(1L<<col)-1-col;
    }
    terminal=expected_terminal;
    if(!limit_classes)assert(audit_skipped_mass+total_mass+skipped_mass+terminal==(cpp_int(1)<<m));
    if(emit_hist)write_histogram(argv[8]);
    for(int i=0;i<16;i++)if(cost_bin_counts[i])fprintf(stderr,"costbin=%d classes=%ld sum=%.12g\n",i,cost_bin_counts[i],cost_bin_sums[i]);
    fprintf(audit_out,"Z classes=%ld nodes=%ld leaves=%ld\n",audit_class_counter,audit_nodes,audit_leaves);fflush(audit_out);
    std::cerr.precision(17);
    std::cerr<<"{\"baseline\":"<<original_total<<",\"refined\":"<<refined_total<<",\"ratio\":"<<refined_total/original_total<<",\"original_leaves\":"<<original_leaves<<",\"terminal_sets\":"<<terminal<<",\"selected_two_leaves\":"<<result_n2<<",\"selected_three_leaves\":"<<result_n3<<",\"selected_four_leaves\":"<<result_n4<<",\"improved_original_leaves\":"<<improved<<",\"cost_calls\":"<<kcost_calls<<",\"histogram_rows\":"<<table_used<<",\"partition_mass\":\""<<total_mass+skipped_mass+terminal<<"\",\"processed_nonstar_mass\":\""<<total_mass<<"\",\"skipped_nonstar_mass\":\""<<skipped_mass<<"\",\"initial_classes\":"<<initial_classes<<",\"num_shards\":"<<num_shards<<",\"shard_id\":"<<shard_id<<"}\n";
    return 0;
}
