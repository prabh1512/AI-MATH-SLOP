// Search f: Z/2^m -> {0,1} (stage delay) and g: orientation of the lowest L 2-adic levels.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef struct { long v; uint64_t key; } E;
static int cmp(const void*a,const void*b){ const E*x=a,*y=b; return x->key<y->key?-1:x->key>y->key; }
uint64_t rev(uint64_t n){ uint64_t r=0; for(int i=0;i<40;i++){ r=(r<<1)|(n&1); n>>=1; } return r; }
static long *pos_of; static E *e; static long lo[64],hi[64],n,maxv;
long count(int K,int m,unsigned long f,uint64_t flips,long cap){
  long t=0;
  for(int k=0;k<K;k++) for(long v=lo[k];v<=hi[k];v++){
    int st=k+((f>>(v&((1L<<m)-1)))&1); e[t].v=v; e[t].key=((uint64_t)st<<44)|(rev(v)^flips); t++; }
  qsort(e,n,sizeof(E),cmp);
  for(long i=0;i<n;i++) pos_of[e[i].v]=i;
  long bad=0;
  for(long i=0;i<n;i++){ long x=e[i].v;
    for(long j=0;j<n;j++){ long y=e[j].v; if(y<=x) continue; long z=2*y-x; if(z>maxv) continue; long pz=pos_of[z]; if(pz<0) continue;
      if((i<j&&j<pz)||(i>j&&j>pz)) if(++bad>=cap) return bad; } }
  return bad;
}
int main(int argc,char**argv){
  long num=atol(argv[1]),den=atol(argv[2]); int K=atoi(argv[3]); int M=atoi(argv[4]); int L=atoi(argv[5]);
  long a=2; n=0; for(int k=0;k<K;k++){ lo[k]=a; hi[k]=a*num/den; n+=hi[k]-lo[k]+1; a=2*hi[k]; } maxv=hi[K-1];
  pos_of=malloc(sizeof(long)*(maxv+1)); for(long v=0;v<=maxv;v++) pos_of[v]=-1; e=malloc(sizeof(E)*n);
  long best=1L<<60; 
  for(int m=1;m<=M;m++) for(unsigned long f=0;f<(1UL<<(1<<m));f++) for(uint64_t g=0;g<(1UL<<L);g++){
    uint64_t flips=0; for(int i=0;i<L;i++) if(g>>i&1) flips|=1ULL<<(39-i);
    long c=count(K,m,f,flips,best+1);
    if(c<=best){ if(c<best) printf("m=%d f=0x%lx g=0x%lx bad=%ld\n",m,f,(unsigned long)g,c); best=c; fflush(stdout); }
    if(best==0){} }
  printf("best=%ld (elements %ld)\n",best,n);
}
