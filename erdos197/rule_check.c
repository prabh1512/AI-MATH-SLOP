// Explicit order rule: stage(n) = block(n) + f[n mod 2^m]; within a stage sort by bit-reversed n XOR flips.
// Counts monotone 3-APs among blocks 0..K-1 (APs reaching beyond are ignored, as in the SAT relaxation).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static long pos_of[40000000];
typedef struct { long v; uint64_t key; } E;
static int cmp(const void*a,const void*b){ const E*x=a,*y=b; return x->key<y->key?-1:x->key>y->key; }
uint64_t rev(uint64_t n){ uint64_t r=0; for(int i=0;i<40;i++){ r=(r<<1)|(n&1); n>>=1; } return r; }
int main(int argc,char**argv){
  long num=atol(argv[1]), den=atol(argv[2]); int K=atoi(argv[3]); int m=atoi(argv[4]);
  unsigned long f=strtoul(argv[5],0,0); uint64_t flips=strtoull(argv[6],0,0); long cap=argc>7?atol(argv[7]):1;
  long a=2, lo[64], hi[64]; long n=0;
  for(int k=0;k<K;k++){ lo[k]=a; hi[k]=a*num/den; n+=hi[k]-lo[k]+1; a=2*hi[k]; }
  E*e=malloc(sizeof(E)*n); long t=0; long maxv=hi[K-1];
  if(maxv>=40000000){ fprintf(stderr,"too big\n"); return 1; }
  for(int k=0;k<K;k++) for(long v=lo[k];v<=hi[k];v++){
    int st=k+((f>>(v&((1L<<m)-1)))&1);
    e[t].v=v; e[t].key=((uint64_t)st<<44) | (rev(v)^flips); t++; }
  qsort(e,n,sizeof(E),cmp);
  for(long v=0;v<=maxv;v++) pos_of[v]=-1;
  for(long i=0;i<n;i++) pos_of[e[i].v]=i;
  long bad=0;
  for(long i=0;i<n;i++){ long x=e[i].v;
    for(long j=0;j<n;j++){ long y=e[j].v; if(y<=x) continue; long z=2*y-x; if(z>maxv) continue; long pz=pos_of[z]; if(pz<0) continue;
      long px=i, py=j;
      if((px<py&&py<pz)||(px>py&&py>pz)){ if(bad<3) fprintf(stderr,"  AP %ld %ld %ld\n",x,y,z); if(++bad>=cap) {printf("%ld\n",bad); return 0;} } } }
  printf("%ld\n",bad); return 0;
}
