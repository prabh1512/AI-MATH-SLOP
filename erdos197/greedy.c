// Fair greedy: repeatedly place the smallest unplaced y in S such that for every placed x,
// 2y-x is not an unplaced element of S. Reports coverage T = max t with S∩[1,t] all placed.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef int (*pred)(long);
static int which; static unsigned char *rnd;
int tm(long n){ return __builtin_popcountl(n)&1; }
int inS(long n,int side){ // side 0 = A, 1 = B
  int a;
  switch(which){
    case 0: a = tm(n)==0; break;                 // Thue-Morse
    case 1: a = rnd[n]; break;                   // random
    case 2: a = (__builtin_popcountl(n)%3)==0 ? 1 : (__builtin_popcountl(n)%3==1?0:(n&1)); break;
    case 3: { long m=n; while(!(m&1)) m>>=1; a = tm(m)==0; } break; // TM of odd part
    case 4: a = tm(n/3)==0; break;
    default: a = 0;
  }
  return side==0 ? a : !a;
}
int main(int argc,char**argv){
  which=atoi(argv[1]); int side=atoi(argv[2]); long steps=atol(argv[3]); long LIM=atol(argv[4]);
  rnd=malloc(4*LIM+10); srand(12345); for(long i=0;i<4*LIM+10;i++) rnd[i]=rand()&1;
  unsigned char *pl=calloc(4*LIM+10,1); long *P=malloc(sizeof(long)*steps); long n=0, low=1;
  while(n<steps){
    while(!inS(low,side)||pl[low]) low++;
    long y; int found=0;
    for(y=low; y<LIM; y++){
      if(!inS(y,side)||pl[y]) continue;
      int ok=1;
      for(long i=0;i<n;i++){ long z=2*y-P[i]; if(z>=1 && inS(z,side) && !pl[z]){ok=0;break;} }
      if(ok){found=1;break;}
    }
    if(!found){ printf("STUCK at step %ld, coverage T=%ld\n",n,low-1); return 0; }
    P[n++]=y; pl[y]=1;
    if((n&(n-1))==0) printf("step %ld placed %ld coverage T=%ld\n",n,y,low-1);
  }
  printf("done %ld steps coverage %ld\n",n,low-1);
}
