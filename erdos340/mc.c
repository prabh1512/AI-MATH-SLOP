// Mian-Chowla greedy Sidon sequence: track which positive differences are used.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  int N=atoi(argv[1]); long MAXV=atol(argv[2]);
  unsigned char *used=calloc(MAXV,1); long *a=malloc(sizeof(long)*N); int n=0;
  long c=1;
  while(n<N){
    int ok=1;
    for(int i=0;i<n;i++){ long d=c-a[i]; if(d>=MAXV){fprintf(stderr,"overflow\n");return 1;} if(used[d]){ok=0;break;} }
    if(ok){ for(int i=0;i<n;i++) used[c-a[i]]=1; a[n++]=c;
      if(used[33] ){ printf("33 appears as a difference once term index %d = %ld is added\n",n-1,c); 
        for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(a[i]-a[j]==33) printf("a[%d]=%ld - a[%d]=%ld\n",i,a[i],j,a[j]); return 0;}
    }
    c++;
  }
  // report smallest missing differences
  printf("after %d terms (last %ld): missing small diffs:",N,a[N-1]);
  int k=0; for(long d=1;d<MAXV&&k<20;d++) if(!used[d]){printf(" %ld",d);k++;}
  printf("\n");
}
