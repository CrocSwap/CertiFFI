#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <string.h>
#include <stdio.h>
#include <errno.h>
static int op(unsigned type, unsigned long long cfg, unsigned long long bs, int pid, int cpu, const char *n){
  struct perf_event_attr a; memset(&a,0,sizeof a); a.size=sizeof a; a.type=type; a.config=cfg; a.exclude_kernel=1; a.exclude_hv=1;
  if(bs){a.sample_type=PERF_SAMPLE_BRANCH_STACK; a.branch_sample_type=bs; a.sample_period=100000;}
  int fd=syscall(SYS_perf_event_open,&a,pid,cpu,-1,0); printf("%-40s fd=%d errno=%d (%s)\n",n,fd,fd<0?errno:0,fd<0?strerror(errno):"ok"); if(fd>=0)close(fd); return fd;}
int main(){ op(13,0,0,0,-1,"arm_spe_0 self (type 13)"); op(PERF_TYPE_HARDWARE,PERF_COUNT_HW_INSTRUCTIONS,0,0,-1,"pmuv3 instructions self");
 op(PERF_TYPE_HARDWARE,PERF_COUNT_HW_INSTRUCTIONS,PERF_SAMPLE_BRANCH_USER|PERF_SAMPLE_BRANCH_ANY,0,-1,"branch-stack (BRBE) self");
 op(13,0,0,-1,0,"arm_spe_0 cpu0 system-wide"); return 0;}
