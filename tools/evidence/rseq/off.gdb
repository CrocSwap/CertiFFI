set pagination off
set confirm off
catch syscall 277
run
printf "OFF __rseq_offset=%ld __rseq_size=%d tpidr=%#lx\n", *(long*)&__rseq_offset, *(int*)&__rseq_size, $tpidr
kill
