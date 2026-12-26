/* The three small functions of the page "One proved step for each instruction". */
typedef unsigned long u64;
struct box { u64 a, b; };

__attribute__((noinline)) u64 five(struct box *s, u64 k) { return s->b + k; }

/* The other two are written in assembly, so that each has exactly the instructions that the page shows. */
__asm__(".text\n"
        ".global pick5\n.type pick5,%function\npick5:\n"
        " cmp x0, x1\n add x1, x1, #5\n mov x2, #7\n csel x0, x1, x2, lo\n ret\n.size pick5, .-pick5\n"
        ".global keep5\n.type keep5,%function\nkeep5:\n"
        " mov x2, x0\n str x1, [x2, #8]\n ret\n.size keep5, .-keep5\n");
extern u64 pick5(u64, u64);
extern void keep5(struct box *, u64);

int main(void)
{
    struct box s = {1, 2};
    keep5(&s, 3);
    return (int)(five(&s, 4) + pick5(5, 6));
}
