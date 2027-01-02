/* The address of a called function stands in the loader's table, or in a struct behind a variable of another file. Two of these functions are
   proved here: by_table and open_it. With a library libaway.so that defines parent_class, hook, other and note, gcc 13.3 makes the program
   file with the sha256 in Code.lean by: gcc -O2 -fPIC -shared -fno-plt -nostdlib -Wl,-z,now -o pointers.so pointers.c -L. -laway */
struct object { long count; };
struct ops { long size; long (*open)(long); };
struct class { long size; struct ops *ops; void (*finalize)(struct object *); };
extern struct class *parent_class;
static struct class *mine;
extern void (*hook)(struct object *);
extern long other(long);
extern void note(struct object *);

/* A: the loader table itself (-fno-plt). */
long by_table(long x) { return other(x) + 1; }
/* B: byte 16 of the struct that parent_class points to; another call stands before it. */
long finish(struct object *o) { note(o); parent_class->finalize(o); return 7; }
/* C: a struct behind a struct. */
long open_it(long x) { return parent_class->ops->open(x) + 1; }
/* D: the same as B, but the variable belongs to this file. */
void set_mine(struct class *c) { mine = c; }
long finish_mine(struct object *o) { note(o); mine->finalize(o); return 7; }
/* E: the address stands in a variable of another file itself. */
long drop(struct object *o) { note(o); hook(o); return 7; }
