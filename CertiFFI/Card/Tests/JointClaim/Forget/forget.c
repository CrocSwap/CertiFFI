/* Our own example: takes the first item with this data out of a list with links in both directions and frees it.
   1 if there was one, 0 if not. gcc -O2 -static -fno-pie -no-pie */
#include <stdlib.h>
struct item { struct item *prev, *next; void *data; };
struct list { struct item *first, *last; };
int forget(struct list *l, void *data)
{
    for (struct item *i = l->first; i; i = i->next)
        if (i->data == data) {
            if (i->prev) i->prev->next = i->next; else l->first = i->next;
            if (i->next) i->next->prev = i->prev; else l->last = i->prev;
            free(i);
            return 1;
        }
    return 0;
}
