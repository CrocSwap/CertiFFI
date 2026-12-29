/* Our own example: gives back the text of a pair (it may be NULL) and the pair itself, through the C library. */
#include <stdlib.h>
struct pair { char *text; size_t length; };
void drop_pair(struct pair *p) { free(p->text); free(p); }
