#include <stdint.h>
#include <stddef.h>
/* Own examples: lists and trees whose nodes are joined by pointers. */
struct node { struct node *next; uint64_t key; uint32_t count; uint32_t flags; };

/* 1. Reads every node. */
uint64_t list_total(const struct node *p) {
    uint64_t s = 0;
    for (; p; p = p->next) s += p->count;
    return s;
}
/* 2. Gives back the first node with this key, or NULL. */
struct node *list_find(struct node *p, uint64_t key) {
    while (p && p->key != key) p = p->next;
    return p;
}
/* 3. Changes one field of one node; every other node stays. */
uint32_t list_hit(struct node *p, uint64_t key) {
    for (; p; p = p->next)
        if (p->key == key) { p->count++; return 1; }
    return 0;
}
/* 4. A search tree: only its loop round is wanted. */
struct tree { struct tree *left, *right; uint64_t key, value; };
uint64_t tree_get(const struct tree *t, uint64_t key, uint64_t none) {
    while (t) {
        if (t->key == key) return t->value;
        t = key < t->key ? t->left : t->right;
    }
    return none;
}
int main(int c, char **v) {
    struct node a = {0, 1, 2, 3}; struct tree t = {0, 0, 1, 2}; (void)v;
    return (int)(list_total(&a) + (list_find(&a, (uint64_t)c) != 0) + list_hit(&a, 1) + tree_get(&t, (uint64_t)c, 0));
}
