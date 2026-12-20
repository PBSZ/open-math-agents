/* Search for independent sets saturating the necklace bound for even n.
   A variable is the phase of the largest alternating set on one odd necklace.
   Each n-bit word occurs twice, so its two occurrence labels must agree. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
typedef __SIZE_TYPE__ size_t;
#define NULL ((void *)0)
typedef struct File FILE;
int printf(const char *, ...), fflush(FILE *), atoi(const char *);
FILE *fopen(const char *,const char *);
int fclose(FILE *);
size_t fwrite(const void *,size_t,size_t,FILE *);
void *calloc(size_t,size_t);
void exit(int);
#endif

typedef unsigned U;
typedef unsigned char Byte;
typedef struct { U mask, rep, degree; } Node;
typedef struct { U id, mask; } Change;
static U *location, allow[32][32];
static Node *nodes;
/* Allocate undo records as needed, in blocks of at most 8 MiB. */
#define SHIFT 20
static Change *blocks[2049];
#define TRAIL(k) blocks[(k)>>SHIFT][(k)&((1u<<SHIFT)-1)]
static U top, n, length, size, total, seed, count, conflicts;
static U pick_order;

static U rotate(U x) { return ((x << 1) & (2*size-1)) | (x >> n); }
static void log_change(U id) {
    U b=top>>SHIFT;
    if (!blocks[b]) {
        blocks[b]=calloc(1u<<SHIFT,sizeof(Change));
        if (!blocks[b]) exit(3);
    }
    TRAIL(top)=(Change){id,nodes[id].mask};
    ++top;
}

/* Every nonconstant cycle has a rotation ending in 01. Only index those. */
static U lookup(U x) {
    if (x==0) return 1u<<5;
    if (x==2*size-1) return total<<5;
    U count=0;
    while ((x&3)!=1) { x=rotate(x); ++count; }
    U pos=location[x>>2];
    U d=nodes[pos>>5].degree;
    return (pos & ~31u) | (((pos&31)+d-count)%d);
}
static U rand32(void) {
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5; return seed;
}

static void make_graph(void) {
    location = calloc(size/2,sizeof(U));
    U bound = (2*size)/length + (1u << (length/2+1));
    nodes = calloc(bound,sizeof(Node));
    if (!location || !nodes) exit(3);
    nodes[++total]=(Node){1,0,1};
    /* A least rotation begins with zero and ends in one. */
    for (U x = 1; x < size; x+=2) {
        U z=x;
        while ((z&3)!=1) z=rotate(z);
        if (location[z>>2]) continue;
        U id = ++total, d = 0, y = x;
        if (total>=bound) exit(3);
        do {
            if ((y&3)==1) location[y>>2] = (id<<5) | d;
            ++d;
            y = rotate(y);
        } while(y!=x);
        nodes[id] = (Node){(1u<<d)-1,x,d};
    }
    nodes[++total]=(Node){1,2*size-1,1};
    for (U d = 1; d <= length; d+=2) {
        for (U i=0; i<d; ++i) {
            U mask=0;
            for (U j=0; j<d; ++j)
                if (d==1 || ((i+d-j)%d)%2==1) mask|=1u<<j;
            allow[d][i]=mask;
        }
    }
}

/* New restrictions may force labels at other occurrences. */
static int restrict_node(U id, U m) {
    U first=top;
    log_change(id);
    nodes[id].mask=m;
    while (first<top) {
        Change old=TRAIL(first);
        ++first;
        Node u=nodes[old.id];
        U x=u.rep;
        for (U i=0; i<u.degree; ++i, x=rotate(x)) {
            U a=allow[u.degree][i];
            if ((u.mask & a) && (u.mask & ~a)) continue;
            if (u.degree!=1 && (!(old.mask&a) || !(old.mask&~a))) continue;
            U dest=lookup(x^1), j=dest>>5;
            U keep=allow[nodes[j].degree][dest&31];
            if (!(u.mask&a)) keep=~keep;
            U r=nodes[j].mask & keep;
            if (!r) return 0;
            if (r!=nodes[j].mask) {
                log_change(j);
                nodes[j].mask=r;
            }
        }
    }
    return 1;
}

typedef struct { U id, remain, saved; } Choice;
static int solve(U limit) {
    Choice *stack=calloc(total+1,sizeof(Choice));
    if (!stack) exit(3);
    U depth=0, id=1;
    if (!restrict_node(1,1) || !restrict_node(total,1)) return 0;
    for (;;) {
        while (id<=total && !(nodes[id].mask & (nodes[id].mask-1))) ++id;
        if (id>total) return 1;
        stack[depth++]=(Choice){id,nodes[id].mask,top};
        for (;;) {
            if (!depth) return 0;
            Choice *c=&stack[depth-1];
            while (top>c->saved) {
                --top;
                Change h=TRAIL(top); nodes[h.id].mask=h.mask;
            }
            if (!c->remain) { --depth; continue; }
            id=c->id;
            U m=c->remain;
            U opt=m&-m;
            if (pick_order==1) opt=1u<<(31-__builtin_clz(m));
            if (pick_order==2) {
                U skip=rand32()%__builtin_popcount(m);
                while(skip--) m &= m-1;
                opt=m&-m;
            }
            c->remain^=opt;
            count++;
            if (restrict_node(id,opt)) break;
            ++conflicts;
            if (conflicts%1000000==0) {
                printf("conflicts %u depth %u id %u of %u trail %u\n",conflicts,depth,id,total,top);
                fflush(NULL);
            }
            if (conflicts>=limit) return 0;
        }
    }
}

static void save(const char *name) {
    U bytes=(size+7)/8;
    Byte *bits=calloc(bytes,1);
    if (!bits) exit(3);
    U card=0;
    for (U id=1; id<=total; ++id) {
        U x=nodes[id].rep;
        for (U i=0; i<nodes[id].degree; ++i) {
            if (!(x&1) && (allow[nodes[id].degree][i]&nodes[id].mask)) {
                U v=x>>1;
                bits[v>>3]|=1u<<(v&7); ++card;
            }
            x=rotate(x);
        }
    }
    if (card*4+total!=2*size+4) exit(4);
    printf("size %u\n",card);
    FILE *f=fopen(name,"wb");
    if (!f || fwrite(bits,1,bytes,f)!=bytes || fclose(f)) exit(5);
}
int main(int argc,char **argv) {
    if (argc<3) return 2;
    n=atoi(argv[1]);
    if (n<2 || n>30 || n%2) return 2;
    length=n+1; size=1u<<n;
    pick_order=argc>3 ? atoi(argv[3]) : 0;
    seed=argc>4 ? atoi(argv[4]) : 1;
    make_graph();
    printf("n %u necklaces %u\n",n,total); fflush(NULL);
    int ok=solve(argc>5 ? atoi(argv[5]) : 10000000);
    printf("success %d tries %u conflicts %u\n",ok,count,conflicts);
    if (ok) save(argv[2]);
    return !ok;
}
