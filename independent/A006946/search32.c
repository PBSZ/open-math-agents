/* Low-memory, deterministic necklace search for even lengths 2..32.
   Build with a 64-bit Clang or GCC. Usage: search32 N output.bin
   A failed run makes no assertion about the existence of solutions. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
typedef __SIZE_TYPE__ size_t;
typedef struct File FILE;
int printf(const char *, ...), fflush(FILE *), atoi(const char *);
FILE *fopen(const char *,const char *);
int fclose(FILE *);
size_t fwrite(const void *,size_t,size_t,FILE *);
void *calloc(size_t,size_t);
void exit(int);
#endif

typedef unsigned long long W;
typedef unsigned U;
typedef unsigned char Byte;
typedef struct { W mask, info; } Node;
typedef struct { W mask; U id; } Record;
typedef struct { W rest; U id, saved; } Choice;
static U n, L, total, top, depth, checkpoint;
static W N, all, patterns[34][34], allowed[34][34];
static U *loc;
static Node *nodes;
static Record *undo;
static Choice *stack;
static U capacity;
#define CHOICES (1u<<22)

static inline W rot(W x, U p) {
    return ((x<<p) & all) | (x>>(L-p));
}
static inline U degree(U id) { return nodes[id].info >> 40; }
static inline W rep(U id) { return nodes[id].info & all; }
static void *array(W k, size_t width) {
    void *ptr=calloc(k,width);
    if (!ptr) { printf("allocation failed\n"); exit(3); }
    return ptr;
}

/* A representative is the smallest rotation. Save the index only at rotations
   ending in 01. The upper bits of the offset can be recovered by comparing
   rotations of the representative. */
static void initialize(void) {
    loc=array(N/2,sizeof(U));
    W limit=2*N/L+(1ULL << (L/2+1))+3;
    if (limit >= (1ULL<<28)) exit(3);
    nodes=array(limit,sizeof(Node));
    nodes[++total]=(Node){1,1ULL<<40};
    for (W x=1; x<N; x+=2) {
        W y=x;
        while ((y&3)!=1) y=rot(y,1);
        if (loc[y>>2]) continue;
        U id=++total, d=0;
        if (id+1>=limit) exit(3);
        y=x;
        do {
            if ((y&3)==1) loc[y>>2]=(id<<4)|(d&15);
            y=rot(y,1);
            ++d;
        } while (y!=x);
        nodes[id]=(Node){(1ULL<<d)-1,x|((W)d<<40)};
    }
    nodes[++total]=(Node){1,all|(1ULL<<40)};
    for (U d=1; d<=L; d+=2)
        for (U i=0; i<d; ++i)
            for (U j=0; j<d; ++j)
                if (d==1 || ((i+d-j)%d)%2) {
                    allowed[d][i]|=1ULL<<j;
                    patterns[d][j]|=1ULL<<i;
                }
    capacity=(L<=23 ? 1u<<21 : (L==33 ? 1u<<28 : 1u<<26));
    undo=array(capacity,sizeof(Record));
    stack=array(CHOICES,sizeof(Choice));
}

static inline U locate(W x, U *offset) {
    if (x==0 || x==all) { *offset=0; return x==0 ? 1 : total; }
    U turns=0;
    while ((x&3)!=1) { x=rot(x,1); ++turns; }
    U packed=loc[x>>2], id=packed>>4, p=packed&15;
    W r=rep(id);
    if (rot(r,p)!=x) {
        p+=16;
        if (rot(r,p)!=x) p+=16;
    }
    U d=degree(id);
    *offset=(p>=turns ? p-turns : p+d-turns);
    return id;
}

/* After a restriction the phases form an arc in step-two order, with
   at most (d+1)/2 points. Each position's feasible phases and their
   complements are arcs of those sizes too. Agreement at both endpoints
   thus forces agreement throughout the restricted arc. */
static inline W fixed_positions(U d, W mask, W *sample) {
    W full=(1ULL<<d)-1;
    if (mask==full && d>1) { *sample=0; return 0; }
    U p=__builtin_ctzll(mask);
    *sample=patterns[d][p];
    if (!(mask&(mask-1))) return full;
    W start=mask & ~((mask<<2)|(mask>>(d-2)));
    W end=mask & ~((mask>>2)|(mask<<(d-2)));
    return full & ~(patterns[d][__builtin_ctzll(start)] ^
                    patterns[d][__builtin_ctzll(end)]);
}
static inline void set_mask(U id,W mask) {
    if (top==capacity) { printf("propagation too long\n"); exit(4); }
    undo[top++]=(Record){nodes[id].mask,id};
    nodes[id].mask=mask;
}
static int propagate(U id,W mask) {
    U head=top;
    set_mask(id,mask);
    while (head<top) {
        /* A single assignment can force millions of later labels. Keep the
           live queue intact, discarding only old undo records. Any conflict
           past a checkpoint is reported as search failure. */
        if (top > capacity-64 && head>0) {
            U live=top-head;
            for (U i=0; i<live; ++i) undo[i]=undo[i+head];
            top=live;
            head=depth=0;
            checkpoint=id;
            printf("early checkpoint %u, queue %u\n",id,live);
            fflush(0);
        }
        Record prev=undo[head++];
        U a=prev.id, d=degree(a);
        W vals, dummy;
        W changed=fixed_positions(d,nodes[a].mask,&vals);
        if (d!=1) changed &= ~fixed_positions(d,prev.mask,&dummy);
        while (changed) {
            U i=__builtin_ctzll(changed), j;
            changed &= changed-1;
            U b=locate(rot(rep(a),i)^1,&j);
            W keep=allowed[degree(b)][j];
            if (!((vals>>i)&1)) keep=~keep;
            W smaller=nodes[b].mask & keep;
            if (!smaller) return 0;
            if (smaller!=nodes[b].mask) set_mask(b,smaller);
        }
    }
    return 1;
}

static int solve(void) {
    U id=1, conflicts=0;
    W trials=0;
    if (!propagate(1,1) || !propagate(total,1)) return 0;
    for (;;) {
        while (id<=total && !(nodes[id].mask & (nodes[id].mask-1))) ++id;
        if (id>total) break;
        if (top>=capacity/2 || depth>=CHOICES) {
            top=depth=0;
            checkpoint=id;
            printf("committed up to %u / %u, conflicts %u\n",id-1,total,conflicts);
            fflush(0);
        }
        stack[depth++]=(Choice){nodes[id].mask,id,top};
        for (;;) {
            if (!depth) {
                printf("backtracking exhausted at checkpoint %u\n",checkpoint);
                return 0;
            }
            Choice *c=&stack[depth-1];
            while (top>c->saved) {
                Record r=undo[--top];
                nodes[r.id].mask=r.mask;
            }
            if (!c->rest) { --depth; continue; }
            id=c->id;
            W opt=c->rest & -c->rest;
            c->rest^=opt;
            ++trials;
            if (propagate(id,opt)) break;
            if (++conflicts>=10000000) return 0;
        }
    }
    printf("trials %llu, conflicts %u\n",trials,conflicts);
    return 1;
}
static int save(const char *name) {
    W count=0, len=(N+7)/8;
    Byte *bits=array(len,1);
    for (U a=1; a<=total; ++a) {
        U d=degree(a);
        W ones=patterns[d][__builtin_ctzll(nodes[a].mask)];
        while (ones) {
            U i=__builtin_ctzll(ones);
            ones &= ones-1;
            W x=rot(rep(a),i);
            if ((x&1)==0) {
                bits[x>>4]|=1u<<((x>>1)&7);
                ++count;
            }
        }
    }
    printf("size %llu\n",count);
    if (4*count+total!=2*N+4) return 5;
    FILE *f=fopen(name,"wb");
    if (!f || fwrite(bits,1,len,f)!=len || fclose(f)) return 6;
    return 0;
}
int main(int argc,char **argv) {
    if (argc!=3) return 2;
    n=atoi(argv[1]);
    if (n<2 || n>32 || n%2) return 2;
    L=n+1; N=1ULL<<n; all=2*N-1;
    initialize();
    printf("n=%u necklaces=%u\n",n,total);
    fflush(0);
    if (!solve()) return 1;
    return save(argv[2]);
}
