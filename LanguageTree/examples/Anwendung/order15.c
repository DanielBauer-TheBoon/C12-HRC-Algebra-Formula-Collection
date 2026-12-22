/* HRCQ-015.1 order. C11 standalone command line reference.
   Fixed vocabulary. No external files, no allocation, no dependence on byte order.
   This executable expects an already recovered endpoint and an intact rank. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define VERSION "HRCQ-015.1"
#define MODE "order"
enum { WORDS=185, MAXSETS=716, SIDELEN=13 };
typedef uint16_t word;
static const word vocab[] = {
    0x000F,0x0033,0x0055,0x0069,0x0096,0x00AA,0x00CC,0x00F0,0x00FF,0x0330,
    0x0550,0x0690,0x0960,0x0AA0,0x0CC0,0x0F00,0x0F0F,0x0FF0,0x0FFF,0x1111,
    0x1717,0x17E8,0x1B1B,0x1BE4,0x1D1D,0x1DE2,0x1E1E,0x1EE1,0x2222,0x2727,
    0x27D8,0x2B2B,0x2BD4,0x2D2D,0x2DD2,0x2E2E,0x2ED1,0x3300,0x3333,0x33CC,
    0x3535,0x35CA,0x3636,0x36C9,0x3939,0x39C6,0x3A3A,0x3AC5,0x3C3C,0x3CC3,
    0x4444,0x4747,0x47B8,0x4B4B,0x4BB4,0x4D4D,0x4DB2,0x4E4E,0x4EB1,0x5353,
    0x53AC,0x5500,0x5555,0x55AA,0x5656,0x56A9,0x5959,0x59A6,0x5A5A,0x5AA5,
    0x5C5C,0x5CA3,0x6363,0x639C,0x6565,0x659A,0x6666,0x6669,0x6696,0x6699,
    0x6900,0x6966,0x6969,0x6996,0x6999,0x6A6A,0x6A95,0x6C6C,0x6C93,0x7171,
    0x718E,0x7272,0x728D,0x7474,0x748B,0x7777,0x7878,0x7887,0x8778,0x8787,
    0x8888,0x8B74,0x8B8B,0x8D72,0x8D8D,0x8E71,0x8E8E,0x936C,0x9393,0x956A,
    0x9595,0x9600,0x9666,0x9669,0x9696,0x9699,0x9966,0x9969,0x9996,0x9999,
    0x9A65,0x9A9A,0x9C63,0x9C9C,0xA35C,0xA3A3,0xA55A,0xA5A5,0xA659,0xA6A6,
    0xA956,0xA9A9,0xAA00,0xAA55,0xAAAA,0xAC53,0xACAC,0xB14E,0xB1B1,0xB24D,
    0xB2B2,0xB44B,0xB4B4,0xB847,0xB8B8,0xBBBB,0xC33C,0xC3C3,0xC53A,0xC5C5,
    0xC639,0xC6C6,0xC936,0xC9C9,0xCA35,0xCACA,0xCC00,0xCC33,0xCCCC,0xD12E,
    0xD1D1,0xD22D,0xD2D2,0xD42B,0xD4D4,0xD827,0xD8D8,0xDDDD,0xE11E,0xE1E1,
    0xE21D,0xE2E2,0xE41B,0xE4E4,0xE817,0xE8E8,0xEEEE,0xF000,0xF00F,0xF0F0,
    0xF0FF,0xFF00,0xFF0F,0xFFF0,0xFFFF,
};
_Static_assert(sizeof vocab / sizeof vocab[0] == WORDS, "vocabulary size");
static unsigned char in_vocab[65536];
static const unsigned factor[]={1,1,2,6};
static const unsigned perm[][3]={
    {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
};

typedef struct { word x[3]; } item;
typedef struct {
    word end;
    unsigned depth,sets,count,width;
    item group[MAXSETS];
} plan;

static int word_of(const char *s, word *v, int canonical) {
    unsigned x=0;
    if (strlen(s)!=4) return 0;
    for (unsigned j=0;j<4;j++) {
        char c=s[j];
        unsigned d;
        if (c>='0' && c<='9') d=(unsigned)(c-'0');
        else if (c>='A' && c<='F') d=(unsigned)(c-'A')+10;
        else if (!canonical && c>='a' && c<='f') d=(unsigned)(c-'a')+10;
        else return 0;
        x=16*x+d;
    }
    *v=(word)x;
    return 1;
}

/* Within one endpoint all minimal groups have the same size. */
static int make_plan(word x,plan *p) {
    p->end=x;
    p->sets=0;
    if (!x || in_vocab[x]) {
        p->depth=x?1:0;
        p->group[p->sets++]=(item){{x,0,0}};
    } else {
        p->depth=2;
        for (unsigned i=0;i<WORDS;i++) {
            word a=vocab[i], b=(word)(a^x);
            if (a<b && in_vocab[b]) p->group[p->sets++]=(item){{a,b,0}};
        }
        if (!p->sets) {
            p->depth=3;
            for (unsigned i=0;i<WORDS;i++) for (unsigned j=i+1;j<WORDS;j++) {
                word a=vocab[i], b=vocab[j], c=(word)(x^a^b);
                if (b<c && in_vocab[c]) {
                    if (p->sets==MAXSETS) return 0;
                    p->group[p->sets++]=(item){{a,b,c}};
                }
            }
        }
    }
    p->count=p->sets*factor[p->depth];
    p->width=0;
    while ((1u<<p->width)<p->count) p->width++;
    return p->count>0 && p->width<=SIDELEN;
}
static void format_rank(unsigned r,unsigned width,char *s) {
    if (width==0) { strcpy(s,"-"); return; }
    for (unsigned i=0;i<width;i++) s[i]=(char)('0'+((r>>(width-1-i))&1u));
    s[width]='\0';
}
static unsigned pos(unsigned n,unsigned q,unsigned i) {
    return n==2 ? (i^q) : perm[q][i];
}
static int decode(const plan *p,const char *s,item *u) {
    unsigned r=0;
    if (p->width==0) {
        if (strcmp(s,"-")) return 0;
    } else {
        if (strlen(s)!=p->width) return 0;
        for (unsigned i=0;i<p->width;i++) {
            if (s[i]!='0' && s[i]!='1') return 0;
            r=2*r+(unsigned)(s[i]-'0');
        }
    }
    if (r>=p->count) return 0;
    const unsigned f=factor[p->depth],j=r/f,q=r%f;
    *u=(item){{0,0,0}};
    for (unsigned i=0;i<p->depth;i++) u->x[i]=p->group[j].x[pos(p->depth,q,i)];
    return 1;
}
static int cmp(item a,item b) {
    for (unsigned i=0;i<3;i++) if (a.x[i]!=b.x[i]) return a.x[i]<b.x[i]?-1:1;
    return 0;
}
static int encode(const plan *p,item u,unsigned n,char *s) {
    item sorted=u;
    if (n!=p->depth) return 0;
    for (unsigned i=0;i<n;i++) for (unsigned j=i+1;j<n;j++)
        if (sorted.x[j]<sorted.x[i]) {
            word z=sorted.x[j];sorted.x[j]=sorted.x[i];sorted.x[i]=z;
        }
    unsigned lo=0,hi=p->sets;
    while (lo<hi) {
        unsigned m=(lo+hi)/2;
        if (cmp(p->group[m],sorted)<0) lo=m+1;
        else hi=m;
    }
    if (lo==p->sets || cmp(p->group[lo],sorted)) return 0;
    for (unsigned q=0;q<factor[n];q++) {
        unsigned i=0;
        while (i<n && u.x[i]==sorted.x[pos(n,q,i)]) i++;
        if (i==n) { format_rank(lo*factor[n]+q,p->width,s); return 1; }
    }
    return 0;
}
static void print_terms(item u,unsigned n) {
    if (n==0) putchar('-');
    for (unsigned i=0;i<n;i++) printf("%s%04X",i?" ":"",(unsigned)u.x[i]);
    putchar('\n');
}

/* Enumerate every endpoint from XORs of up to three words. The zero
   endpoint is included independently. Output records in endpoint/rank order. */
static int stream(plan *p) {
    static unsigned char ends[65536]={1};
    for (unsigned i=0;i<WORDS;i++) {
        word a=vocab[i];ends[a]=1;
        for (unsigned j=i+1;j<WORDS;j++) {
            word b=(word)(a^vocab[j]);ends[b]=1;
            for (unsigned k=j+1;k<WORDS;k++) ends[b^vocab[k]]=1;
        }
    }
    puts(VERSION " " MODE);
    for (unsigned i=0;i<WORDS;i++) printf("%04X%c",(unsigned)vocab[i],i+1==WORDS?'\n':' ');
    unsigned long unused=0;
    for (unsigned x=0;x<65536;x++) if (ends[x]) {
        if (!make_plan((word)x,p)) return 0;
        char s[SIDELEN+1],back[SIDELEN+1];
        item u;
        for (unsigned r=0;r<(1u<<p->width);r++) {
            format_rank(r,p->width,s);
            int valid=decode(p,s,&u);
            if (r>=p->count) { if (valid) return 0; unused++; continue; }
            if (!valid || (u.x[0]^u.x[1]^u.x[2])!=x ||
                !encode(p,u,p->depth,back) || strcmp(s,back)) return 0;
            printf("%04X %s ",x,back);
            print_terms(u,p->depth);
        }
    }
    printf("unused %lu\n",unused);
    return !ferror(stdout);
}
static int run(int argc,char **argv) {
    plan p; item u={{0,0,0}};
    for (unsigned i=0;i<WORDS;i++) {
        if (!vocab[i] || (i && vocab[i-1]>=vocab[i])) return 0;
        in_vocab[vocab[i]]=1;
    }
    if (argc==2 && !strcmp(argv[1],"stream")) return stream(&p);
    if (argc>=2 && argc<=5 && !strcmp(argv[1],"encode")) {
        unsigned n=(unsigned)argc-2;
        if (n==1 && !strcmp(argv[2],"-")) n=0;
        word x=0;
        for (unsigned i=0;i<n;i++) {
            if (!word_of(argv[2+i],&u.x[i],0) || !in_vocab[u.x[i]]) return 0;
            x^=u.x[i];
        }
        char s[SIDELEN+1];
        if (!make_plan(x,&p) || !encode(&p,u,n,s)) return 0;
        printf(VERSION " " MODE " %04X %s\n",(unsigned)x,s);
        return 1;
    }
    if ((argc==4 || argc==6) && !strcmp(argv[1],"decode")) {
        if (argc==6 && (strcmp(argv[2],VERSION) || strcmp(argv[3],MODE))) return 0;
        word x;
        if (!word_of(argv[argc-2],&x,1) || !make_plan(x,&p) ||
            !decode(&p,argv[argc-1],&u)) return 0;
        print_terms(u,p.depth);
        return 1;
    }
    return 0;
}
int main(int argc,char **argv) {
    if (run(argc,argv)) return EXIT_SUCCESS;
    fputs("Invalid input. Use encode [WORD ...] or decode [HRCQ-015.1 order] END SIDE.\n",stderr);
    return EXIT_FAILURE;
}
