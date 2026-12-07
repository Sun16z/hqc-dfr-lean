/* Exact fixed-weight covariance bridge audit. Standalone, no HQC KEM claims.
 * Input: N_KEYS records of 2*w little-endian uint32 indices, y then x.
 * Build: clang -O3 -Wall -Wextra -Werror -frounding-math exact_bridge.c -lgmp -lm -o exact_bridge
 */
#include <stdio.h>
#include <gmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

typedef struct { unsigned n,w,r,e,b; const char *name; } Params;
typedef struct { mpq_t rem,eta; } Pair;
static void die(const char *s) { fprintf(stderr,"%s\n",s); exit(EXIT_FAILURE); }
static void *alloc(size_t n,size_t s) { void *p=calloc(n,s); if(!p) die("allocation failed"); return p; }
static void scale(mpq_t z,const mpq_t a,unsigned long k) {
    mpq_set(z,a); mpz_mul_ui(mpq_numref(z),mpq_numref(z),k); mpq_canonicalize(z);
}
static void char_exact(mpq_t q,unsigned n,unsigned v,unsigned r) {
    mpz_t a,b,c,sum,den;
    mpz_inits(a,b,c,sum,den,NULL);
    mpz_bin_uiui(den,n,r);
    for(unsigned j=0;j<=v && j<=r;j++){
        if(r-j>n-v) continue;
        mpz_bin_uiui(a,v,j); mpz_bin_uiui(b,n-v,r-j);
        mpz_mul(c,a,b);
        if(j&1u) mpz_sub(sum,sum,c); else mpz_add(sum,sum,c);
    }
    mpq_set_num(q,sum); mpq_set_den(q,den); mpq_canonicalize(q);
    mpz_clears(a,b,c,sum,den,NULL);
}
static double upper(const mpq_t q) {
    if(mpq_sgn(q)<0) die("upper expects nonnegative value");
    double v=mpq_get_d(q);
    if(!isfinite(v)) die("nonfinite output");
    mpq_t t; mpq_init(t); mpq_set_d(t,v);
    if(mpq_cmp(t,q)<0) v=nextafter(v,INFINITY);
    mpq_set_d(t,v); if(mpq_cmp(t,q)<0) die("rounding failure");
    mpq_clear(t); return v;
}
static void read_support(unsigned *x,unsigned w,unsigned n,unsigned char *seen) {
    memset(seen,0,n);
    for(unsigned i=0;i<w;i++){
        unsigned char v[4]; if(fread(v,1,4,stdin)!=4) die("short input");
        uint32_t a=(uint32_t)v[0]|((uint32_t)v[1]<<8)|((uint32_t)v[2]<<16)|((uint32_t)v[3]<<24);
        if(a>=n || seen[a]) die("invalid support");
        seen[a]=1; x[i]=a;
    }
}
static void ac(unsigned *a,const unsigned *x,Params p) {
    memset(a,0,p.b*sizeof(*a));
    for(unsigned i=0;i<p.w;i++) for(unsigned j=0;j<p.w;j++) if(i!=j){
        unsigned d=(x[j]+p.n-x[i])%p.n; if(d<p.b) a[d]++;
    }
}
int main(int argc,char **argv) {
    const Params pars[]={{17669,67,76,76,384,"HQC-1"},{35851,101,114,114,640,"HQC-3"},{57637,132,150,150,640,"HQC-5"}};
    if(argc!=4) die("usage: exact_bridge {1|3|5} nkeys chi_csv");
    char *end; long level=strtol(argv[1],&end,10); if(*end || (level!=1 && level!=3 && level!=5)) die("bad level");
    long nk=strtol(argv[2],&end,10); if(*end || nk<=0 || nk>1000000) die("bad nkeys");
    Params p=pars[(level-1)/2]; unsigned m=p.w+1;
    mpq_t *chi=alloc(m,sizeof(*chi)), *rho=alloc(m,sizeof(*rho)), *bound=alloc(m,sizeof(*bound));
    Pair *tab=alloc((size_t)m*m,sizeof(*tab));
    mpq_t s, M2, t,u,v, q, af, bx,by, alpha, factor, R,E,absR,maxR,maxE,ratio,maxRatio,one,mu,C,Vlin,Vex;
    mpq_inits(s,M2,t,u,v,q,af,bx,by,alpha,factor,R,E,absR,maxR,maxE,ratio,maxRatio,one,mu,C,Vlin,Vex,NULL);
    mpq_set_ui(one,1,1);
    FILE *csv=fopen(argv[3],"w"); if(!csv) die("cannot open chi output");
    fprintf(csv,"c,chi_exact\n");
    for(unsigned c=0;c<m;c++){
        mpq_init(chi[c]); mpq_init(rho[c]); mpq_init(bound[c]);
        char_exact(chi[c],p.n,2*(p.w-c),p.r);
        gmp_fprintf(csv,"%u,%Qd\n",c,chi[c]);
    }
    fclose(csv);
    mpq_sub(s,chi[1],chi[0]); unsigned argmax=0;
    for(unsigned c=0;c<m;c++){
        scale(t,s,c); mpq_add(t,t,chi[0]); mpq_sub(rho[c],chi[c],t);
        if(c<2){ if(mpq_sgn(rho[c])) die("nonzero endpoint rho"); continue; }
        mpq_abs(t,rho[c]); mpq_set_ui(u,c*(c-1),1); mpq_div(t,t,u);
        if(mpq_cmp(t,M2)>0){ mpq_set(M2,t); argmax=c; }
    }
    for(unsigned c=2;c<m;c++) scale(bound[c],M2,c*(c-1));
    char_exact(alpha,p.n,2,p.e); mpq_abs(factor,alpha); mpq_div_2exp(factor,factor,1);
    /* Verify all pair bounds and algebraic identity exactly, including off-diagonal cases. */
    for(unsigned x=0;x<m;x++) for(unsigned y=0;y<m;y++){
        Pair *a=&tab[(size_t)x*m+y]; mpq_init(a->rem); mpq_init(a->eta);
        /* independent direct remainder: chi[x]chi[y] - chi0^2 - chi0*s*(x+y) */
        mpq_mul(a->rem,chi[x],chi[y]); mpq_mul(t,chi[0],chi[0]); mpq_sub(a->rem,a->rem,t);
        mpq_mul(t,chi[0],s); scale(t,t,x+y); mpq_sub(a->rem,a->rem,t);
        /* full four-term envelope */
        mpq_mul(t,s,s); scale(a->eta,t,(unsigned long)x*y);
        mpq_abs(t,chi[0]); mpq_abs(u,s);
        scale(v,u,y); mpq_add(v,v,t); mpq_mul(v,v,bound[x]); mpq_add(a->eta,a->eta,v);
        scale(v,u,x); mpq_add(v,v,t); mpq_mul(v,v,bound[y]); mpq_add(a->eta,a->eta,v);
        mpq_mul(v,bound[x],bound[y]); mpq_add(a->eta,a->eta,v);
        mpq_abs(t,a->rem); if(mpq_cmp(t,a->eta)>0) die("pair envelope violated");
    }
    /* Variance baseline and slope, with independent character for one coordinate. */
    char_exact(t,p.n,p.w,p.r); mpq_mul(mu,t,t);
    char_exact(t,p.n,1,p.e); mpq_mul(mu,mu,t);
    mpq_mul(t,mu,mu); mpq_sub(C,one,t); scale(C,C,p.b); mpq_div_2exp(C,C,2);
    mpq_mul(u,chi[0],chi[0]); mpq_mul(u,u,alpha); mpq_sub(u,u,t);
    scale(u,u,(unsigned long)p.b*(p.b-1)); mpq_div_2exp(u,u,2); mpq_add(C,C,u);
    mpq_mul(af,alpha,chi[0]); mpq_mul(af,af,s); mpq_div_2exp(af,af,1);
    unsigned *x=alloc(p.w,sizeof(*x)),*y=alloc(p.w,sizeof(*y));
    unsigned *ax=alloc(p.b,sizeof(*ax)),*ay=alloc(p.b,sizeof(*ay));
    unsigned char *seen=alloc(p.n,1);
    unsigned long nonzero=0;
    for(long k=0;k<nk;k++){
        read_support(y,p.w,p.n,seen); read_support(x,p.w,p.n,seen); ac(ax,x,p); ac(ay,y,p);
        mpq_set_ui(R,0,1); mpq_set_ui(E,0,1); unsigned long S=0;
        for(unsigned d=1;d<p.b;d++){
            if(ax[d]>=m || ay[d]>=m) die("autocorrelation range");
            Pair *a=&tab[(size_t)ax[d]*m+ay[d]]; unsigned wd=p.b-d;
            S+=(unsigned long)wd*(ax[d]+ay[d]);
            if(mpq_sgn(a->rem)){ scale(t,a->rem,wd); mpq_add(R,R,t); }
            if(mpq_sgn(a->eta)){ scale(t,a->eta,wd); mpq_add(E,E,t); }
        }
        mpq_mul(R,R,alpha); mpq_div_2exp(R,R,1); mpq_mul(E,E,factor);
        mpq_abs(absR,R); if(mpq_cmp(absR,E)>0) die("key envelope violated");
        if(mpq_sgn(E)) nonzero++;
        /* Compare exact rational remainder to a directed binary64 envelope, never to a rounded remainder. */
        mpq_set_d(q,upper(E)); if(mpq_cmp(absR,q)>0) die("rounded key envelope violated");
        if(mpq_cmp(absR,maxR)>0) mpq_set(maxR,absR);
        if(mpq_cmp(E,maxE)>0) mpq_set(maxE,E);
        scale(Vlin,af,S); mpq_add(Vlin,Vlin,C); mpq_add(Vex,Vlin,R);
        if(mpq_sgn(Vex)<=0) die("nonpositive variance");
        mpq_div(ratio,absR,Vex); if(mpq_cmp(ratio,maxRatio)>0) mpq_set(maxRatio,ratio);
    }
    if(fgetc(stdin)!=EOF) die("trailing input");
    printf("%s: n=%u w=%u r=%u e=%u B=%u\n",p.name,p.n,p.w,p.r,p.e,p.b);
    printf("chi_entries=%u pair_envelope_checks=%zu key_checks=%ld nonzero_envelopes=%lu violations=0\n",m,(size_t)m*m,nk,nonzero);
    printf("M2_argmax=%u M2_binary64_upper=%a (%.12g)\n",argmax,upper(M2),upper(M2));
    printf("max_abs_R_upper=%.12g max_eps_upper=%.12g max_relative_R_upper=%.12g\n",upper(maxR),upper(maxE),upper(maxRatio));
    printf("C=%.12g two_beta=%.12g\n",mpq_get_d(C),mpq_get_d(af));
    gmp_printf("M2_exact=%Qd\n",M2);
    for(unsigned c=0;c<m;c++){mpq_clear(chi[c]);mpq_clear(rho[c]);mpq_clear(bound[c]);}
    for(size_t i=0;i<(size_t)m*m;i++){mpq_clear(tab[i].rem);mpq_clear(tab[i].eta);}
    free(chi);free(rho);free(bound);free(tab);free(x);free(y);free(ax);free(ay);free(seen);
    mpq_clears(s,M2,t,u,v,q,af,bx,by,alpha,factor,R,E,absR,maxR,maxE,ratio,maxRatio,one,mu,C,Vlin,Vex,NULL);
    return 0;
}
