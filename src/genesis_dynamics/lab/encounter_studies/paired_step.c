/* Fused binary64 version of gap_recoil.step on periodic arrays.
   No extrapolation, damping, or support truncation. */
#include <math.h>
#ifdef _WIN32
__declspec(dllexport)
#endif
int march(int n, int ticks, double *state, double *scratch) {
    const double c=16./11.,tau=0x1p-20;
    if (ticks%2) return 0;
    for(int t=0;t<ticks;++t) {
        double *restrict out=(t%2)?state:scratch;
        const double *in=(t%2)?scratch:state;
        const double *r=in,*s=in+n,*h=in+2*n,*x=in+3*n,*y=in+4*n,*p=in+5*n,*q=in+6*n;
        for(int j=0;j<n;++j) {
            int l=j?j-1:n-1, k=j+1==n?0:j+1;
            const double f=h[j],u=1.2*r[j]-tau,v=1.2*s[j]-tau;
            const double b=h[l]+h[k], den=1+f*f;
            if(!(r[j]>.01 && s[j]>.01 && f>=0 && fabs(x[j])<1.19 && fabs(y[j])<1.19 && fabs(p[j])<1.19 && fabs(q[j])<1.19))return 0;
            out[j]=10*s[j]*den/(c+50*v*den+40*v*f);
            out[n+j]=40*r[l]*r[k]/(c+152*(1.2*r[l]-tau)*(1.2*r[k]-tau));
            double a=(b+16*r[j]*r[j]*(x[j]*x[j]+y[j]*y[j]))/(c+b+32*u*u)-tau;
            out[2*n+j]=a>0?a:0;
            out[3*n+j]=((1-f*f)*p[j]+2*f*q[j])/den;
            out[4*n+j]=((1-f*f)*q[j]-2*f*p[j])/den;
            out[5*n+j]=(3*x[l]-4*y[k])/5;
            out[6*n+j]=(4*x[l]+3*y[k])/5;
        }
    }
    return 1;
}
