/* Jacobian-vector columns in (r,s,h,active x,active y) at alternating banks.
   The inactive bank is exactly zero here. Keep the full periodic grid. */
#include "paired_step.c"
#ifdef _WIN32
__declspec(dllexport)
#endif
int tangent(int n,int ticks,int m,double *state,double *scratch,double *cols,double *tmp,double *margin){
    const double c=16./11.,tau=0x1p-20;
    if(ticks%2)return 0;
    for(int t=0;t<ticks;t++){
        const double *a=t%2?scratch:state;
        double *next=t%2?state:scratch;
        const double *r=a,*s=a+n,*h=a+2*n,*x=a+(t%2?5:3)*n,*y=x+n;
        for(int j=0;j<n;j++){
            int l=j?j-1:n-1,k=j+1==n?0:j+1;
            double f=h[j],u=1.2*r[j]-tau,v=1.2*s[j]-tau,b=h[l]+h[k],den=1+f*f;
            if(!(r[j]>.01&&s[j]>.01&&f>=0&&fabs(x[j])<1.19&&fabs(y[j])<1.19))return 0;
            double da=c+50*v*den+40*v*f, db=c+152*(1.2*r[l]-tau)*(1.2*r[k]-tau);
            double rn=10*s[j]*den/da,sn=40*r[l]*r[k]/db;
            double p=t%2?0:x[j]*x[j]+y[j]*y[j],dh=c+b+32*u*u;
            double raw=(b+16*r[j]*r[j]*p)/dh;
            if(fabs(raw-tau)<*margin)*margin=fabs(raw-tau);
            if((j<3||j>=n-3)&&(f!=0||x[j]!=0||y[j]!=0))return 0;
            next[j]=rn; next[n+j]=sn; next[2*n+j]=raw>tau?raw-tau:0;
            double X=t%2?((1-f*f)*x[j]+2*f*y[j])/den:(3*x[l]-4*y[k])/5;
            double Y=t%2?((1-f*f)*y[j]-2*f*x[j])/den:(4*x[l]+3*y[k])/5;
            int bank=(t%2?3:5)*n;
            next[bank+j]=X;next[bank+n+j]=Y;
            next[(8*n-bank)+j]=0;next[(9*n-bank)+j]=0;
            double ds=(10*den-rn*(60*den+48*f))/da;
            double df=(20*s[j]*f-rn*v*(100*f+40))/da;
            double dl=(40*r[k]-sn*182.4*(1.2*r[k]-tau))/db;
            double dr=(40*r[l]-sn*182.4*(1.2*r[l]-tau))/db;
            double *restrict dst=(t%2?cols:tmp)+j*5*m;
            const double *z=(t%2?tmp:cols),*L=z+l*5*m,*R=z+k*5*m,*Z=z+j*5*m;
            for(int i=0;i<m;i++){
                dst[i]=ds*Z[m+i]+df*Z[2*m+i];
                dst[m+i]=dl*L[i]+dr*R[i];
                dst[2*m+i]=raw>tau?((1-raw)*(L[2*m+i]+R[2*m+i])+(32*r[j]*p-76.8*u*raw)*Z[i]+(t%2?0:32*r[j]*r[j]*(x[j]*Z[3*m+i]+y[j]*Z[4*m+i])))/dh:0;
                dst[3*m+i]=t%2?((1-f*f)*Z[3*m+i]+2*f*Z[4*m+i]+2*Y*Z[2*m+i])/den:(3*L[3*m+i]-4*R[4*m+i])/5;
                dst[4*m+i]=t%2?((1-f*f)*Z[4*m+i]-2*f*Z[3*m+i]-2*X*Z[2*m+i])/den:(4*L[3*m+i]+3*R[4*m+i])/5;
            }
        }
    }
    return *margin>0;
}
