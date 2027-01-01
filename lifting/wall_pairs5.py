"""One- and two-position tests after Hankel lift, using integral NumPy arrays.

Build input with stream_wall5.rs and lift_wall5.rs. Use --validate for
an additional independent Python big-integer convolution check.
"""
from argparse import ArgumentParser
from pathlib import Path
import numpy as np
from stream_wall5 import validate
from witness5 import word


def setup(s,L,M,k,path,extra):
    mod=5**k
    data=np.fromfile(path,dtype='<u4').astype(np.int64)
    n=L+1
    assert len(data)==2*n+1 and data[-1]==1 and data.max()<mod
    # Largest dot product is at most 3(mod-1)M. Each other product
    # involves at most two residues or two column counts.
    assert max(3*mod*M,2*mod*mod,2*M*M)<2**63
    w=np.asarray(word(s,2*M),dtype=np.int64)
    g,f=data[:n],data[n:]
    if extra:
        validate(w.tolist(),g.tolist(),f.tolist(),mod)
    V=np.zeros((M-n,M),dtype=np.int64)
    V[0,:n+1]=f
    for i in range(1,M-n):
        V[i,1:]=V[i-1,:-1]
        V[i,:n]=(V[i,:n]-(np.dot(w[n:n+M],V[i-1])%mod)*g)%mod
    dual=np.zeros(M,dtype=np.int64)
    dual[:n]=(g[0]*f[1:]-f[0]*np.r_[g[1:],0])%5
    return V,dual


def group(rows,mod):
    # Treat the whole vector as a key. No modular hash collisions.
    a=(rows.T%mod).astype('u1' if mod<256 else '<u2' if mod<65536 else '<u4')
    a=np.ascontiguousarray(a)
    raw=a.view(np.dtype((np.void,a.dtype.itemsize*a.shape[1]))).ravel()
    q,ids=np.unique(raw,return_inverse=True)
    return len(q),ids


def pairs(V,dual,k):
    m=5**k
    M=len(dual)
    U=V.copy()
    val=np.zeros(M,dtype='i')
    for a in range(1,k+1):
        ok=np.all(U%5==0,axis=0)
        if not ok.any():
            break
        val[ok]+=1
        U[:,ok]//=5
    lead=np.argmax(U%5!=0,axis=0)
    u=U[lead,np.arange(M)]
    u[val==k]=1
    inv=np.array([0,1,3,2,4])[u%5]
    precision=1
    while precision<k:
        inv=inv*((2-u*inv)%m)%m
        precision*=2
    assert np.all(u*inv%m==1)
    U=U*inv%m
    label=dual*inv%5
    single={}
    total=np.zeros(k+1,dtype=np.int64)
    details={}
    print('column valuations',np.bincount(val))
    for j in range(1,k+1):
        z=np.where((val>=j)&(dual!=0))[0]+1
        single[j]=len(z)
        if len(z):
            print('  singleton positions at',j,len(z),z[:15])
    for prec in range(1,k+1):
        size,ids=group(U,5**prec)
        lower=np.zeros(size,dtype=np.int64)
        for a in range(min(k-prec,int(val.max()))+1):
            select=val==a
            eq=ids[select]
            lbl=label[select]
            count=np.bincount(eq,minlength=size)
            j=prec+a
            if not single[j]:
                same=count@count
                for t in range(5):
                    e=np.bincount(eq[lbl==t],minlength=size)
                    same-=e@e
                assert same%2==0
                unequal=lower[eq[lbl!=0]].sum()
                total[j]+=same//2+unequal
                if same or unequal:
                    details[j,a]=(int(same//2),int(unequal))
            lower+=count
    for j in range(1,k+1):
        if not single[j]:
            print('  unordered pairs at',j,total[j],
                  {a:v for (b,a),v in details.items() if b==j})
    return single,total


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('s',type=int)
    cli.add_argument('L',type=int)
    cli.add_argument('M',type=int)
    cli.add_argument('k',type=int)
    cli.add_argument('file',type=Path)
    cli.add_argument('--validate',action='store_true')
    args=cli.parse_args()
    print('shift',args.s,'degree',args.L,'width',args.M,'precision',args.k)
    mat,ev=setup(args.s,args.L,args.M,args.k,args.file,args.validate)
    pairs(mat,ev,args.k)
