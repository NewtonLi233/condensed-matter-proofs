"""Regenerate the PRL figures and their numerical source tables.

Run from any directory with Python 3.10+ and Matplotlib. The counts come
from overlap.py in the data folder. No external files are needed.
"""
from __future__ import annotations
from pathlib import Path
from itertools import combinations
import csv,math,sys
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
from matplotlib.ticker import NullLocator
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'data'))
from overlap import GROUPS,action,plus,hexagon,hex_counts,overlap_lists
PAPER=ROOT/'paper'
FIG=PAPER/'figures'
DATA=ROOT/'data'
for folder in (FIG,DATA):folder.mkdir(exist_ok=True,parents=True)
mpl.rcParams.update({
    'font.family':'sans-serif','font.sans-serif':['Arial','Helvetica','DejaVu Sans','sans-serif'],
    'svg.fonttype':'none','svg.hashsalt':'lel-energy','pdf.fonttype':42,'ps.fonttype':42,
    'font.size':8,'axes.labelsize':8.5,'xtick.labelsize':7.5,'ytick.labelsize':7.5,
    'axes.spines.right':False,'axes.spines.top':False,'axes.linewidth':0.7,
    'axes.edgecolor':'#223646','xtick.color':'#223646','ytick.color':'#223646',
    'axes.labelcolor':'#182D3E','text.color':'#182D3E',
    'xtick.major.size':2.5,'ytick.major.size':2.5,'xtick.major.width':0.65,
    'ytick.major.width':0.65,'xtick.major.pad':2.2,'ytick.major.pad':2.2,
    'legend.frameon':False,'legend.fontsize':7.5,'mathtext.fontset':'dejavusans',
    'lines.solid_capstyle':'round','axes.unicode_minus':True,
})
DARK='#132E44'; TEAL='#006E77'; RUST='#C14B1C'; INK='#233A4B'
GRID='#C5D0D6'; GREY='#758795'; PALE='#8EBDC1'
WIDTH=86
MM=25.4

def save(fig,stem):
    fig.canvas.draw()
    rects=[a.get_window_extent().transformed(fig.dpi_scale_trans.inverted()).bounds for a in fig.axes]
    assert len(rects) in (2,3)
    for a,b in zip(rects,rects[1:]):
        assert max(abs(a[i]-b[i])*72 for i in [1,2,3])<1.5
        assert a[0]+a[2]<b[0]
    fig.savefig(FIG/(stem+'.pdf'),metadata={'Creator':'Matplotlib','CreationDate':None,'ModDate':None})
    fig.savefig(FIG/(stem+'.svg'),metadata={'Date':None})
    fig.savefig(FIG/(stem+'.png'),dpi=600,facecolor='white')
    plt.close(fig)

def label(ax,s,dx,dy):
    ax.annotate(s,(0,1),xycoords='axes fraction',xytext=(dx,dy),textcoords='offset points',
                va='bottom',ha='left',weight='bold',fontsize=9.5,color=DARK,clip_on=False)

def xy(p):
    x,y=p
    return (x+y/2,y*math.sqrt(3)/2)

def line(ax,p,q,c,width,z):
    u,v=xy(p); x,y=xy(q)
    ax.plot([u,x],[v,y],lw=width,color=c,zorder=z)

def group_maps(A,B,g):
    return [h for h in GROUPS[g] if {action(h,p) for p in A}==B]

def geometry():
    fig,axes=plt.subplots(1,2,figsize=(WIDTH/MM,39.6/MM))
    fig.subplots_adjust(left=.023,right=.977,top=.855,bottom=.017,wspace=.14)
    cases=[(hexagon(2),((0,0),(-1,1)),(1,0),'Hexagon',2.37),
           (hexagon(1)-{(0,0)},((-1,0),(0,-1)),(1,1),'Six-site ring',1.24)]
    rows=[]
    for j,(ax,(P,A,v,heading,L)) in enumerate(zip(axes,cases)):
        K=set(overlap_lists(P)[v])
        B=tuple(plus(p,v) for p in A)
        assert set(B)<=P and set(A)<=K
        assert len(K)==(14,2)[j]
        if j==0:
            assert not group_maps(A,set(B),'D6')
        else:
            assert all(group_maps({p},{q},'C3') for p,q in zip(A,B))
            assert not group_maps(A,set(B),'C3') and group_maps(A,set(B),'C6')
        ax.set_xlim(-L,L)
        ax.set_ylim(-L*.87,L*.87)
        ax.set_aspect('equal',adjustable='box')
        ax.set_axis_off()
        label(ax,chr(97+j),0,2.5)
        ax.annotate(heading,(.52,1),xycoords='axes fraction',xytext=(0,2.5),
                    textcoords='offset points',ha='center',va='bottom',fontsize=8.3)
        for p,q in combinations(sorted(P),2):
            u,w=(q[0]-p[0],q[1]-p[1])
            if u*u+u*w+w*w==1:line(ax,p,q,GRID,.65,1)
        if j==1:
            ax.plot(0,0,marker='+',ms=6,markeredgewidth=.85,color=GREY,zorder=2)
        for p in sorted(P):
            u,w=xy(p)
            rows.append((chr(97+j),p[0],p[1],int(p in K),int(p in A),int(p in B),v[0],v[1]))
            ax.plot(u,w,marker='o',lw=0,ms=4.6 if j==0 else 6.2,
                    markerfacecolor=PALE if p in K else 'white',
                    markeredgecolor=TEAL if p in K else GREY,markeredgewidth=.85,zorder=3)
        for bond,c,marker in [(A,TEAL,'o'),(B,RUST,'s')]:
            line(ax,*bond,c,2.75,4)
            for p in bond:
                ax.plot(*xy(p),marker=marker,ms=(6.6 if j==0 else 8.1),markeredgecolor='white',
                        markeredgewidth=.56,markerfacecolor=c,lw=0,zorder=6)
        for p,q in zip(A,B):
            ax.add_patch(FancyArrowPatch(xy(p),xy(q),arrowstyle='-|>',mutation_scale=8.3,
                linewidth=.95,color=DARK,shrinkA=4.6,shrinkB=4.6,zorder=5))
    with (DATA/'geometry.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f); w.writerow(('panel','x','y','eligible_start','source','target','dx','dy'));w.writerows(rows)
    save(fig,'geometry')

def scaling():
    radius=list(range(1,9))
    rows=[]
    for r in range(0,11):
        z=3*r*(r+1)+1;m=3*r*r+r
        nc,dc=hex_counts(r,'C6');nd,dd=hex_counts(r,'D6')
        rows.append((r,z,m,nc,dc,nd,dd,dc/nc,dd/nd,3/2**(2*r+1),int(r in radius)))
    assert rows[1][5:7]==(26,3) and rows[2][5:7]==(45336,3504)
    assert rows[3][5:7]==(11454601920,246106624)
    with (DATA/'hex_counts.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f);w.writerow(('r','z','m','n_C6','d_C6','n_D6','d_D6','d_over_n_C6',
                'd_over_n_D6','leading_fraction','in_scaling_plot'));w.writerows(rows)
    z=[rows[i][1] for i in radius]
    d=[rows[i][6] for i in radius]
    assert min(d)>0 and all(0<rows[i][8]<1 for i in radius)
    fig,(a,b)=plt.subplots(1,2,figsize=(WIDTH/MM,46.4/MM))
    fig.subplots_adjust(left=.139,right=.976,bottom=.23,top=.84,wspace=.49)
    label(a,'a',-24,7);label(b,'b',-24,7)
    for ax,txt in ((a,'Dimension'),(b,'Fraction')):
        ax.annotate(txt,(.51,1),xycoords='axes fraction',xytext=(0,7),
                    textcoords='offset points',ha='center',va='bottom',fontsize=8.3)
        ax.tick_params(direction='out')
    a.plot(z,[math.log2(t) for t in d],marker='o',ms=3.9,lw=1.15,color=TEAL)
    a.set(xlim=(-3,226),ylim=(-7,210),xticks=[0,100,200],yticks=[0,50,100,150,200])
    a.set_xlabel('Sites, $z$',labelpad=1.8)
    a.set_ylabel(r'$\log_2 d$',labelpad=2)
    b.set_yscale('log')
    b.plot(radius,[rows[i][9] for i in radius],ls=(0,(3,2)),lw=1.15,color=RUST,zorder=2)
    b.plot(radius,[rows[i][8] for i in radius],marker='o',ls='none',ms=4.1,
           markeredgewidth=.44,markeredgecolor='white',color=TEAL,zorder=3)
    b.set(xlim=(.65,8.35),ylim=(1.3e-5,.73),xticks=[1,3,5,7],yticks=[1e-1,1e-2,1e-3,1e-4])
    b.tick_params(axis='y',labelsize=8.2)
    b.yaxis.set_minor_locator(NullLocator())
    b.set_xlabel('Radius, $r$',labelpad=1.8)
    b.set_ylabel('$d/n$',labelpad=2)
    save(fig,'scaling')

def families():
    from fractions import Fraction
    fig,axs=plt.subplots(1,3,figsize=(178/MM,53.5/MM))
    fig.subplots_adjust(left=.012,right=.973,bottom=.197,top=.864,wspace=.23)
    core=hexagon(3)
    U=hexagon(1)-{(0,0)}
    examples=[]
    for ax,(radius,letter,title,col,marker) in zip(axs[:2],[
        (4,'a','Connected arms',TEAL,'o'),(5,'b','Separated shells',RUST,'s')]):
        add={(radius*x,radius*y) for x,y in U}
        region=core|add
        assert len(region)==43 and len(core)==37
        assert all(any(plus(p,q) in core for q in U)==(radius==4) for p in add)
        for p,q in combinations(sorted(region),2):
            if (q[0]-p[0],q[1]-p[1]) in U:
                extra=p in add or q in add
                line(ax,p,q,col if extra else GRID,1.25 if extra else .65,1)
        for p in sorted(region):
            extra=p in add
            examples.append((letter,*p,int(extra)))
            ax.plot(*xy(p),lw=0,marker=marker if extra else 'o',ms=5.4 if extra else 3.6,
                    markerfacecolor=col if extra else '#51697A',markeredgecolor='white',
                    markeredgewidth=.35,zorder=4)
        ax.set_axis_off()
        ax.set_xlim(-6.34,6.34)
        # Preserve equal lattice distances without changing the measured axes box.
        w,h=ax.get_position().width*178,ax.get_position().height*53.5
        ax.set_ylim(-6.34*h/w,6.34*h/w)
        label(ax,letter,0,5)
        ax.annotate(title,(.50,1),xycoords='axes fraction',xytext=(0,5),
                    textcoords='offset points',ha='center',va='bottom',fontsize=8.5)
    with (DATA/'families_sites.csv').open('w',newline='',encoding='utf8') as f:
        writer=csv.writer(f);writer.writerow(('panel','x','y','outside_core'));writer.writerows(examples)
    a=axs[2]
    label(a,'c',0,5)
    a.annotate('Growth exponent',(.50,1),xycoords='axes fraction',xytext=(0,5),
               textcoords='offset points',ha='center',va='bottom',fontsize=8.5)
    p=[Fraction(i,120) for i in range(121)]
    rho=[(1+2*x)/3 for x in p]
    with (DATA/'families_limits.csv').open('w',newline='',encoding='utf8') as f:
        writer=csv.writer(f);writer.writerow(('p','rho_connected','rho_dilute'))
        writer.writerows(zip(p,rho,p))
    a.plot(list(map(float,p)),list(map(float,rho)),color=TEAL,lw=1.65)
    a.plot(list(map(float,p)),list(map(float,p)),color=RUST,lw=1.45,ls=(0,(4,2)))
    a.set(xlim=(0,1.025),ylim=(0,1.04),xticks=[0,.25,.5,.75,1],yticks=[0,1/3,2/3,1])
    a.set_xticklabels(['0','0.25','0.5','0.75','1'])
    a.set_yticklabels(['0','1/3','2/3','1'])
    a.set_xlabel('Core fraction, $p$',labelpad=1.8)
    a.set_ylabel(r'Bits per site, $\rho$',labelpad=1.8)
    a.text(.055,.735,'Connected',fontsize=8.2,color=TEAL,weight='bold')
    a.text(.54,.245,'Separated',fontsize=8.2,color=RUST,weight='bold')
    save(fig,'families')

if __name__=='__main__':
    geometry()
    scaling()
    families()
