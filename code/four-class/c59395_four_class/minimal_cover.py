"""Check the three modified intervals. With --saved, only inspect saved logs."""
from fractions import Fraction as Q
from pathlib import Path
import argparse,sys,os,subprocess,hashlib,re
assert __debug__
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--saved',action='store_true')
args=parser.parse_args()
os.chdir(Path(__file__).resolve().parent)
c=Q('.59395')
through=0
tests=[('../c59395_low_interval/force95.json','102306-2370'),
       ('midforce395.json','102306-06f4'),
       ('high38.json','102259-5057')]
for name,job in tests:
    digest=hashlib.sha256(Path(name).read_bytes()).hexdigest()
    if args.saved:
        text=Path('job-20261212-'+job+'.log').read_text()
        assert text.rstrip().endswith('exit code 0')
    else:
        cmd=[sys.executable,'-u','../lib_sparse_elimination/sparse.py','minimal.py',name,'full']
        text=subprocess.check_output(cmd,text=True,env=dict(os.environ,OPENBLAS_NUM_THREADS='1'))
        print(text,flush=True)
    assert 'input '+name+' '+digest in text.splitlines()
    [ratio]=re.findall(r'^PASS MEGA9 c=(\S+) ',text,re.M)
    [(lo,hi)]=re.findall(r'^Interval (\S+) (\S+)$',text,re.M)
    r=Q(ratio)
    assert 0<r<=c
    change=lambda x:c*(Q(x)/r+r-c)
    left=max(0,change(lo))
    right=1-c*c if hi=='unbounded' else change(hi)
    print(name,digest,'ratio',r,'interval',lo,hi,'pullback',left,right,flush=True)
    assert left<=through<right
    through=right
assert through>=1-c*c
print('Saved log endpoints only' if args.saved else 'Fresh replays and endpoints','PASS',c)
