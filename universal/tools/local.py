"""Local build and replay for the universal period. No dependency downloads."""
from pathlib import Path as P
import os,sys,json,subprocess as sp,argparse,tempfile,hashlib,shutil,re
from inspect_stream import require,digest,COMMIT,VERSION
ROOT=P(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ["GIT_OPTIONAL_LOCKS"]="0"
if not __debug__ or sys.version_info<(3,11):raise SystemExit('Use normal Python 3.11 or later')
def read(path):return json.loads(P(path).read_text())
def out(*args):return sp.check_output(args,text=True).strip()
def run(*args,**kwargs):sp.run(args,check=True,**kwargs)
def manifest(dir):
    return {x['name']:(x['url'],x['rev']) for x in read(dir/'lake-manifest.json')['packages']}
def verify_cache(path,stage=None):
    path=P(path).expanduser().resolve(strict=True)
    config=manifest(ROOT)
    require((path/'lean-toolchain').read_text().strip()==P('lean-toolchain').read_text().strip(),'Wrong cache Lean version')
    if manifest(path)==config:
        repos={n:path/'.lake/packages'/n for n in config}
    else:
        # Mathlib itself can be the cache checkout if all dependency commits match.
        repos={n:(path if n=='mathlib' else path/'.lake/packages'/n) for n in config}
    for n,(_,sha) in config.items():
        require(out('git','-C',repos[n],'rev-parse','HEAD')==sha,'Unmatched '+n)
        require(not out('git','-C',repos[n],'status','--porcelain','--untracked-files=no'),'Edited tracked dependency '+n)
    libs={k:v/'.lake/build/lib/lean' for k,v in repos.items()}
    imports={i for d in ('proof','upstream/proof') for f in P(d).glob('*.lean')
             for i in re.findall(r'^(?:public )?import (Mathlib\.[.\w]+)',f.read_text(),re.M)}
    bad=[i for i in sorted(imports) if not (libs['mathlib']/(i.replace('.','/')+'.olean')).is_file()]
    supplemental=[]
    if stage is not None and bad==['Mathlib.Algebra.Field.ZMod']:
        root=repos['mathlib']
        part=P('Mathlib/Algebra/Field/ZMod')
        build=stage/'extra'
        (build/part.parent).mkdir(exist_ok=True,parents=True)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(libs[n]) for n in reversed(config)))
        run('lean','-R',root,'-o',(build/part).with_suffix('.olean'),(root/part).with_suffix('.lean'),env=env)
        supplemental=[str(build)]
        bad=[]
        print('Built the missing field instance in the fresh build directory.')
    require(not bad,'Missing compiled imports in selected cache '+str(bad))
    print('PASS',len(config),'commit pins and',len(imports),'direct Mathlib imports. Compiled dependency objects are reused.')
    return supplemental+[str(libs[n]) for n in reversed(config)]
def check_programs():
    version=out('lean','--version')
    require(VERSION in version and COMMIT in version,'Wrong Lean release')
    pins=read('tools/pins.json')['binaries']
    for cmd,sha in pins.items():require(digest(shutil.which(cmd))==sha,'Binary mismatch '+cmd)
    print('PASS',version,'and all six checker binary digests')
    print('Exporter SHA256',digest(shutil.which('leanexport')))
def fingerprints():
    for src in ('base','two'):run('sha256sum','-c','--quiet',src+'.sha256',cwd='upstream')
    for f in [*P('proof').glob('*.lean'),*P('upstream/proof').glob('*.lean'),P('tools/Contract.lean')]:
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',f.read_text()),'Forbidden token in '+str(f))
    if P('SHA256SUMS').exists():run('sha256sum','-c','--quiet','SHA256SUMS')
def build(cache,stage):
    deps=verify_cache(cache,stage)
    src=stage/'source'
    mods=out(sys.executable,'-B','tools/prepare.py',src).split()
    objects=stage/'objects';objects.mkdir()
    os.environ['LEAN_PATH']=os.pathsep.join([str(objects)]+deps)
    os.environ['LEAN_NUM_THREADS']='3'
    for i,m in enumerate(mods,1):
        print(f'[{i}/{len(mods)}]',m,flush=True)
        with (stage/(m+'.log')).open('xb') as f:
            p=sp.run(['lean','-R',src,'-o',objects/(m+'.olean'),src/(m+'.lean')],stdout=f,stderr=sp.STDOUT)
        if p.returncode:raise SystemExit((stage/(m+'.log')).read_text()[-3600:])
    require(mods==P('audit/build-order.txt').read_text().split(),'Unexpected module order')
    actual=''.join(digest(objects/(m+'.olean'))+'  '+m+'.olean\n' for m in mods)
    (stage/'objects.sha256').write_text(actual)
    print('All object digests match.' if actual==P('audit/objects.sha256').read_text() else
       'Local object digests differ. The export comparison remains decisive.')
    check=out('lean','tools/Contract.lean')
    require(check==P('audit/contract.txt').read_text().strip(),'Statement cross-check differs')
    print('PASS alternative statement, d=4 and 5 shifts and the weak-cutoff test.')
    print('PASS all',len(mods),'project modules built from source.')
def main():
    a=argparse.ArgumentParser()
    a.add_argument('mode',choices=['check','build','compare','source','replay','attack','trace'])
    a.add_argument('--cache',type=P)
    a.add_argument('--only',choices=['FullPeriod','GraphInputs'],help='GraphInputs available only in check and source modes')
    args=a.parse_args()
    fingerprints()
    keys=[args.only] if args.only else (['GraphInputs','FullPeriod'] if args.mode=='check' else ['FullPeriod'])
    if args.only=='GraphInputs' and args.mode in ('replay','trace','attack'):
        raise SystemExit('GraphInputs is contained in the FullPeriod stream. Use --only GraphInputs with source to isolate it.')
    if args.mode=='check':
        for key in keys:
            roots=P('tools/'+key+'.roots').read_text().split()
            record=read('audit/'+key+'-export.json')
            require(sorted(record['roots'])==sorted(roots),'Incorrect roots '+key)
            require(set(record['axioms'])=={'Quot.sound','Classical.choice','propext'},'Dependencies '+key)
            pins=read('tools/pins.json')['binaries']
            rr=read('audit/'+key+'-valid.json')
            require(rr['sha256']==record['sha256'],'Stream differs '+key)
            require(len(rr['runs'])==6 and all(r['status']==0 for r in rr['runs']) and
              {r['command'][0]:r['binary_sha256'] for r in rr['runs']}==pins,'Invalid run '+key)
            b=read('audit/'+key+'-negative.json')
            require(len(b['runs'])==4 and b['target']==roots[0] and
                    {r['name'] for r in b['runs']}=={'leanchecker','leanchecker-paranoid','con-leche','con-ron'} and
                    all(r['status']==1 and 'type mismatch' in r['diagnostic'] and b['target'] in r['diagnostic']
                        for r in b['runs']),'Negative control '+key)
            print('PASS saved receipts',key,len(roots),'roots')
        if 'FullPeriod' in keys:
            ids=set()
            for th in ('universal_exclusion','universal_attainment','localLower','localWitness'):
                t=read('audit/'+th+'-attack.json')
                require(t['original']==record['sha256'] and t['target']=='Universal.'+th and
                    t['name']=='con-ron' and t['binary_sha256']==pins[t['name']] and
                    t['status']==1 and 'type mismatch' in t['diagnostic'] and
                    t['target'] in t['diagnostic'],'Bad mutation receipt '+th)
                ids.add(t['sha256'])
            require(len(ids)==4 and record['sha256'] not in ids,'Duplicated mutation')
            walk=read('audit/dependency-trace.json')
            require(walk['sha256']==record['sha256'],'Trace pin')
            chain=walk['paths']['Universal.universal_period']['value']
            require(all('Universal.'+n in chain for n in ['localLower','localWitness','universal_attainment','universal_exclusion']),'Missing proof paths')
            print('PASS four targeted attacks and saved dependency paths')
        for test in ('attack','direct','motifs','raw_extra','graphs'):
            s=sp.check_output([sys.executable,'-B','tests/'+test+'.py'],text=True)
            print(s,end='')
            require(s==P('audit/'+test+'.txt').read_text(),'Unexpected result '+test)
        print('Finite checks and saved records only. No checker was run.')
        return
    check_programs()
    P('out').mkdir(exist_ok=True)
    stage=P(tempfile.mkdtemp(dir='out',prefix='period-')).resolve()
    print('New working directory',stage,flush=True)
    if args.mode in ('attack','trace'):
        import lzma
        src=stage/'FullPeriod.ndjson'
        with lzma.open('exports/FullPeriod.ndjson.xz','rb') as x, src.open('xb') as y:shutil.copyfileobj(x,y)
        with (stage/'trace.json').open('xb') as f:run(sys.executable,'-B','tools/trace.py',src,stdout=f)
        require(read(stage/'trace.json')==read('audit/dependency-trace.json'),'Dependency trace changed')
        print('PASS recovered the selected proof paths in the complete export')
        if args.mode=='attack':
            run(sys.executable,'-uB','tools/attack_proofs.py',src,stage)
            for th in ('universal_exclusion','universal_attainment','localLower','localWitness'):
                clean=lambda s:{k:v for k,v in s.items() if k!='diagnostic'}
                require(clean(read(stage/(th+'-attack.json')))==clean(read('audit/'+th+'-attack.json')),'Different mutation')
        return
    if args.mode!='replay':
        if not args.cache:raise SystemExit('Specify --cache /path/to/matching/checkout')
        build(args.cache,stage)
        if args.mode=='build':return
    for key in keys:
        extra={'replay':['--reuse'],'compare':['--compare'],'source':[]}[args.mode]
        run(sys.executable,'-uB','tools/certify.py',key,stage,*extra)
    fingerprints()
    print('PASS',args.mode,keys)
if __name__=='__main__':main()
