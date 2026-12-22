"""An independent positive dependency trace through exported expressions.
This checks the presence of paths. The kernel replays establish validity.
"""
import sys,json
from pathlib import Path
from array import array
from inspect_stream import digest,require
def trace(path):
    pin=json.loads(Path('audit/FullPeriod-export.json').read_text())
    require(digest(path)==pin['sha256'],'wrong stream')
    # Follow expression edges and previously declared constants. This deliberately
    # uses only backward references, sufficient for every positive path below.
    watched=['Universal.'+n for n in
      ('universal_period','boundary_and_reversal','universal_exclusion','universal_attainment',
       'localLower','localWitness','upper','lower','Bridge.joint','Bridge.Pair.linkRel',
       'Bridge.Test.signed','Bridge.Rel.uniform','actual_periods_of_formula','Prices.allPeriods',
       'two','three','tie_positive','eventual_attainment','lock_divisor','LocalLower','LocalWitness',
       'prediction','residual','mainTerm','period','cost','realized','Prices.ok')]
    watched+=['Boundary.Board.'+n for n in
      ('supply','Full.graphGap','Partial.pin4','Partial.pin5','Shift.squarefree','Cage.noSix',
       'Full.high','Cap.high','lastFailure','StrictPair','Fails','count','Valid','Under','Full','Cap')]
    require(len(watched)<64,'expand bit field')
    bits={x:1<<i for i,x in enumerate(watched)}
    ns={0:''}
    masks=array('Q')
    lookup={}
    result={}
    def reach(a):
        return [x for x in watched if a & bits[x]]
    for raw in open(path,'rb'):
        z=json.loads(raw)
        if 'in' in z:
            k=z['in'];o=z.get('str',z.get('num'))
            x=ns[o['pre']]
            ns[k]=(x+'.' if x else '')+str(o.get('str',o.get('i')))
        elif 'ie' in z:
            require(z['ie']==len(masks),'expression order')
            if 'const' in z:
                n=z['const']['name']
                v=bits.get(ns[n],0)|lookup.get(n,0)
            elif 'app' in z:
                a=z['app'];v=masks[a['arg']]|masks[a['fn']]
            elif 'lam' in z or 'forallE' in z or 'letE' in z:
                a=z.get('lam',z.get('forallE',z.get('letE')))
                v=masks[a['body']]|masks[a['type']]
                if 'value' in a:v|=masks[a['value']]
            elif 'proj' in z:v=masks[z['proj']['struct']]
            else:v=0
            masks.append(v)
        elif any(a in z for a in ('thm','def','opaque')):
            a=z.get('thm',z.get('def',z.get('opaque')))
            key=a['name']
            lookup[key]=masks[a['value']]
            if ns[key] in bits:
                result[ns[key]]=dict(type=reach(masks[a['type']]),value=reach(masks[a['value']]))
    def check(root,required,where='value'):
        miss=set(required)-set(result[root][where])
        require(not miss,f'Missing path from {root} to {miss}')
    U='Universal.';B='Boundary.Board.'
    check(U+'universal_period',[U+x for x in ('universal_exclusion','universal_attainment','Bridge.joint',
       'localLower','localWitness','upper','lower','two','three','Prices.allPeriods','lock_divisor',
       'Bridge.Pair.linkRel','Bridge.Test.signed','Bridge.Rel.uniform','actual_periods_of_formula',
       'tie_positive','eventual_attainment')]+[B+x for x in ('Cage.noSix','supply','Partial.pin4',
       'Partial.pin5','Full.graphGap','Shift.squarefree','Full.high','Cap.high')])
    check(U+'universal_period',[U+'prediction',U+'residual',B+'StrictPair',B+'lastFailure',
        B+'Valid',B+'Under',B+'Cap',B+'Full',B+'count',B+'Fails',U+'mainTerm',U+'cost',U+'Prices.ok'],'type')
    check(U+'universal_attainment',[U+'localWitness',B+'supply'])
    check(U+'universal_exclusion',[U+'localLower',U+'tie_positive'])
    for x in ('universal_period','universal_exclusion','universal_attainment'):
        require(not ({U+'LocalLower',U+'LocalWitness'}&set(result[U+x]['type'])),'unexpected hypothesis')
    print(json.dumps(dict(sha256=pin['sha256'],expressions=len(masks),
        note='Positive paths via expression edges and earlier declaration bodies. Not a general axiom auditor.',
        watched=watched,paths=result),indent=2,sort_keys=True))
if __name__=='__main__':trace(sys.argv[1])
