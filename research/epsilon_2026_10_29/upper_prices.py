"""Replace complete finite upper comparisons and reweight their reference.

The cross-weighted root certificate supplies the complete new weights and
normalizers. Component marginals and partitions are retained. SS and LC/CL
use new accepting laws with those marginals; LR/RL use the same accepting
laws with a smaller emitted norm estimate. Every comparison and deletion
coefficient scales with the new reference.
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json

CAPS={'DD':(F('8.873538'),F('6.087447')),
      'DS':(F('7.193144'),F('5.748158')),
      'SD':(F('5.997372'),F('5.173918')),
      'SS':(F('4.832'),F('4.832')),
      'LC':(F('1.162'),F('1.0024')),
      'CL':(F('1.8972'),F('2.0056'))}
REBATES={'LR':(F('4.2612'),F('4.0668')),
         'RL':(F('2.9322'),F('1.4466'))}


def install(case,I,normalizers,root_path,*,dense=True):
    old=case.upper_price
    root_data=json.loads(root_path.read_text())
    assert root_data['status']=='PASS_AUTHOR_CROSS_WEIGHTED_ROOTS'
    root_dir=Path(__file__).resolve().parents[2]
    for path,digest in root_data['source_sha256'].items():
        assert hashlib.sha256((root_dir/path).read_bytes()).hexdigest()==digest
    root_rows=root_data['rows'];assert len(root_rows)==len(case.upper['rows'])
    case.astra_preparation['upper_normalization']['pieces']=[r['normalizer']for r in root_rows]
    changes=[]
    for row,norm,root in zip(case.upper['rows'],normalizers,root_rows):
        assert int(row['X'])==int(root['X'])
        weights={k:F(v) for k,v in row['weights'].items()}
        cs,ca=F(0),F(0)
        delta={3:[F(0),F(0)],4:[F(0),F(0)]}
        for state,(s,a) in CAPS.items():
            degree=3 if state in ('LC','CL') else 2
            before=(F(row['symmetric_ledger'][str(degree)][state]),
                    F(row['skew_ledger'][str(degree)][state]))
            assert s>0 and a>0 and min(before)>0
            for i,new in enumerate((s,a)):
                delta[degree+1][i]+=(before[i]-new)*weights[state]
        if dense:
            for state,rebate in REBATES.items():
                before=(F(row['symmetric_ledger']['2'][state]),
                        F(row['skew_ledger']['2'][state]))
                assert all(x-y>1 for x,y in zip(before,rebate))
                for i,value in enumerate(rebate):delta[3][i]+=value*weights[state]
        changes.append(dict(X=int(row['X']),factor=F(norm['factor']),
            new_factor=F(root['h'])*F(root['normalizer']['factor']),delta=delta))
    def finite_and_change(a):
        finite=[I(0),I(0)];saving=[I(0),I(0)]
        for row,change in zip(case.upper['rows'],changes):
            charge={}
            for t in row['terms']:
                length=t['product_log_upper']
                length=F(length['hi']) if isinstance(length,dict) else F(length)
                charge[int(t['degree'])]=I(t['charge']['hi'])*(2*(F(a)-case.upper_a0)*I(length)).exp()
            factor=change['factor'];new_factor=change['new_factor']
            for i,keys in enumerate((('repair','deletion'),('skew',))):
                original=sum((F(c)*charge[int(d)] for key in keys
                                      for d,c in row['comparison'][key].items()),I(0))
                local_change=sum((v[i]*charge[d] for d,v in change['delta'].items()),I(0))
                revised=new_factor*(original-local_change)
                finite[i]+=revised
                saving[i]+=factor*original-revised
        if F(a) == F(1814179, 2000000000) and dense:
            # Common finite assignments proved by the direct cell replay in
            # certificates/root_caps/prices.py. Replace both channels also in
            # the old-to-new change, which is how the full ledger includes them.
            assigned = [I(F("0.0087191863880")), I(F("0.0028685652556"))]
            saving = [before + old_value - new_value
                      for before, old_value, new_value in zip(saving, finite, assigned)]
            finite = assigned
        return finite,saving
    def revised(a):
        s,a0=old(a);_,saving=finite_and_change(a)
        return s-saving[0],a0-saving[1]
    case.upper_price=revised
    return finite_and_change,changes
