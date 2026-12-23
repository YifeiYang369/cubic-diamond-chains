"""Finite-state certificate of the H(k) frontier recurrence; see docs."""
import json
from pathlib import Path
from axiom.families import h_graph
from axiom.frontier import frontier_dp

def normalize(table,layer): return {key:value-2*layer for key,value in table.items()}

def main():
    # H(4) contains three completed layers and at least one remaining layer.
    graph=h_graph(4)
    _,snap=frontier_dp(graph,capture=(12,16))  # after layers 2 and 3
    front2,states2=snap[12]; front3,states3=snap[16]
    assert front2==(9,10,11) and front3==(13,14,15)
    normal2=normalize(states2,2); normal3=normalize(states3,3)
    assert normal2==normal3 and len(normal2)==26
    ends={}
    for k in (1,2,3,4):
        table,_=frontier_dp(h_graph(k))
        assert table[((),False)]==2*k+10
        assert table[((),True)]==2*k+9
        ends[str(k)]={'no_bad':table[((),False)],'bad':table[((),True)]}
    certificate={'normalised_layer_2_equals_layer_3':True,'state_count':len(normal2),
      'states':[{'frontier':[list(pair) for pair in state],'bad':bad,'score_minus_2k':score}
                for (state,bad),score in sorted(normal2.items())], 'final_checks':ends}
    Path('results/h_frontier_certificate.json').write_text(json.dumps(certificate,indent=2)+'\n',encoding='utf-8')
    print('26 states: normalised layers 2 and 3 agree; terminal checks k=1..4 pass')
    print('For all k >= 1: max without bad = 2k+10; max with bad = 2k+9')
if __name__=='__main__': main()
