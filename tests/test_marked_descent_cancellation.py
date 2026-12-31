"""Exact abstract threshold data, not a Jordan realization."""

def test_toward_zero_marked_bits_cancel():
    # Event position, sign, complementary arc, fixed integer, J before/after.
    P=[(10,1,2,4,3),(15,-1,2,3,4),(60,1,2,4,3),(65,-1,2,3,4)]
    R=[(20,1,"N",2,4,3),(30,-1,"L",-1,3,2),
       (70,1,"L",-1,2,3),(80,-1,"N",2,3,4)]
    assert sum(e[1] for e in P)==sum(e[1] for e in R)==0
    assert all(P[i][4]==P[(i+1)%len(P)][3] for i in range(len(P)))
    assert all(R[i][5]==R[(i+1)%len(R)][4] for i in range(len(R)))
    for pos,sign,k,before,after in P:
        assert {before,after}=={2*k,2*k-1}
        assert before-after==sign
    for pos,sign,arc,k,before,after in R:
        assert before-after==sign if arc=="N" else after-before==sign
        assert {before,after}==({2*k,2*k-1} if arc=="N" else {-2*k,1-2*k})
    old_n=(0,2,-2); extra_n=(-2,2,0)
    new_n=(0,2,-1); new_q=(0,2,-2)
    assert sum(old_n)==sum(extra_n)==sum(new_q)==0 and sum(new_n)==1
    assert sum(map(abs,new_n))==3<sum(map(abs,old_n))==4
    # Complete selected L threshold, interval bit, and identical bare labels.
    selected=[e for e in R if e[2]=="L" and e[3]==-1]
    assert sum(e[1] for e in selected if 10<e[0]<60)==-1
    assert sum(e[1] for e in selected if not 10<e[0]<60)==1
    assert sum(e[1] for e in selected)==0
    def R_threshold_at(u):
        J=4
        for e in R:
            if e[0]<u:
                J=e[5]
        return int(J>=3)
    # Reciprocal signed threshold count cancels once extra old roots are included.
    assert [R_threshold_at(e[0]) for e in P]==[1,1,0,0]
    # Threshold selected: J>=3 is true at A=.10 (J=4) and extra .15,
    # false at B=.60 and extra .65 (J=2).
    assert sum(e[1]*R_threshold_at(e[0]) for e in P)==0
    def P_inside_at(u):
        return sum(e[1] for e in P if e[0]<u)
    assert all(P_inside_at(e[0])==0 for e in selected)
