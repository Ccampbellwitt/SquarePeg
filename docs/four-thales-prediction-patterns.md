# All four Thales prediction-side patterns with identical original marked data

Use [exact 73-vertex countermodel](exact-outside-strip-countermodel.md) and [Thales field verifier](exact-outside-strip-thales-countermodel.md).

Replace only direct Y->Z edge by indicated intermediate vertices. All other points and original labels fixed.

| Intermediate vertices Y->Z | G count | Q_K inside | Q_Lc inside |
|---|---:|---:|---:|
| none |73|1|0|
| (200,1000),(-150,800),(-180,940) |76|0|0|
| (200,1150),(100,1200) |75|1|1|
| (200,1150),(100,1200),(20,1000),(-150,800),(-180,940) |78|0|1|

For each interior prediction, exact q=(0,0,1) in roles P,V,Y and both original pocket winds zero. For each exterior prediction q=(0,-1,1)=n and wind of D_Z pocket S->B+BS is -1; old D_X wind zero. Both actual Thales vectors n=(0,-1,1) and opposite aspects unchanged, lower g=1, shared PY. R remains exterior with clearance >0.09 side (added detour y>=800).

Exact homogeneous rational checks of simplicity/labels, exact quadratic-field signs of both predictions for every listed choice. Reproduce by patching inner path in original certificate. With j inserted vertices, G length 73+j, support indices [1,31,70+j,71+j,72+j], marked-order indices [0,1,4,10,15,17,31,49,52,53,55,56,57+j,70+j]. Other original checks unchanged. In Thales verifier add
```python
assert windf(arc(cv(S),cv(B)),pred)==expected_in-1
```
and use q=(0,expected_in-1,1) for the respective expected_in in table. Keep expected_g=0 for K, 1 for Lc, exact field coordinates unchanged.

All four ordered prediction-side patterns possible with identical simultaneous local Thales/vertical aspect data. Neither forced opposite signs, exterior matching, nor q mismatch follows from these pointwise labels. This is not a continuous square-free deformation or actual odd degree carrier, but exact finite pointwise examples.
