module

public import Erdos361.Certificates.Cert11A.Ternary

/-!
# Leaves of the ternary path at the join

The 15 leaves with their certificates.
`decide +kernel` checks each leaf.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert11A

/-- Leaf 0, with bound `101141/1014300`. -/
theorem leaf00 : leafOK [.A, .B, .A]
    [[.hole 33, .hole 10, .comp (307/980) (59/140)],
     [.comp (23/196) (8/49), .hole 0, .hole 4, .hole 11, .hole 18, .hole 25,
      .comp (191/490) (59/140)],
     [.hole 41, .hole 26, .hole 11, .comp (307/1470) (17/49), .hole 2, .comp (73/196) (19/49),
      .hole 17]]
    [(-5, 0), (-4, 1)]
    [[2/23, 17/58, 77/116, 49/58, 1],
     [9/58, 39/116, 41/58, 21/23, 1],
     [6/23, 166/345, 179/345, 17/23, 1]]
    = true := by
  decide +kernel

/-- Leaf 1, with bound `1411/14210`. -/
theorem leaf01 : leafOK [.A, .B, .a]
    [[.hole 33, .comp (131/490) (527/1960), .hole 10, .comp (613/1960) (59/140)],
     [.comp (29/245) (8/49), .hole 0, .hole 4, .hole 11, .hole 18, .hole 25,
      .comp (379/980) (59/140)],
     [.hole 26, .hole 11, .comp (613/2940) (339/980), .hole 2, .comp (73/196) (94/245), .hole 17]]
    [(-5, 0), (-4, 1)]
    [[9/116, 34/117, 77/117, 32/39, 1],
     [7/39, 40/117, 83/117, 107/116, 1],
     [13/58, 161/348, 187/348, 45/58, 1]]
    = true := by
  decide +kernel

/-- Leaf 2, with bound `1117/11270`. -/
theorem leaf02 : leafOK [.A, .b, .A, .B]
    [[.hole 33, .comp (64/245) (13/49), .hole 10, .comp (151/490) (59/140)],
     [.comp (23/196) (33/196), .hole 0, .hole 4, .hole 11, .hole 25, .comp (93/245) (59/140)],
     [.hole 26, .hole 11, .comp (151/735) (17/49), .hole 2, .comp (18/49) (18/49), .hole 17]]
    [(-5, 0), (-4, 1)]
    [[7/58, 3/23, 17/58, 77/116, 93/116, 1],
     [23/116, 39/116, 41/58, 20/23, 51/58, 1],
     [6/23, 169/345, 77/116, 17/23, 1]]
    = true := by
  decide +kernel

/-- Leaf 3, with bound `2683/27048`. -/
theorem leaf03 : leafOK [.A, .b, .A, .b, .A]
    [[.hole 33, .comp (62/245) (103/392), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (23/196) (17/98), .hole 4, .hole 18, .hole 25, .comp (727/1960) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (17/49), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[23/77, 2/3, 178/231, 1],
     [53/231, 1/3, 54/77, 1],
     [6/23, 319/690, 2/3, 17/23, 1]]
    = true := by
  decide +kernel

/-- Leaf 4, with bound `38593/388080`. -/
theorem leaf04 : leafOK [.A, .b, .A, .b, .a]
    [[.hole 33, .comp (493/1960) (257/980), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (33/280) (97/560), .hole 4, .hole 18, .hole 25, .comp (145/392) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (97/280), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[69/232, 77/116, 353/464, 1],
     [111/464, 39/116, 163/232, 1],
     [8/33, 328/693, 77/116, 25/33, 1]]
    = true := by
  decide +kernel

/-- Leaf 5, with bound `13493/136416`. -/
theorem leaf05 : leafOK [.A, .b, .a, .B]
    [[.hole 33, .comp (101/392) (37/140), .hole 10, .comp (1207/3920) (59/140)],
     [.comp (29/245) (659/3920), .hole 0, .hole 4, .hole 18, .hole 25, .comp (739/1960) (59/140)],
     [.hole 26, .hole 11, .comp (1207/5880) (339/980), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[34/117, 77/117, 365/468, 1],
     [103/468, 40/117, 83/117, 1],
     [13/58, 341/696, 355/696, 45/58, 1]]
    = true := by
  decide +kernel

/-- Leaf 6, with bound `34001/341040`. -/
theorem leaf06 : leafOK [.A, .b, .a, .b, .A]
    [[.hole 33, .comp (1/4) (2053/7840), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (29/245) (339/1960), .hole 4, .hole 18, .hole 25, .comp (723/1960) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (339/980), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[69/233, 154/233, 175/233, 1],
     [58/233, 79/233, 164/233, 1],
     [13/58, 337/696, 154/233, 45/58, 1]]
    = true := by
  decide +kernel

/-- Leaf 7, with bound `273871/2740080`. -/
theorem leaf07 : leafOK [.A, .b, .a, .b, .a]
    [[.hole 33, .comp (487/1960) (2049/7840), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (233/1960) (677/3920), .hole 4, .hole 18, .hole 25, .comp (103/280) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (677/1960), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[23/78, 77/117, 347/468, 1],
     [121/468, 40/117, 55/78, 1],
     [48/233, 346/699, 77/117, 185/233, 1]]
    = true := by
  decide +kernel

/-- Leaf 8, with bound `205013/2063880`. -/
theorem leaf08 : leafOK [.a, .B, .A]
    [[.hole 33, .comp (257/980) (131/490), .hole 10, .comp (611/1960) (59/140)],
     [.comp (117/980) (321/1960), .hole 0, .hole 4, .hole 11, .hole 18, .hole 25,
      .comp (75/196) (59/140)],
     [.hole 26, .hole 11, .comp (611/2940) (169/490), .hole 2, .comp (729/1960) (93/245), .hole 17]]
    [(-5, 0), (-4, 1)]
    [[17/234, 17/59, 77/118, 187/236, 1],
     [49/236, 41/118, 42/59, 217/234, 1],
     [22/117, 157/351, 194/351, 95/117, 1]]
    = true := by
  decide +kernel

/-- Leaf 9, with bound `206057/2081520`. -/
theorem leaf09 : leafOK [.a, .B, .a]
    [[.hole 33, .comp (253/980) (521/1960), .hole 10, .comp (61/196) (59/140)],
     [.comp (59/490) (321/1960), .hole 0, .comp (6/35) (337/1960), .hole 4, .hole 11, .hole 18,
      .hole 25, .comp (93/245) (59/140)],
     [.hole 26, .hole 11, .comp (61/294) (337/980), .hole 2, .comp (729/1960) (92/245), .hole 17]]
    [(-5, 0), (-4, 1)]
    [[3/119, 15/236, 2/7, 11/17, 167/238, 43/59, 183/238, 1],
     [55/238, 16/59, 71/238, 6/17, 5/7, 221/236, 116/119, 1],
     [9/59, 76/177, 101/177, 50/59, 1]]
    = true := by
  decide +kernel

/-- Leaf 10, with bound `407969/4127760`. -/
theorem leaf10 : leafOK [.a, .b, .A, .B]
    [[.hole 33, .comp (71/280) (1031/3920), .hole 10, .comp (241/784) (59/140)],
     [.comp (117/980) (659/3920), .hole 0, .hole 4, .hole 18, .hole 25, .comp (733/1960) (59/140)],
     [.hole 26, .hole 11, .comp (241/1176) (169/490), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[17/59, 77/118, 357/472, 1],
     [115/472, 41/118, 42/59, 1],
     [22/117, 331/702, 371/702, 95/117, 1]]
    = true := by
  decide +kernel

/-- Leaf 11, with bound `41267/412776`. -/
theorem leaf11 : leafOK [.a, .b, .A, .b, .A]
    [[.hole 33, .comp (121/490) (409/1568), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (117/980) (169/980), .hole 4, .hole 18, .hole 25, .comp (719/1960) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (169/490), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[69/235, 154/235, 172/235, 1],
     [63/235, 81/235, 166/235, 1],
     [22/117, 347/702, 355/702, 95/117, 1]]
    = true := by
  decide +kernel

/-- Leaf 12, with bound `827417/8290800`. -/
theorem leaf12 : leafOK [.a, .b, .A, .b, .a]
    [[.hole 33, .comp (481/1960) (2041/7840), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (47/392) (135/784), .hole 4, .hole 18, .hole 25, .comp (717/1960) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (135/392), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[69/236, 77/118, 341/472, 1],
     [131/472, 41/118, 167/236, 1],
     [8/47, 341/705, 364/705, 39/47, 1]]
    = true := by
  decide +kernel

/-- Leaf 13, with bound `138247/1387680`. -/
theorem leaf13 : leafOK [.a, .b, .a, .A]
    [[.hole 33, .comp (239/980) (1027/3920), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (59/490) (337/1960), .hole 4, .hole 18, .hole 25, .comp (143/392) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (337/980), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[23/79, 154/237, 169/237, 1],
     [68/237, 83/237, 56/79, 1],
     [9/59, 335/708, 373/708, 50/59, 1]]
    = true := by
  decide +kernel

/-- Leaf 14, with bound `166307/1672272`. -/
theorem leaf14 : leafOK [.a, .b, .a, .a]
    [[.hole 33, .comp (95/392) (205/784), .hole 10, .comp (1189/3920) (59/140)],
     [.comp (237/1960) (673/3920), .hole 4, .hole 18, .hole 25, .comp (713/1960) (59/140)],
     [.hole 26, .hole 11, .comp (1189/5880) (673/1960), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[69/238, 11/17, 335/476, 1],
     [141/476, 6/17, 169/238, 1],
     [32/237, 329/711, 382/711, 205/237, 1]]
    = true := by
  decide +kernel

end Erdos361.Certificates.Cert11A
