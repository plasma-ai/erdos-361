module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells7 : List ScaleCell := [
  ⟨(NQ.ofFrac 7440567371 180768595000), (NQ.ofFrac 267270333 6456021250), 6, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 89090111 9684031875),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 267270333 22596074375),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 362792470961 3615371900000), (NQ.ofFrac 362792470961 3615371900000), (NQ.ofFrac 725621095641 3615371900000), (NQ.ofFrac 725621095641 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 267270333 6456021250),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 437198144671 3615371900000), (NQ.ofFrac 437198144671 3615371900000), (NQ.ofFrac 874432443061 3615371900000), (NQ.ofFrac 874432443061 3615371900000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 267270333 12912042500),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 267270333 22596074375),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 6359163649 1446148760000)]⟩,
  ⟨(NQ.ofFrac 267270333 6456021250), (NQ.ofFrac 7526571277 180768595000), 6, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7526571277 994227272500),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 41628133423 516481700000), (NQ.ofFrac 299837994521 3615371900000), (NQ.ofFrac 83261431663 516481700000), (NQ.ofFrac 299858653789 1549445100000)⟩) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7526571277 361537190000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 7474135249 73783100000), (NQ.ofFrac 7474135249 73783100000), (NQ.ofFrac 14949008329 73783100000), (NQ.ofFrac 14949008329 73783100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7526571277 180768595000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7526571277 632690082500),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 871593133 206592680000)]⟩,
  ⟨(NQ.ofFrac 7526571277 180768595000), (NQ.ofFrac 756957323 18076859500), 6, [
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 369672783441 3615371900000), (NQ.ofFrac 369672783441 3615371900000), (NQ.ofFrac 739381720601 3615371900000), (NQ.ofFrac 739381720601 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 756957323 18076859500),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 756957323 99422727250),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 42058152953 516481700000), (NQ.ofFrac 300268014051 3615371900000), (NQ.ofFrac 84121470723 516481700000), (NQ.ofFrac 300288673319 1549445100000)⟩) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 756957323 36153719000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 756957323 63269008250),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5843140213 1446148760000)]⟩,
  ⟨(NQ.ofFrac 756957323 18076859500), (NQ.ofFrac 7612575183 180768595000), 6, [
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 373112939681 3615371900000), (NQ.ofFrac 373112939681 3615371900000), (NQ.ofFrac 746262033081 3615371900000), (NQ.ofFrac 746262033081 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7612575183 180768595000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7612575183 994227272500),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 42488172483 516481700000), (NQ.ofFrac 300698033581 3615371900000), (NQ.ofFrac 84981509783 516481700000), (NQ.ofFrac 100239564283 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7612575183 361537190000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7612575183 632690082500),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1117025699 289229752000)]⟩,
  ⟨(NQ.ofFrac 7612575183 180768595000), (NQ.ofFrac 956947142 22596074375), 6, [
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 376553095921 3615371900000), (NQ.ofFrac 376553095921 3615371900000), (NQ.ofFrac 753142345561 3615371900000), (NQ.ofFrac 753142345561 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 956947142 22596074375),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1913894284 248556818125),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 42918192013 516481700000), (NQ.ofFrac 301128053111 3615371900000), (NQ.ofFrac 85841548843 516481700000), (NQ.ofFrac 301148712379 1549445100000)⟩) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 478473571 22596074375),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1913894284 158172520625),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5327116777 1446148760000)]⟩,
  ⟨(NQ.ofFrac 956947142 22596074375), (NQ.ofFrac 7698579089 180768595000), 6, [
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 379993252161 3615371900000), (NQ.ofFrac 379993252161 3615371900000), (NQ.ofFrac 760022658041 3615371900000), (NQ.ofFrac 760022658041 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7698579089 180768595000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 6192601649 73783100000), (NQ.ofFrac 6192601649 73783100000), (NQ.ofFrac 12385941129 73783100000), (NQ.ofFrac 43082675987 221349300000)⟩) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7698579089 361537190000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7698579089 994227272500),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7698579089 632690082500),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5069105059 1446148760000)]⟩,
  ⟨(NQ.ofFrac 7698579089 180768595000), (NQ.ofFrac 3870790521 90384297500), 6, [
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 383433408401 3615371900000), (NQ.ofFrac 383433408401 3615371900000), (NQ.ofFrac 766902970521 3615371900000), (NQ.ofFrac 766902970521 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3870790521 90384297500),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 43778231073 516481700000), (NQ.ofFrac 43778231073 516481700000), (NQ.ofFrac 87561626963 516481700000), (NQ.ofFrac 100669583813 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3870790521 180768595000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3870790521 497113636250),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3870790521 316345041250),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4811093341 1446148760000)]⟩,
  ⟨(NQ.ofFrac 3870790521 90384297500), (NQ.ofFrac 222416657 5164817000), 6, [
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 386873564641 3615371900000), (NQ.ofFrac 386873564641 3615371900000), (NQ.ofFrac 773783283001 3615371900000), (NQ.ofFrac 773783283001 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 222416657 5164817000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 44208250603 516481700000), (NQ.ofFrac 44208250603 516481700000), (NQ.ofFrac 88421666023 516481700000), (NQ.ofFrac 302438770969 1549445100000)⟩) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 222416657 10329634000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 222416657 28406493500),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 222416657 18076859500),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4553081623 1446148760000)]⟩,
  ⟨(NQ.ofFrac 222416657 5164817000), (NQ.ofFrac 10798715819 247911216000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 66879935833 516481700000), (NQ.ofFrac 66879935833 516481700000), (NQ.ofFrac 133765036483 516481700000), (NQ.ofFrac 133765036483 516481700000)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10798715819 330548288000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10798715819 1363511688000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 10798715819 867689256000),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 122716283 41318536000)]⟩,
  ⟨(NQ.ofFrac 10798715819 247911216000), (NQ.ofFrac 780102293 17707944000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 544243207889 4131853600000), (NQ.ofFrac 544243207889 4131853600000), (NQ.ofFrac 544263867157 2065926800000), (NQ.ofFrac 544263867157 2065926800000)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 780102293 23610592000),
    selectedRow (.quarter 1 3 4) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 780102293 61977804000),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 122716283 47221184000)]⟩,
  ⟨(NQ.ofFrac 780102293 17707944000), (NQ.ofFrac 2791716167 61977804000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 276723464557 2065926800000), (NQ.ofFrac 276723464557 2065926800000), (NQ.ofFrac 276733794191 1032963400000), (NQ.ofFrac 276733794191 1032963400000)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2791716167 82637072000),
    selectedRow (.quarter 1 3 4) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2791716167 216922314000),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 368148849 165274144000)]⟩,
  ⟨(NQ.ofFrac 2791716167 61977804000), (NQ.ofFrac 11289580951 247911216000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 20423370413 147566200000), (NQ.ofFrac 20423370413 147566200000), (NQ.ofFrac 5106027061 18445775000), (NQ.ofFrac 5106027061 18445775000)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 11289580951 330548288000),
    selectedRow (.quarter 1 3 4) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 11289580951 867689256000),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7600373 2951324000)]⟩,
  ⟨(NQ.ofFrac 11289580951 247911216000), (NQ.ofFrac 1902049539 41318536000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 581058092789 4131853600000), (NQ.ofFrac 581058092789 4131853600000), (NQ.ofFrac 581078752057 2065926800000), (NQ.ofFrac 581078752057 2065926800000)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5706148617 165274144000),
    selectedRow (.quarter 1 3 4) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1902049539 144614876000),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1105979849 495822432000)]⟩
]

end Erdos361.Certificates.Row1Middle
