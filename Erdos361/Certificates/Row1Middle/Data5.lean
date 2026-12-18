module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells5 : List ScaleCell := [
  ⟨(NQ.ofFrac 1536586857 41318536000), (NQ.ofFrac 770875837 20659268000), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 770875837 113625974000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 2312627511 113625974000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 43621783033 516481700000), (NQ.ofFrac 43621783033 516481700000), (NQ.ofFrac 87248730883 516481700000), (NQ.ofFrac 301852303399 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 770875837 20659268000),
    selectedRow (.quarter 2 4 4) [4, 5, 4, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 770875837 36153719000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 901621801 330548288000)]⟩,
  ⟨(NQ.ofFrac 770875837 20659268000), (NQ.ofFrac 1546916491 41318536000), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1546916491 227251948000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 4640749473 227251948000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 43880023883 516481700000), (NQ.ofFrac 43880023883 516481700000), (NQ.ofFrac 87765212583 516481700000), (NQ.ofFrac 302110544249 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1546916491 41318536000),
    selectedRow (.quarter 2 4 4) [4, 5, 4, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1546916491 72307438000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 432734041 165274144000)]⟩,
  ⟨(NQ.ofFrac 1546916491 41318536000), (NQ.ofFrac 388020327 10329634000), 7, [
    selectedRow (.sharpPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 129340109 15494451000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 388020327 56812987000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 44138264733 516481700000), (NQ.ofFrac 44138264733 516481700000), (NQ.ofFrac 88281694283 516481700000), (NQ.ofFrac 100789595033 516481700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 388020327 10329634000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 215225971207 2065926800000), (NQ.ofFrac 215225971207 2065926800000), (NQ.ofFrac 215236300841 1032963400000), (NQ.ofFrac 215236300841 1032963400000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 388020327 20659268000),
    selectedRow (.quarter 2 4 4) [4, 5, 4, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 388020327 18076859500),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 829314363 330548288000)]⟩,
  ⟨(NQ.ofFrac 388020327 10329634000), (NQ.ofFrac 12457969 330548288), 7, [
    selectedRow (.sharpPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 12457969 1487467296),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 12457969 1818015584),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 44396505583 516481700000), (NQ.ofFrac 44396505583 516481700000), (NQ.ofFrac 88798175983 516481700000), (NQ.ofFrac 302627025949 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 12457969 330548288),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 27048506879 258240850000), (NQ.ofFrac 27048506879 258240850000), (NQ.ofFrac 108199192333 516481700000), (NQ.ofFrac 108199192333 516481700000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 12457969 661096576),
    selectedRow (.quarter 2 4 4) [4, 5, 4, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 12457969 578459504),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 198290161 82637072000)]⟩,
  ⟨(NQ.ofFrac 12457969 330548288), (NQ.ofFrac 781205471 20659268000), 7, [
    selectedRow (.sharpPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 781205471 92966706000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 781205471 113625974000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 44654746433 516481700000), (NQ.ofFrac 44654746433 516481700000), (NQ.ofFrac 89314657683 516481700000), (NQ.ofFrac 302885266799 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 781205471 20659268000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 217550138857 2065926800000), (NQ.ofFrac 217550138857 2065926800000), (NQ.ofFrac 217560468491 1032963400000), (NQ.ofFrac 217560468491 1032963400000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 781205471 41318536000),
    selectedRow (.quarter 2 4 4) [4, 5, 4, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 781205471 36153719000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 30280277 13221931520)]⟩,
  ⟨(NQ.ofFrac 781205471 20659268000), (NQ.ofFrac 1567575759 41318536000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 522525253 61977804000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1567575759 227251948000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 44912987283 516481700000), (NQ.ofFrac 44912987283 516481700000), (NQ.ofFrac 89831139383 516481700000), (NQ.ofFrac 101047835883 516481700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1567575759 41318536000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 109356111341 1032963400000), (NQ.ofFrac 109356111341 1032963400000), (NQ.ofFrac 54680638079 258240850000), (NQ.ofFrac 54680638079 258240850000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1567575759 82637072000),
    selectedRow (.quarter 2 4 4) [4, 5, 4, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1567575759 72307438000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 360426603 165274144000)]⟩,
  ⟨(NQ.ofFrac 1567575759 41318536000), (NQ.ofFrac 49148143 1291204250), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 49148143 5810419125),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 4468013 645602125),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 45171228133 516481700000), (NQ.ofFrac 45171228133 516481700000), (NQ.ofFrac 90347621083 516481700000), (NQ.ofFrac 303401748499 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 49148143 1291204250),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 219874306507 2065926800000), (NQ.ofFrac 219874306507 2065926800000), (NQ.ofFrac 219884636141 1032963400000), (NQ.ofFrac 219884636141 1032963400000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 49148143 2582408500),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 14075041079 1156919008000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1126137623 165274144000)]⟩,
  ⟨(NQ.ofFrac 49148143 1291204250), (NQ.ofFrac 3181634871 82637072000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 13787084441 1404830224000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 9544904613 454503896000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3256645807 289229752000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3256645807 289229752000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 81068221 41318536000)]⟩,
  ⟨(NQ.ofFrac 3181634871 82637072000), (NQ.ofFrac 321778859 8263707200), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4183125167 421449067200),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 965336577 45450389600),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 321778859 28922975200),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 321778859 28922975200),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 784729387 495822432000)]⟩,
  ⟨(NQ.ofFrac 321778859 8263707200), (NQ.ofFrac 3253942309 82637072000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 42301250017 4214490672000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 9761826927 454503896000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3253942309 289229752000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3253942309 289229752000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 67626823 49582243200)]⟩,
  ⟨(NQ.ofFrac 3253942309 82637072000), (NQ.ofFrac 6544038337 165274144000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 85072498381 8428981344000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 19632115011 909007792000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 6544038337 578459504000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6544038337 578459504000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 567807073 495822432000)]⟩,
  ⟨(NQ.ofFrac 6544038337 165274144000), (NQ.ofFrac 822524007 20659268000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3564270697 351207556000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2467572021 113625974000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 822524007 72307438000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 822524007 72307438000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1027152989 991644864000)]⟩,
  ⟨(NQ.ofFrac 822524007 20659268000), (NQ.ofFrac 28819558279 723074380000), 7, [
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 86458674837 3976909090000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 49044840883 516481700000), (NQ.ofFrac 49044840883 516481700000), (NQ.ofFrac 98094846583 516481700000), (NQ.ofFrac 307275361249 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28819558279 723074380000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28819558279 2530760330000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 28819558279 2530760330000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 114836479 123955608000)]⟩
]

end Erdos361.Certificates.Row1Middle
