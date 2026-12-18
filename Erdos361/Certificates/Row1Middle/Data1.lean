module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells1 : List ScaleCell := [
  ⟨(NQ.ofFrac 719557193 25824085000), (NQ.ofFrac 5761622361 206592680000), 10, [
    selectedRow (.saturatedDouble 3 0 1 ⟨(NQ.ofFrac 45943731413 516481700000), (NQ.ofFrac 45943731413 516481700000), (NQ.ofFrac 91892627643 516481700000), (NQ.ofFrac 304174251779 1549445100000)⟩) [0, 1, 2, 1, 2, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 17284867083 413185360000),
    selectedRow (.highPower6 1 4) [4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 523783851 103296340000),
    selectedRow (.prefix 6) [6, 7, 8, 9] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1125020307 103296340000),
    selectedRow (.saturatedDouble 1 0 4 ⟨(NQ.ofFrac 45943731413 516481700000), (NQ.ofFrac 45943731413 516481700000), (NQ.ofFrac 91892627643 516481700000), (NQ.ofFrac 304174251779 1549445100000)⟩) [0, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5761622361 413185360000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3176527283 361537190000),
    selectedRow (.quarter 1 5 7) [5, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5761622361 723074380000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3176527283 361537190000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 2) (NQ.ofFrac 349781853 413185360000)]⟩,
  ⟨(NQ.ofFrac 5761622361 206592680000), (NQ.ofFrac 2883393589 103296340000), 10, [
    selectedRow (.saturatedDouble 3 0 1 ⟨(NQ.ofFrac 184058990587 2065926800000), (NQ.ofFrac 184058990587 2065926800000), (NQ.ofFrac 184069320221 1032963400000), (NQ.ofFrac 1216981072051 6197780400000)⟩) [0, 1, 2, 1, 2, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 8650180767 206592680000),
    selectedRow (.highPower6 1 4) [4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 2883393589 568129870000),
    selectedRow (.prefix 6) [6, 7, 8, 9] [] (NQ.ofFrac 1 2) (NQ.ofFrac 8994997639 826370720000),
    selectedRow (.saturatedDouble 1 0 4 ⟨(NQ.ofFrac 184058990587 2065926800000), (NQ.ofFrac 184058990587 2065926800000), (NQ.ofFrac 184069320221 1032963400000), (NQ.ofFrac 1216981072051 6197780400000)⟩) [0, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 2883393589 206592680000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 49238837709 5784595040000),
    selectedRow (.quarter 1 5 7) [5, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 2883393589 361537190000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 49238837709 5784595040000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 2) (NQ.ofFrac 9606077 11805296000)]⟩,
  ⟨(NQ.ofFrac 2883393589 103296340000), (NQ.ofFrac 1154390399 41318536000), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3463171197 454503896000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3463171197 227251948000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4765323889 578459504000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4765323889 578459504000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4765323889 578459504000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8144351563 10226337660000)]⟩,
  ⟨(NQ.ofFrac 1154390399 41318536000), (NQ.ofFrac 1444279203 51648170000), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4332837609 568129870000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4332837609 284064935000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1444279203 180768595000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1444279203 180768595000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1444279203 180768595000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3223652833 4090535064000)]⟩,
  ⟨(NQ.ofFrac 1444279203 51648170000), (NQ.ofFrac 5782281629 206592680000), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 17346844887 2272519480000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 17346844887 1136259740000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5782281629 723074380000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5782281629 723074380000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5782281629 723074380000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3986956301 5113168830000)]⟩,
  ⟨(NQ.ofFrac 5782281629 206592680000), (NQ.ofFrac 2893723223 103296340000), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8681169669 1136259740000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8681169669 568129870000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2893723223 361537190000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2893723223 361537190000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2893723223 361537190000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2218251 2951324000)]⟩,
  ⟨(NQ.ofFrac 2893723223 103296340000), (NQ.ofFrac 5792611263 206592680000), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 17377833789 2272519480000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 17377833789 1136259740000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5792611263 723074380000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5792611263 723074380000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5792611263 723074380000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2454875209 3512075560000)]⟩,
  ⟨(NQ.ofFrac 5792611263 206592680000), (NQ.ofFrac 72472201 2582408500), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 217416603 28406493500),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 217416603 14203246750),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 72472201 9038429750),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 72472201 9038429750),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 72472201 9038429750),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4821948529 7024151120000)]⟩,
  ⟨(NQ.ofFrac 72472201 2582408500), (NQ.ofFrac 79 2800), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 237 30800),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 237 15400),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 9800),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 9800),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 9800),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 59176833 87801889000)]⟩,
  ⟨(NQ.ofFrac 79 2800), (NQ.ofFrac 615931327 20659268000), 9, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 167981271 20659268000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 167981271 10329634000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 615931327 72307438000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 615931327 72307438000),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 615931327 72307438000)]⟩,
  ⟨(NQ.ofFrac 615931327 20659268000), (NQ.ofFrac 3089986269 103296340000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 21891928029 258240850000), (NQ.ofFrac 21891928029 258240850000), (NQ.ofFrac 87572876933 516481700000), (NQ.ofFrac 12583932351 64560212500)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3089986269 103296340000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3089986269 361537190000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3089986269 361537190000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 285482957 165274144000)]⟩,
  ⟨(NQ.ofFrac 3089986269 103296340000), (NQ.ofFrac 3100315903 103296340000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 11010524227 129120425000), (NQ.ofFrac 11010524227 129120425000), (NQ.ofFrac 88089358633 516481700000), (NQ.ofFrac 151136308637 774722550000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3100315903 103296340000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3100315903 361537190000),
    selectedRow (.quarter 1 5 6) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3100315903 361537190000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1334448079 826370720000)]⟩,
  ⟨(NQ.ofFrac 3100315903 103296340000), (NQ.ofFrac 3110645537 103296340000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 22150168879 258240850000), (NQ.ofFrac 22150168879 258240850000), (NQ.ofFrac 88605840333 516481700000), (NQ.ofFrac 75632714531 387361275000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3110645537 103296340000),
    selectedRow (.quarter 2 4 6) [4, 5, 6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3110645537 180768595000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1241481373 826370720000)]⟩
]

end Erdos361.Certificates.Row1Middle
