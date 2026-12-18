module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells3 : List ScaleCell := [
  ⟨(NQ.ofFrac 3472182727 103296340000), (NQ.ofFrac 434668443 12912042500), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 10136845999 73783100000), (NQ.ofFrac 10136845999 73783100000), (NQ.ofFrac 20274429829 73783100000), (NQ.ofFrac 20274429829 73783100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 434668443 12912042500),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 434668443 45192148750),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 434668443 22596074375),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 341715671 206592680000)]⟩,
  ⟨(NQ.ofFrac 434668443 12912042500), (NQ.ofFrac 3482512361 103296340000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 10158980929 73783100000), (NQ.ofFrac 10158980929 73783100000), (NQ.ofFrac 20318699689 73783100000), (NQ.ofFrac 20318699689 73783100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3482512361 103296340000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3482512361 361537190000),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3482512361 180768595000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 331386037 206592680000)]⟩,
  ⟨(NQ.ofFrac 3482512361 103296340000), (NQ.ofFrac 1743838589 51648170000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 10181115859 73783100000), (NQ.ofFrac 10181115859 73783100000), (NQ.ofFrac 20362969549 73783100000), (NQ.ofFrac 20362969549 73783100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1743838589 51648170000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1743838589 180768595000),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1743838589 90384297500),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 321056403 206592680000)]⟩,
  ⟨(NQ.ofFrac 1743838589 51648170000), (NQ.ofFrac 698568399 20659268000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 10203250789 73783100000), (NQ.ofFrac 10203250789 73783100000), (NQ.ofFrac 20407239409 73783100000), (NQ.ofFrac 20407239409 73783100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 698568399 20659268000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 698568399 72307438000),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 698568399 36153719000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 310726769 206592680000)]⟩,
  ⟨(NQ.ofFrac 698568399 20659268000), (NQ.ofFrac 874501703 25824085000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 10225385719 73783100000), (NQ.ofFrac 10225385719 73783100000), (NQ.ofFrac 20451509269 73783100000), (NQ.ofFrac 20451509269 73783100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 874501703 25824085000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 874501703 90384297500),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 874501703 45192148750),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 60079427 41318536000)]⟩,
  ⟨(NQ.ofFrac 874501703 25824085000), (NQ.ofFrac 3503171629 103296340000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 10247520649 73783100000), (NQ.ofFrac 10247520649 73783100000), (NQ.ofFrac 20495779129 73783100000), (NQ.ofFrac 20495779129 73783100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3503171629 103296340000),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3503171629 180768595000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3503171629 361537190000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 290067501 206592680000)]⟩,
  ⟨(NQ.ofFrac 3503171629 103296340000), (NQ.ofFrac 1754168223 51648170000), 8, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7601395633 878018890000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5262504669 284064935000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 29753031657 2892297520000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 29753031657 2892297520000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 279737867 206592680000)]⟩,
  ⟨(NQ.ofFrac 1754168223 51648170000), (NQ.ofFrac 3513501263 103296340000), 8, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 45675516419 5268113340000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10540503789 568129870000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2845666259 289229752000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2845666259 289229752000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 269408233 206592680000)]⟩,
  ⟨(NQ.ofFrac 3513501263 103296340000), (NQ.ofFrac 21991663 645602125), 8, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 285891619 32925708375),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 131949978 7101623375),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 43983326 4519214875),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 43983326 4519214875),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2371538711 1859334120000)]⟩,
  ⟨(NQ.ofFrac 21991663 645602125), (NQ.ofFrac 2864682657 82637072000), 8, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 12413624847 1404830224000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8594047971 454503896000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2864682657 289229752000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2864682657 289229752000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 608889 368915500)]⟩,
  ⟨(NQ.ofFrac 2864682657 82637072000), (NQ.ofFrac 79 2240), 8, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1027 114240),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 237 12320),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 7840),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 7840),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 86641343 82637072000)]⟩,
  ⟨(NQ.ofFrac 79 2240), (NQ.ofFrac 750216569 20659268000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 9752815397 1053622668000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2250649707 113625974000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 750216569 72307438000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 750216569 72307438000)]⟩,
  ⟨(NQ.ofFrac 750216569 20659268000), (NQ.ofFrac 7507330507 206592680000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 97595296591 10536226680000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7507330507 383672120000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7507330507 723074380000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7507330507 723074380000)]⟩
]

end Erdos361.Certificates.Row1Middle
