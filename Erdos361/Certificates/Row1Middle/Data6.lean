module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells6 : List ScaleCell := [
  ⟨(NQ.ofFrac 28819558279 723074380000), (NQ.ofFrac 28850776313 723074380000), 7, [
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 86552328939 3976909090000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 343938246861 3615371900000), (NQ.ofFrac 343938246861 3615371900000), (NQ.ofFrac 687912647441 3615371900000), (NQ.ofFrac 717183963141 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28850776313 723074380000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28850776313 2530760330000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 28850776313 2530760330000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3925622663 4338446280000)]⟩,
  ⟨(NQ.ofFrac 28850776313 723074380000), (NQ.ofFrac 931677237 23324980000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 103519693 11662490000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 601186487 559799520000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 344562607541 3615371900000), (NQ.ofFrac 344562607541 3615371900000), (NQ.ofFrac 689161368801 3615371900000), (NQ.ofFrac 2152176250103 10846115700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 931677237 23324980000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 833379096647 7230743800000), (NQ.ofFrac 833379096647 7230743800000), (NQ.ofFrac 416707625183 1807685950000), (NQ.ofFrac 416707625183 1807685950000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 931677237 46649960000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 931677237 81637430000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 931677237 81637430000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 15452806811 2892297520000)]⟩,
  ⟨(NQ.ofFrac 931677237 23324980000), (NQ.ofFrac 28913212381 723074380000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28913212381 3253834710000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28913212381 3976909090000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 11135063491 116624900000), (NQ.ofFrac 11135063491 116624900000), (NQ.ofFrac 22271293231 116624900000), (NQ.ofFrac 69445180993 349874700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28913212381 723074380000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 26928513167 233249800000), (NQ.ofFrac 26928513167 233249800000), (NQ.ofFrac 3366209927 14578112500), (NQ.ofFrac 3366209927 14578112500)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28913212381 1446148760000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28913212381 2530760330000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 495456539 93299920000)]⟩,
  ⟨(NQ.ofFrac 28913212381 723074380000), (NQ.ofFrac 5788886083 144614876000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5788886083 650766942000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5788886083 795381818000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 345811328901 3615371900000), (NQ.ofFrac 345811328901 3615371900000), (NQ.ofFrac 691658811521 3615371900000), (NQ.ofFrac 717808323821 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5788886083 144614876000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 836188719707 7230743800000), (NQ.ofFrac 836188719707 7230743800000), (NQ.ofFrac 418112436713 1807685950000), (NQ.ofFrac 418112436713 1807685950000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5788886083 289229752000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5788886083 506152066000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 15265498607 2892297520000)]⟩,
  ⟨(NQ.ofFrac 5788886083 144614876000), (NQ.ofFrac 28975648449 723074380000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 9658549483 1084611570000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 2634149859 361537190000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 346435689581 3615371900000), (NQ.ofFrac 346435689581 3615371900000), (NQ.ofFrac 692907532881 3615371900000), (NQ.ofFrac 2154049332143 10846115700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28975648449 723074380000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 837593531237 7230743800000), (NQ.ofFrac 837593531237 7230743800000), (NQ.ofFrac 209407421239 903842975000), (NQ.ofFrac 209407421239 903842975000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28975648449 1446148760000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 28975648449 2530760330000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3034368901 578459504000)]⟩,
  ⟨(NQ.ofFrac 28975648449 723074380000), (NQ.ofFrac 591976867 14756620000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 591976867 66404790000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 591976867 81161410000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 347060050261 3615371900000), (NQ.ofFrac 347060050261 3615371900000), (NQ.ofFrac 694156254241 3615371900000), (NQ.ofFrac 2154673692823 10846115700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 591976867 14756620000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 838998342767 7230743800000), (NQ.ofFrac 838998342767 7230743800000), (NQ.ofFrac 419517248243 1807685950000), (NQ.ofFrac 419517248243 1807685950000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 591976867 29513240000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 591976867 51648170000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 15078190403 2892297520000)]⟩,
  ⟨(NQ.ofFrac 591976867 14756620000), (NQ.ofFrac 29038084517 723074380000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29038084517 3253834710000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29038084517 3976909090000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 49669201563 516481700000), (NQ.ofFrac 49669201563 516481700000), (NQ.ofFrac 99343567943 516481700000), (NQ.ofFrac 102633240643 516481700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29038084517 723074380000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 120057593471 1032963400000), (NQ.ofFrac 120057593471 1032963400000), (NQ.ofFrac 7503922393 32280106250), (NQ.ofFrac 7503922393 32280106250)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29038084517 1446148760000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29038084517 2530760330000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2140648043 413185360000)]⟩,
  ⟨(NQ.ofFrac 29038084517 723074380000), (NQ.ofFrac 29069302551 723074380000), 7, [
    selectedRow (.highPower5 1 2) [2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 9689767517 1084611570000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29069302551 3976909090000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 348308771621 3615371900000), (NQ.ofFrac 348308771621 3615371900000), (NQ.ofFrac 696653696961 3615371900000), (NQ.ofFrac 2155922414183 10846115700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29069302551 723074380000),
    selectedRow (.saturatedDouble 1 0 3 ⟨(NQ.ofFrac 841807965827 7230743800000), (NQ.ofFrac 841807965827 7230743800000), (NQ.ofFrac 420922059773 1807685950000), (NQ.ofFrac 420922059773 1807685950000)⟩) [0, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29069302551 1446148760000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 29069302551 2530760330000),
    selectedRow (.prefix 5) [5, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 14890882199 2892297520000)]⟩,
  ⟨(NQ.ofFrac 29069302551 723074380000), (NQ.ofFrac 5820104117 144614876000), 7, [
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 17460312351 795381818000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 348933132301 3615371900000), (NQ.ofFrac 348933132301 3615371900000), (NQ.ofFrac 697902418321 3615371900000), (NQ.ofFrac 2156546774863 10846115700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5820104117 144614876000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5820104117 506152066000),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5820104117 506152066000),
    selectedRow (.slot 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 75021949 103296340000)]⟩,
  ⟨(NQ.ofFrac 5820104117 144614876000), (NQ.ofFrac 79 1960), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1027 99960),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 237 10780),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 79 6860),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 6860),
    selectedRow (.slot 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8760783 20659268000)]⟩,
  ⟨(NQ.ofFrac 79 1960), (NQ.ofFrac 1470912693 36153719000), 6, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6373955003 614613223000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4412738079 198845454500),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1470912693 126538016500),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1470912693 126538016500)]⟩,
  ⟨(NQ.ofFrac 1470912693 36153719000), (NQ.ofFrac 3698782709 90384297500), 6, [
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 11096348127 497113636250),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 355912158481 3615371900000), (NQ.ofFrac 355912158481 3615371900000), (NQ.ofFrac 711860470681 3615371900000), (NQ.ofFrac 2163525801043 10846115700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3698782709 90384297500),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3698782709 316345041250),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3698782709 316345041250)]⟩,
  ⟨(NQ.ofFrac 3698782709 90384297500), (NQ.ofFrac 7440567371 180768595000), 6, [
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 22321702113 994227272500),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 359352314721 3615371900000), (NQ.ofFrac 359352314721 3615371900000), (NQ.ofFrac 718740783161 3615371900000), (NQ.ofFrac 722321985761 3615371900000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7440567371 180768595000),
    selectedRow (.quarter 1 4 4) [4, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7440567371 632690082500),
    selectedRow (.quarter 1 3 5) [3, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7440567371 632690082500)]⟩
]

end Erdos361.Certificates.Row1Middle
