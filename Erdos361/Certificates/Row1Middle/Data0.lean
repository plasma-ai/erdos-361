module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells0 : List ScaleCell := [
  ⟨(NQ.ofFrac 227911 10329634), (NQ.ofFrac 112987289 4958224320), 12, [
    selectedRow (.slot 0) [0] [] (NQ.ofFrac 1 1) (NQ.ofFrac 112987289 14378850528),
    selectedRow (.movingHalf 2 1 1) [1, 2, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 112987289 4545038960),
    selectedRow (.quarter 1 3 11) [3, 11] [] (NQ.ofFrac 1 1) (NQ.ofFrac 112987289 17353785120),
    selectedRow (.quarter 1 4 10) [4, 10] [] (NQ.ofFrac 1 1) (NQ.ofFrac 112987289 17353785120),
    selectedRow (.quarter 1 7 7) [7, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 112987289 17353785120),
    selectedRow (.quarter 1 6 8) [6, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 112987289 17353785120),
    selectedRow (.quarter 1 5 9) [5, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 112987289 17353785120)]⟩,
  ⟨(NQ.ofFrac 112987289 4958224320), (NQ.ofFrac 10931647 472211840), 12, [
    selectedRow (.movingHalf 2 0 2) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 32794941 1298582560),
    selectedRow (.quarter 1 5 9) [5, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10931647 1652741440),
    selectedRow (.quarter 1 7 7) [7, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 10931647 1652741440),
    selectedRow (.quarter 1 6 8) [6, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10931647 1652741440),
    selectedRow (.quarter 1 4 10) [4, 10] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10931647 1652741440),
    selectedRow (.prefix 11) [11] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3590009 3305482880)]⟩,
  ⟨(NQ.ofFrac 10931647 472211840), (NQ.ofFrac 79 3360), 12, [
    selectedRow (.movingHalf 1 0 3) [0, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 6160),
    selectedRow (.strongerFourth 7 27 2 1) [1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 6480),
    selectedRow (.quarter 1 5 9) [5, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 11760),
    selectedRow (.quarter 1 7 7) [7, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 79 11760),
    selectedRow (.quarter 1 6 8) [6, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 11760),
    selectedRow (.quarter 1 4 10) [4, 10] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 11760),
    selectedRow (.prefix 11) [11] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6541333 9916448640)]⟩,
  ⟨(NQ.ofFrac 79 3360), (NQ.ofFrac 237 9856), 11, [
    selectedRow (.movingHalf 1 0 3) [0, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 711 54208),
    selectedRow (.strongerFourth 10 39 2 1) [1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 395 32032),
    selectedRow (.quarter 2 5 8) [5, 6, 8, 9] [] (NQ.ofFrac 1 2) (NQ.ofFrac 237 17248),
    selectedRow (.quarter 2 6 7) [6, 7, 7, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 237 17248),
    selectedRow (.quarter 1 4 10) [4, 10] [] (NQ.ofFrac 1 2) (NQ.ofFrac 237 34496),
    selectedRow (.quarter 2 4 9) [4, 5, 9, 10] [] (NQ.ofFrac 1 2) (NQ.ofFrac 237 17248)]⟩,
  ⟨(NQ.ofFrac 237 9856), (NQ.ofFrac 1817 73920), 11, [
    selectedRow (.slot 0) [0] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1817 214368),
    selectedRow (.strongerFourth 13 51 2 1) [1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 23621 1884960),
    selectedRow (.quarter 1 3 10) [3, 10] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1817 258720),
    selectedRow (.quarter 1 5 8) [5, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1817 258720),
    selectedRow (.quarter 1 6 7) [6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1817 258720),
    selectedRow (.quarter 1 4 9) [4, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1817 258720)]⟩,
  ⟨(NQ.ofFrac 1817 73920), (NQ.ofFrac 3713 147840), 11, [
    selectedRow (.strongerFourth 13 51 2 1) [1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 48269 3769920),
    selectedRow (.movingHalf 1 0 3) [0, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3713 271040),
    selectedRow (.quarter 1 5 8) [5, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3713 517440),
    selectedRow (.quarter 1 6 7) [6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3713 517440),
    selectedRow (.quarter 1 4 9) [4, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3713 517440),
    selectedRow (.prefix 10) [10] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 53760)]⟩,
  ⟨(NQ.ofFrac 3713 147840), (NQ.ofFrac 79 3080), 11, [
    selectedRow (.strongerFourth 13 51 2 1) [1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1027 78540),
    selectedRow (.movingHalf 1 0 3) [0, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 237 16940),
    selectedRow (.quarter 1 5 8) [5, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 10780),
    selectedRow (.quarter 1 6 7) [6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 10780),
    selectedRow (.quarter 1 4 9) [4, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 10780),
    selectedRow (.prefix 10) [10] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 107520)]⟩,
  ⟨(NQ.ofFrac 79 3080), (NQ.ofFrac 1735657943 64929128000), 10, [
    selectedRow .word [1, 1, 1, 1] [] (NQ.ofFrac 1 4) (NQ.ofFrac 36854623853 1249885714000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 36854623853 2499771428000),
    selectedRow (.quarter 1 6 6) [6, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 877051859 113625974000),
    selectedRow (.quarter 1 5 7) [5, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 877051859 113625974000),
    selectedRow (.quarter 1 4 8) [4, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 877051859 113625974000),
    selectedRow (.quarter 1 3 9) [3, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 877051859 113625974000)]⟩,
  ⟨(NQ.ofFrac 1735657943 64929128000), (NQ.ofFrac 24791087003 909007792000), 10, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 74373261009 9999085712000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 74373261009 4999542856000),
    selectedRow (.quarter 1 6 6) [6, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 24791087003 3181527272000),
    selectedRow (.quarter 1 5 7) [5, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 24791087003 3181527272000),
    selectedRow (.quarter 1 4 8) [4, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 24791087003 3181527272000),
    selectedRow (.quarter 1 3 9) [3, 9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 24791087003 3181527272000)]⟩,
  ⟨(NQ.ofFrac 24791087003 909007792000), (NQ.ofFrac 50074049807 1818015584000), 10, [
    selectedRow (.sharpPower5 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 50074049807 8181070128000),
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 150222149421 19998171424000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 150222149421 9999085712000),
    selectedRow (.quarter 1 6 6) [6, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 50074049807 6363054544000),
    selectedRow (.quarter 1 5 7) [5, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 50074049807 6363054544000),
    selectedRow (.quarter 1 4 8) [4, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 50074049807 6363054544000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 855918557 727206233600)]⟩,
  ⟨(NQ.ofFrac 50074049807 1818015584000), (NQ.ofFrac 574612791 20659268000), 10, [
    selectedRow (.sharpPower5 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 191537597 30988902000),
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1723838373 227251948000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1723838373 113625974000),
    selectedRow (.quarter 1 6 6) [6, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 574612791 72307438000),
    selectedRow (.quarter 2 4 7) [4, 5, 7, 8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 574612791 36153719000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1869252593 1818015584000)]⟩,
  ⟨(NQ.ofFrac 574612791 20659268000), (NQ.ofFrac 5751292727 206592680000), 10, [
    selectedRow (.saturatedDouble 3 0 1 ⟨(NQ.ofFrac 91603397891 1032963400000), (NQ.ofFrac 91603397891 1032963400000), (NQ.ofFrac 22902140677 129120425000), (NQ.ofFrac 608064438623 3098890200000)⟩) [0, 1, 2, 1, 2, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 17253878181 413185360000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 17253878181 1136259740000),
    selectedRow (.order 2 3) [3] [2] (NQ.ofFrac 1 2) (NQ.ofFrac 0 1),
    selectedRow (.quarter 1 4 8) [4, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5751292727 723074380000),
    selectedRow (.quarter 2 4 7) [4, 5, 7, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5751292727 361537190000),
    selectedRow (.quarter 2 5 6) [5, 6, 6, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5751292727 361537190000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 35494667 41318536000)]⟩,
  ⟨(NQ.ofFrac 5751292727 206592680000), (NQ.ofFrac 719557193 25824085000), 10, [
    selectedRow (.saturatedDouble 3 0 1 ⟨(NQ.ofFrac 183490860717 2065926800000), (NQ.ofFrac 183490860717 2065926800000), (NQ.ofFrac 183501190351 1032963400000), (NQ.ofFrac 405470980727 2065926800000)⟩) [0, 1, 2, 1, 2, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 2158671579 51648170000),
    selectedRow (.saturatedDouble 1 0 4 ⟨(NQ.ofFrac 183490860717 2065926800000), (NQ.ofFrac 183490860717 2065926800000), (NQ.ofFrac 183501190351 1032963400000), (NQ.ofFrac 405470980727 2065926800000)⟩) [0, 4] [] (NQ.ofFrac 1 2) (NQ.ofFrac 719557193 51648170000),
    selectedRow (.quarter 2 4 7) [4, 5, 7, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 719557193 45192148750),
    selectedRow (.quarter 2 5 6) [5, 6, 6, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 719557193 45192148750),
    selectedRow (.quarter 1 3 8) [3, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 52410035347 5784595040000),
    selectedRow (.prefix 9) [9] [] (NQ.ofFrac 1 1) (NQ.ofFrac 704728523 826370720000)]⟩
]

end Erdos361.Certificates.Row1Middle
