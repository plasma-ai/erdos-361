module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells2 : List ScaleCell := [
  ⟨(NQ.ofFrac 3110645537 103296340000), (NQ.ofFrac 3120975171 103296340000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 2784911163 32280106250), (NQ.ofFrac 2784911163 32280106250), (NQ.ofFrac 89122322033 516481700000), (NQ.ofFrac 50464849829 258240850000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3120975171 103296340000),
    selectedRow (.quarter 2 4 6) [4, 5, 6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3120975171 180768595000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1148514667 826370720000)]⟩,
  ⟨(NQ.ofFrac 3120975171 103296340000), (NQ.ofFrac 626260961 20659268000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 22408409729 258240850000), (NQ.ofFrac 22408409729 258240850000), (NQ.ofFrac 89638803733 516481700000), (NQ.ofFrac 18940458739 96840318750)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 626260961 20659268000),
    selectedRow (.quarter 2 4 6) [4, 5, 6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 626260961 36153719000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1055547961 826370720000)]⟩,
  ⟨(NQ.ofFrac 626260961 20659268000), (NQ.ofFrac 3141634439 103296340000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 11268765077 129120425000), (NQ.ofFrac 11268765077 129120425000), (NQ.ofFrac 90155285433 516481700000), (NQ.ofFrac 151652790337 774722550000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3141634439 103296340000),
    selectedRow (.quarter 2 4 6) [4, 5, 6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3141634439 180768595000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 192516251 165274144000)]⟩,
  ⟨(NQ.ofFrac 3141634439 103296340000), (NQ.ofFrac 3151964073 103296340000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 22666650579 258240850000), (NQ.ofFrac 22666650579 258240850000), (NQ.ofFrac 90671767133 516481700000), (NQ.ofFrac 25296985127 129120425000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3151964073 103296340000),
    selectedRow (.quarter 2 4 6) [4, 5, 6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3151964073 180768595000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 869614549 826370720000)]⟩,
  ⟨(NQ.ofFrac 3151964073 103296340000), (NQ.ofFrac 3162293707 103296340000), 9, [
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 5698942751 64560212500), (NQ.ofFrac 5698942751 64560212500), (NQ.ofFrac 91188248833 516481700000), (NQ.ofFrac 151911031187 774722550000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3162293707 103296340000),
    selectedRow (.quarter 2 4 6) [4, 5, 6, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3162293707 180768595000),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 873741781 929667060000)]⟩,
  ⟨(NQ.ofFrac 3162293707 103296340000), (NQ.ofFrac 3172623341 103296340000), 9, [
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 842752879 929667060000),
    selectedRow (.saturatedDouble 2 0 2 ⟨(NQ.ofFrac 22924891429 258240850000), (NQ.ofFrac 22924891429 258240850000), (NQ.ofFrac 91704730533 516481700000), (NQ.ofFrac 38010037903 193680637500)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3172623341 103296340000),
    selectedRow (.quarter 1 5 5) [5, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 864854349 93299920000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 864854349 93299920000),
    selectedRow (.quarter 1 4 7) [4, 7] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3172623341 361537190000),
    selectedRow (.prefix 6) [6, 7, 8] [] (NQ.ofFrac 1 2) (NQ.ofFrac 7008268551 826370720000)]⟩,
  ⟨(NQ.ofFrac 3172623341 103296340000), (NQ.ofFrac 127318119 4131853600), 9, [
    selectedRow (.quarter 1 3 7) [3, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 127318119 14461487600),
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 381954357 45450389600),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 381954357 22725194800),
    selectedRow (.quarter 1 5 5) [5, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 127318119 14461487600),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 127318119 14461487600),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 811763977 929667060000)]⟩,
  ⟨(NQ.ofFrac 127318119 4131853600), (NQ.ofFrac 79 2520), 9, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 9240),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 4620),
    selectedRow (.quarter 1 5 5) [5, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 79 8820),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 8820),
    selectedRow (.quarter 1 3 7) [3, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 8820),
    selectedRow (.prefix 8) [8] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5967481 4131853600)]⟩,
  ⟨(NQ.ofFrac 79 2520), (NQ.ofFrac 6034748569 185933412000), 8, [
    selectedRow (.ordinaryFourth 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6034748569 681755844000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6034748569 340877922000),
    selectedRow (.quarter 1 5 5) [5, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 6034748569 650766942000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6034748569 650766942000),
    selectedRow (.quarter 1 3 7) [3, 7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6034748569 650766942000)]⟩,
  ⟨(NQ.ofFrac 6034748569 185933412000), (NQ.ofFrac 12275380807 371866824000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 202114748999 1549445100000), (NQ.ofFrac 202114748999 1549445100000), (NQ.ofFrac 404244992449 1549445100000), (NQ.ofFrac 404244992449 1549445100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 12275380807 371866824000),
    selectedRow (.quarter 1 5 5) [5, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 12275380807 1301533884000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 12275380807 1301533884000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 149349841 53123832000)]⟩,
  ⟨(NQ.ofFrac 12275380807 371866824000), (NQ.ofFrac 24756645283 743733648000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 51815460181 387361275000), (NQ.ofFrac 51815460181 387361275000), (NQ.ofFrac 414539175899 1549445100000), (NQ.ofFrac 414539175899 1549445100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 24756645283 743733648000),
    selectedRow (.quarter 1 5 5) [5, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 24756645283 2603067768000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 24756645283 2603067768000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 419782609 185933412000)]⟩,
  ⟨(NQ.ofFrac 24756645283 743733648000), (NQ.ofFrac 346701791 10329634000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 419670773173 3098890200000), (NQ.ofFrac 419670773173 3098890200000), (NQ.ofFrac 52460783453 193680637500), (NQ.ofFrac 52460783453 193680637500)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 346701791 10329634000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 346701791 36153719000),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 346701791 18076859500),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1473246767 743733648000)]⟩,
  ⟨(NQ.ofFrac 346701791 10329634000), (NQ.ofFrac 3472182727 103296340000), 8, [
    selectedRow (.saturatedFourth 4 0 ⟨(NQ.ofFrac 10114711069 73783100000), (NQ.ofFrac 10114711069 73783100000), (NQ.ofFrac 20230159969 73783100000), (NQ.ofFrac 20230159969 73783100000)⟩) [0, 1, 2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3472182727 103296340000),
    selectedRow (.quarter 1 4 6) [4, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3472182727 361537190000),
    selectedRow (.quarter 2 4 5) [4, 5, 5, 6] [] (NQ.ofFrac 1 2) (NQ.ofFrac 3472182727 180768595000),
    selectedRow (.prefix 7) [7] [] (NQ.ofFrac 1 1) (NQ.ofFrac 70409061 41318536000)]⟩
]

end Erdos361.Certificates.Row1Middle
