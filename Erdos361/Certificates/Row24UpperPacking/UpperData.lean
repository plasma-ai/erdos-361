module

public import Erdos361.Certificates.Row24UpperPacking.Cells
public import Erdos361.Certificates.Row24UpperPacking.Geometry

/-! # Exact score and geometry data for the 84 upper packing cells -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

def upperProofs0 : List Proof := [
  .empty [(1, 30240 / 253), (6, 15120 / 253), (9, 30240 / 253)]]

theorem upperCell0_geometry : (cells[0]!).checkGeometry = true := by
  decide +kernel

theorem upperCell0_score : (cells[0]!).checkReduced upperProofs0 = true := by
  decide +kernel

def upperProofs1 : List Proof := [
  .empty [(1, 30240 / 253), (6, 15120 / 253), (9, 30240 / 253)]]

theorem upperCell1_geometry : (cells[1]!).checkGeometry = true := by
  decide +kernel

theorem upperCell1_score : (cells[1]!).checkReduced upperProofs1 = true := by
  decide +kernel

def upperProofs2 : List Proof := [
  .empty [(1, 30240 / 253), (6, 15120 / 253), (9, 30240 / 253)],
  .empty [(1, 30240 / 253), (2, 20160 / 2507), (7, 322560 / 2507), (8, 322560 / 2507)],
  .empty [(1, 30240 / 253), (2, 20160 / 2507), (7, 322560 / 2507), (9, 322560 / 2507)],
  .empty [(1, 30240 / 253), (2, 20160 / 2507), (7, 322560 / 2507), (8, 322560 / 2507)],
  .empty [(1, 30240 / 253), (2, 20160 / 2507), (7, 322560 / 2507), (9, 322560 / 2507)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (9, 48384 / 55)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (10, 48384 / 55)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (9, 48384 / 55)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (10, 48384 / 55)]]

theorem upperCell2_geometry : (cells[2]!).checkGeometry = true := by
  decide +kernel

theorem upperCell2_score : (cells[2]!).checkReduced upperProofs2 = true := by
  decide +kernel

def upperProofs3 : List Proof := [
  .empty [(1, 30240 / 253), (6, 15120 / 253), (9, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (10, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (10, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (10, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (10, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (9, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (10, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (10, 30240 / 253)],
  .empty [(1, 30240 / 253), (6, 15120 / 253), (10, 30240 / 253)],
  .empty [(1, 30240 / 253), (2, 2016 / 253), (7, 32256 / 253), (8, 32256 / 253)],
  .empty [(1, 30240 / 253), (2, 2016 / 253), (7, 32256 / 253), (9, 32256 / 253)],
  .empty [(1, 30240 / 253), (2, 2016 / 253), (7, 32256 / 253), (9, 32256 / 253)],
  .empty [(1, 30240 / 253), (2, 2016 / 253), (7, 32256 / 253), (9, 32256 / 253)],
  .empty [(1, 30240 / 253), (2, 2016 / 253), (7, 32256 / 253), (9, 32256 / 253)],
  .empty [(1, 30240 / 253), (2, 2016 / 253), (7, 32256 / 253), (9, 32256 / 253)],
  .empty [(1, 30240 / 253), (2, 2016 / 253), (7, 32256 / 253), (9, 32256 / 253)],
  .empty [(1, 30240 / 253), (2, 5040 / 253), (7, 52920 / 253), (9, 35280 / 253)],
  .empty [(1, 30240 / 253), (2, 5040 / 253), (7, 52920 / 253), (9, 35280 / 253)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (10, 48384 / 55)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (10, 48384 / 55)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (10, 48384 / 55)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (10, 48384 / 55)],
  .empty [(1, 102816 / 121), (7, 48384 / 55), (10, 48384 / 55)]]

theorem upperCell3_geometry : (cells[3]!).checkGeometry = true := by
  decide +kernel

theorem upperCell3_score : (cells[3]!).checkReduced upperProofs3 = true := by
  decide +kernel

def upperProofs4 : List Proof := [
  .empty [(1, 15120 / 121), (6, 7560 / 121), (9, 15120 / 121)]]

theorem upperCell4_geometry : (cells[4]!).checkGeometry = true := by
  decide +kernel

theorem upperCell4_score : (cells[4]!).checkReduced upperProofs4 = true := by
  decide +kernel

def upperProofs5 : List Proof := [
  .empty [(1, 15120 / 121), (6, 7560 / 121), (9, 15120 / 121)]]

theorem upperCell5_geometry : (cells[5]!).checkGeometry = true := by
  decide +kernel

theorem upperCell5_score : (cells[5]!).checkReduced upperProofs5 = true := by
  decide +kernel

def upperProofs6 : List Proof := [
  .empty [(1, 15120 / 121), (6, 7560 / 121), (9, 15120 / 121)],
  .empty [(1, 15120 / 121), (2, 10080 / 1199), (7, 161280 / 1199), (8, 161280 / 1199)],
  .empty [(1, 15120 / 121), (2, 10080 / 1199), (7, 161280 / 1199), (9, 161280 / 1199)],
  .empty [(1, 15120 / 121), (2, 10080 / 1199), (7, 161280 / 1199), (8, 161280 / 1199)],
  .empty [(1, 15120 / 121), (2, 10080 / 1199), (7, 161280 / 1199), (9, 161280 / 1199)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (9, 24192 / 19)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (10, 24192 / 19)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (10, 24192 / 19)]]

theorem upperCell6_geometry : (cells[6]!).checkGeometry = true := by
  decide +kernel

theorem upperCell6_score : (cells[6]!).checkReduced upperProofs6 = true := by
  decide +kernel

def upperProofs7 : List Proof := [
  .empty [(1, 15120 / 121), (6, 7560 / 121), (9, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (10, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (10, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (10, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (10, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (9, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (10, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (10, 15120 / 121)],
  .empty [(1, 15120 / 121), (6, 7560 / 121), (10, 15120 / 121)],
  .empty [(1, 15120 / 121), (2, 1008 / 121), (7, 16128 / 121), (8, 16128 / 121)],
  .empty [(1, 15120 / 121), (2, 1008 / 121), (7, 16128 / 121), (9, 16128 / 121)],
  .empty [(1, 15120 / 121), (2, 1008 / 121), (7, 16128 / 121), (9, 16128 / 121)],
  .empty [(1, 15120 / 121), (2, 1008 / 121), (7, 16128 / 121), (9, 16128 / 121)],
  .empty [(1, 15120 / 121), (2, 1008 / 121), (7, 16128 / 121), (9, 16128 / 121)],
  .empty [(1, 15120 / 121), (2, 1008 / 121), (7, 16128 / 121), (9, 16128 / 121)],
  .empty [(1, 15120 / 121), (2, 1008 / 121), (7, 16128 / 121), (9, 16128 / 121)],
  .empty [(1, 15120 / 121), (2, 2520 / 121), (7, 26460 / 121), (9, 17640 / 121)],
  .empty [(1, 15120 / 121), (2, 2520 / 121), (7, 26460 / 121), (9, 17640 / 121)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (10, 24192 / 19)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (10, 24192 / 19)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (10, 24192 / 19)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (10, 24192 / 19)],
  .empty [(1, 257040 / 209), (7, 24192 / 19), (10, 24192 / 19)]]

theorem upperCell7_geometry : (cells[7]!).checkGeometry = true := by
  decide +kernel

theorem upperCell7_score : (cells[7]!).checkReduced upperProofs7 = true := by
  decide +kernel

def upperProofs8 : List Proof := [
  .empty [(1, 1440 / 11), (6, 720 / 11), (9, 1440 / 11)]]

theorem upperCell8_geometry : (cells[8]!).checkGeometry = true := by
  decide +kernel

theorem upperCell8_score : (cells[8]!).checkReduced upperProofs8 = true := by
  decide +kernel

def upperProofs9 : List Proof := [
  .empty [(1, 1440 / 11), (6, 720 / 11), (9, 1440 / 11)]]

theorem upperCell9_geometry : (cells[9]!).checkGeometry = true := by
  decide +kernel

theorem upperCell9_score : (cells[9]!).checkReduced upperProofs9 = true := by
  decide +kernel

def upperProofs10 : List Proof := [
  .empty [(1, 1440 / 11), (6, 720 / 11), (9, 1440 / 11)],
  .empty [(1, 1440 / 11), (2, 960 / 109), (7, 15360 / 109), (8, 15360 / 109)],
  .empty [(1, 1440 / 11), (2, 960 / 109), (7, 15360 / 109), (9, 15360 / 109)],
  .empty [(1, 1440 / 11), (2, 960 / 109), (7, 15360 / 109), (8, 15360 / 109)],
  .empty [(1, 1440 / 11), (2, 960 / 109), (7, 15360 / 109), (9, 15360 / 109)],
  .empty [(1, 24480 / 11), (7, 2304), (10, 2304)],
  .empty [(1, 24480 / 11), (7, 2304), (10, 2304)]]

theorem upperCell10_geometry : (cells[10]!).checkGeometry = true := by
  decide +kernel

theorem upperCell10_score : (cells[10]!).checkReduced upperProofs10 = true := by
  decide +kernel

def upperProofs11 : List Proof := [
  .empty [(1, 1440 / 11), (6, 720 / 11), (9, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (10, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (10, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (10, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (10, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (9, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (10, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (10, 1440 / 11)],
  .empty [(1, 1440 / 11), (6, 720 / 11), (10, 1440 / 11)],
  .empty [(1, 1440 / 11), (2, 96 / 11), (7, 1536 / 11), (8, 1536 / 11)],
  .empty [(1, 1440 / 11), (2, 96 / 11), (7, 1536 / 11), (9, 1536 / 11)],
  .empty [(1, 1440 / 11), (2, 96 / 11), (7, 1536 / 11), (9, 1536 / 11)],
  .empty [(1, 1440 / 11), (2, 96 / 11), (7, 1536 / 11), (9, 1536 / 11)],
  .empty [(1, 1440 / 11), (2, 96 / 11), (7, 1536 / 11), (9, 1536 / 11)],
  .empty [(1, 1440 / 11), (2, 96 / 11), (7, 1536 / 11), (9, 1536 / 11)],
  .empty [(1, 1440 / 11), (2, 240 / 11), (7, 2520 / 11), (9, 1680 / 11)],
  .empty [(1, 24480 / 11), (7, 2304), (10, 2304)],
  .empty [(1, 24480 / 11), (7, 2304), (10, 2304)],
  .empty [(1, 24480 / 11), (7, 2304), (10, 2304)]]

theorem upperCell11_geometry : (cells[11]!).checkGeometry = true := by
  decide +kernel

theorem upperCell11_score : (cells[11]!).checkReduced upperProofs11 = true := by
  decide +kernel

def upperProofs12 : List Proof := [
  .empty [(1, 1512 / 11), (6, 756 / 11), (9, 1512 / 11)]]

theorem upperCell12_geometry : (cells[12]!).checkGeometry = true := by
  decide +kernel

theorem upperCell12_score : (cells[12]!).checkReduced upperProofs12 = true := by
  decide +kernel

def upperProofs13 : List Proof := [
  .empty [(1, 1512 / 11), (6, 756 / 11), (9, 1512 / 11)]]

theorem upperCell13_geometry : (cells[13]!).checkGeometry = true := by
  decide +kernel

theorem upperCell13_score : (cells[13]!).checkReduced upperProofs13 = true := by
  decide +kernel

def upperProofs14 : List Proof := [
  .empty [(1, 1512 / 11), (6, 756 / 11), (9, 1512 / 11)],
  .empty [(1, 1512 / 11), (2, 1008 / 109), (7, 16128 / 109), (8, 16128 / 109)],
  .empty [(1, 1512 / 11), (2, 1008 / 109), (7, 16128 / 109), (9, 16128 / 109)],
  .empty [(1, 1512 / 11), (2, 1008 / 109), (7, 16128 / 109), (9, 16128 / 109)],
  .empty [(1, 128520 / 11), (7, 12096), (10, 12096)],
  .empty [(1, 128520 / 11), (7, 12096), (10, 12096)]]

theorem upperCell14_geometry : (cells[14]!).checkGeometry = true := by
  decide +kernel

theorem upperCell14_score : (cells[14]!).checkReduced upperProofs14 = true := by
  decide +kernel

def upperProofs15 : List Proof := [
  .empty [(1, 1512 / 11), (6, 756 / 11), (9, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (10, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (10, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (10, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (10, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (9, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (10, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (10, 1512 / 11)],
  .empty [(1, 1512 / 11), (6, 756 / 11), (10, 1512 / 11)],
  .empty [(1, 1512 / 11), (2, 504 / 55), (7, 8064 / 55), (9, 8064 / 55)],
  .empty [(1, 1512 / 11), (2, 504 / 55), (7, 8064 / 55), (9, 8064 / 55)],
  .empty [(1, 1512 / 11), (2, 504 / 55), (7, 8064 / 55), (9, 8064 / 55)],
  .empty [(1, 1512 / 11), (2, 504 / 55), (7, 8064 / 55), (9, 8064 / 55)],
  .empty [(1, 1512 / 11), (2, 504 / 55), (7, 8064 / 55), (9, 8064 / 55)],
  .empty [(1, 1512 / 11), (2, 252 / 11), (7, 2646 / 11), (9, 1764 / 11)],
  .empty [(1, 128520 / 11), (7, 12096), (10, 12096)],
  .empty [(1, 128520 / 11), (7, 12096), (10, 12096)],
  .empty [(1, 128520 / 11), (7, 12096), (10, 12096)]]

theorem upperCell15_geometry : (cells[15]!).checkGeometry = true := by
  decide +kernel

theorem upperCell15_score : (cells[15]!).checkReduced upperProofs15 = true := by
  decide +kernel

def upperProofs16 : List Proof := [
  .empty [(1, 30240 / 209), (6, 15120 / 209), (9, 30240 / 209)]]

theorem upperCell16_geometry : (cells[16]!).checkGeometry = true := by
  decide +kernel

theorem upperCell16_score : (cells[16]!).checkReduced upperProofs16 = true := by
  decide +kernel

def upperProofs17 : List Proof := [
  .empty [(1, 30240 / 209), (6, 15120 / 209), (9, 30240 / 209)]]

theorem upperCell17_geometry : (cells[17]!).checkGeometry = true := by
  decide +kernel

theorem upperCell17_score : (cells[17]!).checkReduced upperProofs17 = true := by
  decide +kernel

def upperProofs18 : List Proof := [
  .empty [(1, 30240 / 209), (6, 15120 / 209), (9, 30240 / 209)],
  .empty [(1, 30240 / 209), (2, 20160 / 2071), (7, 322560 / 2071), (8, 322560 / 2071)],
  .empty [(1, 30240 / 209), (2, 20160 / 2071), (7, 322560 / 2071), (9, 322560 / 2071)],
  .empty [(1, 30240 / 209), (2, 20160 / 2071), (7, 322560 / 2071), (9, 322560 / 2071)],
  .empty [(1, 30240 / 209), (2, 20160 / 209), (9, 45696 / 209), (10, 45696 / 209)]]

theorem upperCell18_geometry : (cells[18]!).checkGeometry = true := by
  decide +kernel

theorem upperCell18_score : (cells[18]!).checkReduced upperProofs18 = true := by
  decide +kernel

def upperProofs19 : List Proof := [
  .empty [(1, 30240 / 209), (6, 15120 / 209), (9, 30240 / 209)],
  .empty [(1, 30240 / 209), (6, 15120 / 209), (10, 30240 / 209)],
  .empty [(1, 30240 / 209), (6, 15120 / 209), (10, 30240 / 209)],
  .empty [(1, 30240 / 209), (6, 15120 / 209), (10, 30240 / 209)],
  .empty [(1, 30240 / 209), (6, 15120 / 209), (9, 30240 / 209)],
  .empty [(1, 30240 / 209), (6, 15120 / 209), (10, 30240 / 209)],
  .empty [(1, 30240 / 209), (6, 15120 / 209), (10, 30240 / 209)],
  .empty [(1, 30240 / 209), (6, 15120 / 209), (10, 30240 / 209)],
  .empty [(1, 30240 / 209), (2, 2016 / 209), (7, 32256 / 209), (9, 32256 / 209)],
  .empty [(1, 30240 / 209), (2, 2016 / 209), (7, 32256 / 209), (9, 32256 / 209)],
  .empty [(1, 30240 / 209), (2, 2016 / 209), (7, 32256 / 209), (9, 32256 / 209)],
  .empty [(1, 30240 / 209), (2, 2016 / 209), (7, 32256 / 209), (9, 32256 / 209)],
  .empty [(1, 30240 / 209), (2, 2016 / 209), (7, 32256 / 209), (9, 32256 / 209)],
  .empty [(1, 30240 / 209), (2, 720 / 19), (9, 3168 / 19), (10, 3168 / 19)],
  .empty [(1, 30240 / 209), (2, 4032 / 95), (9, 16128 / 95), (10, 16128 / 95)],
  .empty [(1, 30240 / 209), (2, 720 / 19), (9, 3168 / 19), (10, 3168 / 19)]]

theorem upperCell19_geometry : (cells[19]!).checkGeometry = true := by
  decide +kernel

theorem upperCell19_score : (cells[19]!).checkReduced upperProofs19 = true := by
  decide +kernel

def upperProofs20 : List Proof := [
  .empty [(1, 1680 / 11), (6, 840 / 11), (9, 1680 / 11)]]

theorem upperCell20_geometry : (cells[20]!).checkGeometry = true := by
  decide +kernel

theorem upperCell20_score : (cells[20]!).checkReduced upperProofs20 = true := by
  decide +kernel

def upperProofs21 : List Proof := [
  .empty [(1, 1680 / 11), (6, 840 / 11), (9, 1680 / 11)]]

theorem upperCell21_geometry : (cells[21]!).checkGeometry = true := by
  decide +kernel

theorem upperCell21_score : (cells[21]!).checkReduced upperProofs21 = true := by
  decide +kernel

def upperProofs22 : List Proof := [
  .empty [(1, 1680 / 11), (6, 840 / 11), (9, 1680 / 11)],
  .empty [(1, 1680 / 11), (2, 1120 / 109), (7, 17920 / 109), (9, 17920 / 109)],
  .empty [(1, 1680 / 11), (2, 1120 / 109), (7, 17920 / 109), (9, 17920 / 109)]]

theorem upperCell22_geometry : (cells[22]!).checkGeometry = true := by
  decide +kernel

theorem upperCell22_score : (cells[22]!).checkReduced upperProofs22 = true := by
  decide +kernel

def upperProofs23 : List Proof := [
  .empty [(1, 1680 / 11), (6, 840 / 11), (9, 1680 / 11)],
  .empty [(1, 1680 / 11), (6, 840 / 11), (10, 1680 / 11)],
  .empty [(1, 1680 / 11), (6, 840 / 11), (10, 1680 / 11)],
  .empty [(1, 1680 / 11), (6, 840 / 11), (10, 1680 / 11)],
  .empty [(1, 1680 / 11), (6, 840 / 11), (9, 1680 / 11)],
  .empty [(1, 1680 / 11), (6, 840 / 11), (10, 1680 / 11)],
  .empty [(1, 1680 / 11), (6, 840 / 11), (10, 1680 / 11)],
  .empty [(1, 1680 / 11), (6, 840 / 11), (10, 1680 / 11)],
  .empty [(1, 1680 / 11), (2, 112 / 11), (7, 1792 / 11), (9, 1792 / 11)],
  .empty [(1, 1680 / 11), (2, 112 / 11), (7, 1792 / 11), (9, 1792 / 11)],
  .empty [(1, 1680 / 11), (2, 112 / 11), (7, 1792 / 11), (9, 1792 / 11)],
  .empty [(1, 1680 / 11), (2, 40), (9, 176), (10, 176)],
  .empty [(1, 1680 / 11), (2, 40), (9, 176), (10, 176)]]

theorem upperCell23_geometry : (cells[23]!).checkGeometry = true := by
  decide +kernel

theorem upperCell23_score : (cells[23]!).checkReduced upperProofs23 = true := by
  decide +kernel

def upperProofs24 : List Proof := [
  .empty [(1, 30240 / 187), (6, 15120 / 187), (9, 30240 / 187)]]

theorem upperCell24_geometry : (cells[24]!).checkGeometry = true := by
  decide +kernel

theorem upperCell24_score : (cells[24]!).checkReduced upperProofs24 = true := by
  decide +kernel

def upperProofs25 : List Proof := [
  .empty [(1, 30240 / 187), (6, 15120 / 187), (9, 30240 / 187)]]

theorem upperCell25_geometry : (cells[25]!).checkGeometry = true := by
  decide +kernel

theorem upperCell25_score : (cells[25]!).checkReduced upperProofs25 = true := by
  decide +kernel

def upperProofs26 : List Proof := [
  .empty [(1, 30240 / 187), (6, 15120 / 187), (9, 30240 / 187)],
  .empty [(1, 30240 / 187), (2, 20160 / 1853), (7, 322560 / 1853), (9, 322560 / 1853)]]

theorem upperCell26_geometry : (cells[26]!).checkGeometry = true := by
  decide +kernel

theorem upperCell26_score : (cells[26]!).checkReduced upperProofs26 = true := by
  decide +kernel

def upperProofs27 : List Proof := [
  .empty [(1, 30240 / 187), (6, 15120 / 187), (9, 30240 / 187)],
  .empty [(1, 30240 / 187), (6, 15120 / 187), (10, 30240 / 187)],
  .empty [(1, 30240 / 187), (6, 15120 / 187), (10, 30240 / 187)],
  .empty [(1, 30240 / 187), (6, 15120 / 187), (9, 30240 / 187)],
  .empty [(1, 30240 / 187), (6, 15120 / 187), (10, 30240 / 187)],
  .empty [(1, 30240 / 187), (6, 15120 / 187), (10, 30240 / 187)],
  .empty [(1, 30240 / 187), (6, 15120 / 187), (10, 30240 / 187)],
  .empty [(1, 30240 / 187), (2, 2016 / 187), (7, 32256 / 187), (9, 32256 / 187)],
  .empty [(1, 30240 / 187), (2, 2016 / 187), (7, 32256 / 187), (9, 32256 / 187)],
  .empty [(1, 30240 / 187), (2, 2016 / 187), (7, 32256 / 187), (9, 32256 / 187)],
  .empty [(1, 30240 / 187), (2, 720 / 17), (9, 3168 / 17), (10, 3168 / 17)],
  .empty [(1, 30240 / 187), (2, 720 / 17), (9, 3168 / 17), (10, 3168 / 17)]]

theorem upperCell27_geometry : (cells[27]!).checkGeometry = true := by
  decide +kernel

theorem upperCell27_score : (cells[27]!).checkReduced upperProofs27 = true := by
  decide +kernel

def upperProofs28 : List Proof := [
  .empty [(1, 1890 / 11), (6, 945 / 11), (9, 1890 / 11)]]

theorem upperCell28_geometry : (cells[28]!).checkGeometry = true := by
  decide +kernel

theorem upperCell28_score : (cells[28]!).checkReduced upperProofs28 = true := by
  decide +kernel

def upperProofs29 : List Proof := [
  .empty [(1, 1890 / 11), (6, 945 / 11), (9, 1890 / 11)],
  .empty [(1, 1890 / 11), (2, 35 / 3), (7, 560 / 3), (8, 560 / 3)],
  .empty [(1, 1890 / 11), (2, 35 / 3), (7, 560 / 3), (9, 560 / 3)],
  .empty [(1, 1890 / 11), (2, 35 / 3), (7, 560 / 3), (8, 560 / 3)],
  .empty [(1, 1890 / 11), (2, 35 / 3), (7, 560 / 3), (9, 560 / 3)],
  .empty [(1, 1890 / 11), (2, 126), (9, 1428 / 5), (10, 1428 / 5)],
  .empty [(1, 1890 / 11), (2, 126), (9, 1428 / 5), (10, 1428 / 5)]]

theorem upperCell29_geometry : (cells[29]!).checkGeometry = true := by
  decide +kernel

theorem upperCell29_score : (cells[29]!).checkReduced upperProofs29 = true := by
  decide +kernel

def upperProofs30 : List Proof := [
  .empty [(1, 1890 / 11), (6, 945 / 11), (9, 1890 / 11)],
  .empty [(1, 1890 / 11), (6, 945 / 11), (10, 1890 / 11)],
  .empty [(1, 1890 / 11), (6, 945 / 11), (10, 1890 / 11)],
  .empty [(1, 1890 / 11), (6, 945 / 11), (9, 1890 / 11)],
  .empty [(1, 1890 / 11), (6, 945 / 11), (10, 1890 / 11)],
  .empty [(1, 1890 / 11), (6, 945 / 11), (10, 1890 / 11)],
  .empty [(1, 1890 / 11), (6, 945 / 11), (10, 1890 / 11)],
  .empty [(1, 1890 / 11), (2, 126 / 11), (7, 2016 / 11), (9, 2016 / 11)],
  .empty [(1, 1890 / 11), (2, 126 / 11), (7, 2016 / 11), (9, 2016 / 11)],
  .empty [(1, 1890 / 11), (2, 126 / 11), (7, 2016 / 11), (9, 2016 / 11)],
  .empty [(1, 1890 / 11), (2, 45), (9, 198), (10, 198)],
  .empty [(1, 1890 / 11), (2, 45), (9, 198), (10, 198)]]

theorem upperCell30_geometry : (cells[30]!).checkGeometry = true := by
  decide +kernel

theorem upperCell30_score : (cells[30]!).checkReduced upperProofs30 = true := by
  decide +kernel

def upperProofs31 : List Proof := [
  .empty [(1, 5040 / 29), (6, 2520 / 29), (9, 5040 / 29)]]

theorem upperCell31_geometry : (cells[31]!).checkGeometry = true := by
  decide +kernel

theorem upperCell31_score : (cells[31]!).checkReduced upperProofs31 = true := by
  decide +kernel

def upperProofs32 : List Proof := [
  .empty [(1, 5040 / 29), (6, 2520 / 29), (9, 5040 / 29)],
  .empty [(1, 5040 / 29), (2, 3080 / 261), (7, 49280 / 261), (8, 49280 / 261)],
  .empty [(1, 5040 / 29), (2, 3080 / 261), (7, 49280 / 261), (9, 49280 / 261)],
  .empty [(1, 5040 / 29), (2, 3080 / 261), (7, 49280 / 261), (9, 49280 / 261)]]

theorem upperCell32_geometry : (cells[32]!).checkGeometry = true := by
  decide +kernel

theorem upperCell32_score : (cells[32]!).checkReduced upperProofs32 = true := by
  decide +kernel

def upperProofs33 : List Proof := [
  .empty [(1, 5040 / 29), (6, 2520 / 29), (10, 5040 / 29)],
  .empty [(1, 5040 / 29), (6, 2520 / 29), (9, 5040 / 29)],
  .empty [(1, 5040 / 29), (6, 2520 / 29), (10, 5040 / 29)],
  .empty [(1, 5040 / 29), (6, 2520 / 29), (10, 5040 / 29)],
  .empty [(1, 5040 / 29), (2, 336 / 29), (7, 5376 / 29), (9, 5376 / 29)],
  .empty [(1, 5040 / 29), (2, 336 / 29), (7, 5376 / 29), (9, 5376 / 29)],
  .empty [(1, 5040 / 29), (2, 1320 / 29), (9, 5808 / 29), (10, 5808 / 29)]]

theorem upperCell33_geometry : (cells[33]!).checkGeometry = true := by
  decide +kernel

theorem upperCell33_score : (cells[33]!).checkReduced upperProofs33 = true := by
  decide +kernel

def upperProofs34 : List Proof := [
  .empty [(1, 5040 / 11), (6, 2520 / 11), (9, 5040 / 11)]]

theorem upperCell34_geometry : (cells[34]!).checkGeometry = true := by
  decide +kernel

theorem upperCell34_score : (cells[34]!).checkReduced upperProofs34 = true := by
  decide +kernel

theorem upperCell35_geometry : (cells[35]!).checkGeometry = true := by
  decide +kernel

theorem upperCell35_score : (cells[35]!).checkReduced [] = true := by
  decide +kernel

def upperProofs36 : List Proof := [
  .empty [(1, 6048 / 11), (6, 3024 / 11), (9, 6048 / 11)]]

theorem upperCell36_geometry : (cells[36]!).checkGeometry = true := by
  decide +kernel

theorem upperCell36_score : (cells[36]!).checkReduced upperProofs36 = true := by
  decide +kernel

def upperProofs37 : List Proof := [
  .empty [(1, 6048 / 11), (6, 3024 / 11), (9, 6048 / 11)]]

theorem upperCell37_geometry : (cells[37]!).checkGeometry = true := by
  decide +kernel

theorem upperCell37_score : (cells[37]!).checkReduced upperProofs37 = true := by
  decide +kernel

def upperProofs38 : List Proof := [
  .empty [(1, 7560 / 11), (6, 3780 / 11), (9, 7560 / 11)]]

theorem upperCell38_geometry : (cells[38]!).checkGeometry = true := by
  decide +kernel

theorem upperCell38_score : (cells[38]!).checkReduced upperProofs38 = true := by
  decide +kernel

def upperProofs39 : List Proof := [
  .empty [(1, 7560 / 11), (6, 3780 / 11), (9, 7560 / 11)]]

theorem upperCell39_geometry : (cells[39]!).checkGeometry = true := by
  decide +kernel

theorem upperCell39_score : (cells[39]!).checkReduced upperProofs39 = true := by
  decide +kernel

def upperProofs40 : List Proof := [
  .empty [(1, 8064 / 11), (6, 4032 / 11), (9, 8064 / 11)]]

theorem upperCell40_geometry : (cells[40]!).checkGeometry = true := by
  decide +kernel

theorem upperCell40_score : (cells[40]!).checkReduced upperProofs40 = true := by
  decide +kernel

def upperProofs41 : List Proof := [
  .empty [(1, 8640 / 11), (6, 4320 / 11), (9, 8640 / 11)]]

theorem upperCell41_geometry : (cells[41]!).checkGeometry = true := by
  decide +kernel

theorem upperCell41_score : (cells[41]!).checkReduced upperProofs41 = true := by
  decide +kernel

def upperProofs42 : List Proof := [
  .empty [(1, 10080 / 11), (6, 5040 / 11), (9, 10080 / 11)]]

theorem upperCell42_geometry : (cells[42]!).checkGeometry = true := by
  decide +kernel

theorem upperCell42_score : (cells[42]!).checkReduced upperProofs42 = true := by
  decide +kernel

def upperProofs43 : List Proof := [
  .empty [(1, 15120 / 11), (6, 7560 / 11), (9, 15120 / 11)]]

theorem upperCell43_geometry : (cells[43]!).checkGeometry = true := by
  decide +kernel

theorem upperCell43_score : (cells[43]!).checkReduced upperProofs43 = true := by
  decide +kernel

def upperProofs44 : List Proof := [
  .empty [(1, 30240 / 11), (6, 15120 / 11), (9, 30240 / 11)]]

theorem upperCell44_geometry : (cells[44]!).checkGeometry = true := by
  decide +kernel

theorem upperCell44_score : (cells[44]!).checkReduced upperProofs44 = true := by
  decide +kernel

theorem upperCell45_geometry : (cells[45]!).checkGeometry = true := by
  decide +kernel

theorem upperCell45_score : (cells[45]!).checkReduced [] = true := by
  decide +kernel

def upperProofs46 : List Proof := [
  .empty [(1, 1260000 / 6833), (6, 630000 / 6833), (9, 1260000 / 6833)]]

theorem upperCell46_geometry : (cells[46]!).checkGeometry = true := by
  decide +kernel

theorem upperCell46_score : (cells[46]!).checkReduced upperProofs46 = true := by
  decide +kernel

def upperProofs47 : List Proof := [
  .empty [(1, 1260000 / 6833), (6, 630000 / 6833), (9, 1260000 / 6833)],
  .empty [(1, 1260000 / 6833), (2, 770000 / 61497), (7, 12320000 / 61497), (9, 12320000 / 61497)],
  .empty [(1, 1260000 / 6833), (2, 770000 / 61497), (7, 12320000 / 61497), (9, 12320000 / 61497)]]

theorem upperCell47_geometry : (cells[47]!).checkGeometry = true := by
  decide +kernel

theorem upperCell47_score : (cells[47]!).checkReduced upperProofs47 = true := by
  decide +kernel

def upperProofs48 : List Proof := [
  .empty [(1, 1260000 / 6833), (6, 630000 / 6833), (10, 1260000 / 6833)],
  .empty [(1, 1260000 / 6833), (6, 630000 / 6833), (10, 1260000 / 6833)],
  .empty [(1, 1260000 / 6833), (6, 630000 / 6833), (10, 1260000 / 6833)],
  .empty [(1, 1260000 / 6833), (2, 84000 / 6833), (7, 1344000 / 6833), (9, 1344000 / 6833)],
  .empty [(1, 1260000 / 6833), (2, 84000 / 6833), (7, 1344000 / 6833), (9, 1344000 / 6833)],
  .empty [(1, 1260000 / 6833), (2, 330000 / 6833), (9, 1452000 / 6833), (10, 1452000 / 6833)]]

theorem upperCell48_geometry : (cells[48]!).checkGeometry = true := by
  decide +kernel

theorem upperCell48_score : (cells[48]!).checkReduced upperProofs48 = true := by
  decide +kernel

def upperProofs50 : List Proof := [
  .empty [(1, 78750 / 401), (6, 39375 / 401), (9, 78750 / 401)]]

theorem upperCell50_geometry : (cells[50]!).checkGeometry = true := by
  decide +kernel

theorem upperCell50_score : (cells[50]!).checkReduced upperProofs50 = true := by
  decide +kernel

def upperProofs51 : List Proof := [
  .empty [(1, 78750 / 401), (6, 39375 / 401), (9, 78750 / 401)],
  .empty [(1, 78750 / 401), (2, 48125 / 3609), (7, 770000 / 3609), (9, 770000 / 3609)]]

theorem upperCell51_geometry : (cells[51]!).checkGeometry = true := by
  decide +kernel

theorem upperCell51_score : (cells[51]!).checkReduced upperProofs51 = true := by
  decide +kernel

def upperProofs52 : List Proof := [
  .empty [(1, 78750 / 401), (6, 39375 / 401), (10, 78750 / 401)],
  .empty [(1, 78750 / 401), (6, 39375 / 401), (10, 78750 / 401)],
  .empty [(1, 78750 / 401), (6, 39375 / 401), (10, 78750 / 401)],
  .empty [(1, 78750 / 401), (2, 5250 / 401), (7, 84000 / 401), (9, 84000 / 401)],
  .empty [(1, 78750 / 401), (2, 5250 / 401), (7, 84000 / 401), (9, 84000 / 401)],
  .empty [(1, 78750 / 401), (2, 20625 / 401), (9, 90750 / 401), (10, 90750 / 401)]]

theorem upperCell52_geometry : (cells[52]!).checkGeometry = true := by
  decide +kernel

theorem upperCell52_score : (cells[52]!).checkReduced upperProofs52 = true := by
  decide +kernel

def upperProofs54 : List Proof := [
  .empty [(1, 180000 / 857), (6, 90000 / 857), (9, 180000 / 857)]]

theorem upperCell54_geometry : (cells[54]!).checkGeometry = true := by
  decide +kernel

theorem upperCell54_score : (cells[54]!).checkReduced upperProofs54 = true := by
  decide +kernel

def upperProofs55 : List Proof := [
  .empty [(1, 180000 / 857), (6, 90000 / 857), (9, 180000 / 857)]]

theorem upperCell55_geometry : (cells[55]!).checkGeometry = true := by
  decide +kernel

theorem upperCell55_score : (cells[55]!).checkReduced upperProofs55 = true := by
  decide +kernel

theorem upperCell56_geometry : (cells[56]!).checkGeometry = true := by
  decide +kernel

theorem upperCell56_score : (cells[56]!).checkReduced [] = true := by
  decide +kernel

def upperProofs58 : List Proof := [
  .empty [(1, 225), (6, 225 / 2), (9, 225)]]

theorem upperCell58_geometry : (cells[58]!).checkGeometry = true := by
  decide +kernel

theorem upperCell58_score : (cells[58]!).checkReduced upperProofs58 = true := by
  decide +kernel

def upperProofs59 : List Proof := [
  .empty [(1, 225), (6, 225 / 2), (9, 225)]]

theorem upperCell59_geometry : (cells[59]!).checkGeometry = true := by
  decide +kernel

theorem upperCell59_score : (cells[59]!).checkReduced upperProofs59 = true := by
  decide +kernel

theorem upperCell60_geometry : (cells[60]!).checkGeometry = true := by
  decide +kernel

theorem upperCell60_score : (cells[60]!).checkReduced [] = true := by
  decide +kernel

def upperProofs62 : List Proof := [
  .empty [(1, 630000 / 2791), (6, 315000 / 2791), (9, 630000 / 2791)]]

theorem upperCell62_geometry : (cells[62]!).checkGeometry = true := by
  decide +kernel

theorem upperCell62_score : (cells[62]!).checkReduced upperProofs62 = true := by
  decide +kernel

def upperProofs63 : List Proof := [
  .empty [(1, 630000 / 2791), (6, 315000 / 2791), (9, 630000 / 2791)]]

theorem upperCell63_geometry : (cells[63]!).checkGeometry = true := by
  decide +kernel

theorem upperCell63_score : (cells[63]!).checkReduced upperProofs63 = true := by
  decide +kernel

theorem upperCell64_geometry : (cells[64]!).checkGeometry = true := by
  decide +kernel

theorem upperCell64_score : (cells[64]!).checkReduced [] = true := by
  decide +kernel

def upperProofs66 : List Proof := [
  .empty [(1, 18000 / 77), (6, 9000 / 77), (9, 18000 / 77)]]

theorem upperCell66_geometry : (cells[66]!).checkGeometry = true := by
  decide +kernel

theorem upperCell66_score : (cells[66]!).checkReduced upperProofs66 = true := by
  decide +kernel

def upperProofs67 : List Proof := [
  .empty [(1, 18000 / 77), (6, 9000 / 77), (9, 18000 / 77)]]

theorem upperCell67_geometry : (cells[67]!).checkGeometry = true := by
  decide +kernel

theorem upperCell67_score : (cells[67]!).checkReduced upperProofs67 = true := by
  decide +kernel

theorem upperCell68_geometry : (cells[68]!).checkGeometry = true := by
  decide +kernel

theorem upperCell68_score : (cells[68]!).checkReduced [] = true := by
  decide +kernel

def upperProofs70 : List Proof := [
  .empty [(1, 6930 / 29), (6, 3465 / 29), (9, 6930 / 29)]]

theorem upperCell70_geometry : (cells[70]!).checkGeometry = true := by
  decide +kernel

theorem upperCell70_score : (cells[70]!).checkReduced upperProofs70 = true := by
  decide +kernel

def upperProofs71 : List Proof := [
  .empty [(1, 6930 / 29), (6, 3465 / 29), (9, 6930 / 29)]]

theorem upperCell71_geometry : (cells[71]!).checkGeometry = true := by
  decide +kernel

theorem upperCell71_score : (cells[71]!).checkReduced upperProofs71 = true := by
  decide +kernel

theorem upperCell72_geometry : (cells[72]!).checkGeometry = true := by
  decide +kernel

theorem upperCell72_score : (cells[72]!).checkReduced [] = true := by
  decide +kernel

def upperProofs74 : List Proof := [
  .empty [(1, 252000 / 1033), (6, 126000 / 1033), (9, 252000 / 1033)]]

theorem upperCell74_geometry : (cells[74]!).checkGeometry = true := by
  decide +kernel

theorem upperCell74_score : (cells[74]!).checkReduced upperProofs74 = true := by
  decide +kernel

def upperProofs75 : List Proof := [
  .empty [(1, 252000 / 1033), (6, 126000 / 1033), (9, 252000 / 1033)]]

theorem upperCell75_geometry : (cells[75]!).checkGeometry = true := by
  decide +kernel

theorem upperCell75_score : (cells[75]!).checkReduced upperProofs75 = true := by
  decide +kernel

def upperProofs78 : List Proof := [
  .empty [(1, 315000 / 1187), (6, 157500 / 1187), (9, 315000 / 1187)]]

theorem upperCell78_geometry : (cells[78]!).checkGeometry = true := by
  decide +kernel

theorem upperCell78_score : (cells[78]!).checkReduced upperProofs78 = true := by
  decide +kernel

theorem upperCell79_geometry : (cells[79]!).checkGeometry = true := by
  decide +kernel

theorem upperCell79_score : (cells[79]!).checkReduced [] = true := by
  decide +kernel

def upperProofs82 : List Proof := [
  .empty [(1, 1260000 / 4331), (6, 630000 / 4331), (9, 1260000 / 4331)]]

theorem upperCell82_geometry : (cells[82]!).checkGeometry = true := by
  decide +kernel

theorem upperCell82_score : (cells[82]!).checkReduced upperProofs82 = true := by
  decide +kernel

theorem upperCell83_geometry : (cells[83]!).checkGeometry = true := by
  decide +kernel

theorem upperCell83_score : (cells[83]!).checkReduced [] = true := by
  decide +kernel

def upperProofs86 : List Proof := [
  .empty [(1, 8820 / 29), (6, 4410 / 29), (9, 8820 / 29)]]

theorem upperCell86_geometry : (cells[86]!).checkGeometry = true := by
  decide +kernel

theorem upperCell86_score : (cells[86]!).checkReduced upperProofs86 = true := by
  decide +kernel

theorem upperCell87_geometry : (cells[87]!).checkGeometry = true := by
  decide +kernel

theorem upperCell87_score : (cells[87]!).checkReduced [] = true := by
  decide +kernel

def upperProofs90 : List Proof := [
  .empty [(1, 2250 / 7), (6, 1125 / 7), (9, 2250 / 7)]]

theorem upperCell90_geometry : (cells[90]!).checkGeometry = true := by
  decide +kernel

theorem upperCell90_score : (cells[90]!).checkReduced upperProofs90 = true := by
  decide +kernel

theorem upperCell91_geometry : (cells[91]!).checkGeometry = true := by
  decide +kernel

theorem upperCell91_score : (cells[91]!).checkReduced [] = true := by
  decide +kernel

def upperProofs94 : List Proof := [
  .empty [(1, 630000 / 1957), (6, 315000 / 1957), (9, 630000 / 1957)]]

theorem upperCell94_geometry : (cells[94]!).checkGeometry = true := by
  decide +kernel

theorem upperCell94_score : (cells[94]!).checkReduced upperProofs94 = true := by
  decide +kernel

theorem upperCell95_geometry : (cells[95]!).checkGeometry = true := by
  decide +kernel

theorem upperCell95_score : (cells[95]!).checkReduced [] = true := by
  decide +kernel

def upperProofs97 : List Proof := [
  .empty [(1, 1260000 / 3497), (6, 630000 / 3497), (9, 1260000 / 3497)]]

theorem upperCell97_geometry : (cells[97]!).checkGeometry = true := by
  decide +kernel

theorem upperCell97_score : (cells[97]!).checkReduced upperProofs97 = true := by
  decide +kernel

theorem upperCell98_geometry : (cells[98]!).checkGeometry = true := by
  decide +kernel

theorem upperCell98_score : (cells[98]!).checkReduced [] = true := by
  decide +kernel

def upperProofs100 : List Proof := [
  .empty [(1, 4500 / 11), (6, 2250 / 11), (9, 4500 / 11)]]

theorem upperCell100_geometry : (cells[100]!).checkGeometry = true := by
  decide +kernel

theorem upperCell100_score : (cells[100]!).checkReduced upperProofs100 = true := by
  decide +kernel

theorem upperCell101_geometry : (cells[101]!).checkGeometry = true := by
  decide +kernel

theorem upperCell101_score : (cells[101]!).checkReduced [] = true := by
  decide +kernel

def upperProofs103 : List Proof := [
  .empty [(1, 241920 / 341), (6, 120960 / 341), (9, 241920 / 341)]]

theorem upperCell103_geometry : (cells[103]!).checkGeometry = true := by
  decide +kernel

theorem upperCell103_score : (cells[103]!).checkReduced upperProofs103 = true := by
  decide +kernel

end Erdos361.Certificates.Row24UpperPacking
