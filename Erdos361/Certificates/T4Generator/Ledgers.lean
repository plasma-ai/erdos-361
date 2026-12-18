module

public import Erdos361.Certificates.T4Generator.Ledger
public import Erdos361.Certificates.T4Generator.Anchor522
public import Erdos361.Certificates.T4Generator.Anchor417
public import Erdos361.Certificates.T4Generator.Repair417
public import Erdos361.Certificates.T4Generator.Whole1980
public import Erdos361.Certificates.T4Generator.Between643
public import Erdos361.Certificates.T4Generator.BetweenEnd
public import Erdos361.Certificates.T4Generator.First1
public import Erdos361.Certificates.T4Generator.First1Refine1
public import Erdos361.Certificates.T4Generator.First1Refine2
public import Erdos361.Certificates.T4Generator.First1Refine3
public import Erdos361.Certificates.T4Generator.First1Refine4
public import Erdos361.Certificates.T4Generator.First1Refine5
public import Erdos361.Certificates.T4Generator.First1Refine6
public import Erdos361.Certificates.T4Generator.First2
public import Erdos361.Certificates.T4Generator.First2Refine1
public import Erdos361.Certificates.T4Generator.First2Refine2
public import Erdos361.Certificates.T4Generator.First2Refine3
public import Erdos361.Certificates.T4Generator.First2Refine4
public import Erdos361.Certificates.T4Generator.First3
public import Erdos361.Certificates.T4Generator.First3Refine1
public import Erdos361.Certificates.T4Generator.First3Refine2
public import Erdos361.Certificates.T4Generator.First3Refine3
public import Erdos361.Certificates.T4Generator.First3Refine4
public import Erdos361.Certificates.T4Generator.First3Refine5
public import Erdos361.Certificates.T4Generator.First3Refine6
public import Erdos361.Certificates.T4Generator.Middle1
public import Erdos361.Certificates.T4Generator.Middle2
public import Erdos361.Certificates.T4Generator.Middle2Refine1
public import Erdos361.Certificates.T4Generator.Middle2Refine2
public import Erdos361.Certificates.T4Generator.Middle3
public import Erdos361.Certificates.T4Generator.Middle3Refine1
public import Erdos361.Certificates.T4Generator.Middle3Refine2
public import Erdos361.Certificates.T4Generator.Middle4
public import Erdos361.Certificates.T4Generator.Middle4Refine1
public import Erdos361.Certificates.T4Generator.Middle4Refine2
public import Erdos361.Certificates.T4Generator.Middle4Refine3
public import Erdos361.Certificates.T4Generator.Middle4Refine4
public import Erdos361.Certificates.T4Generator.Middle5
public import Erdos361.Certificates.T4Generator.Middle5Refine1
public import Erdos361.Certificates.T4Generator.Middle5Refine2
public import Erdos361.Certificates.T4Generator.LeftCollar
public import Erdos361.Certificates.T4Generator.LeftCollarRepair
public import Erdos361.Certificates.T4Generator.Outer1
public import Erdos361.Certificates.T4Generator.Outer2
public import Erdos361.Certificates.T4Generator.Outer3
public import Erdos361.Certificates.T4Generator.Outer4
public import Erdos361.Certificates.T4Generator.Outer5
public import Erdos361.Certificates.T4Generator.Outer6
public import Erdos361.Certificates.T4Generator.Outer7
public import Erdos361.Certificates.T4Generator.High1
public import Erdos361.Certificates.T4Generator.High2
public import Erdos361.Certificates.T4Generator.High3

/-! # The row 19 ledgers of certified rectangles

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- All certified ranges of the row 19 ledger runs. -/
def ledgerRuns : List Run := [
  anchor5220,
  anchor4170,
  anchor4171,
  repair4170,
  whole19800,
  whole19801,
  between6430,
  betweenEnd0,
  first10,
  first11,
  first12,
  first1Refine10,
  first1Refine20,
  first1Refine30,
  first1Refine40,
  first1Refine50,
  first1Refine60,
  first20,
  first21,
  first22,
  first2Refine10,
  first2Refine20,
  first2Refine30,
  first2Refine40,
  first30,
  first31,
  first32,
  first3Refine10,
  first3Refine20,
  first3Refine30,
  first3Refine40,
  first3Refine50,
  first3Refine60,
  middle10,
  middle20,
  middle21,
  middle22,
  middle2Refine10,
  middle2Refine20,
  middle30,
  middle31,
  middle3Refine10,
  middle3Refine20,
  middle40,
  middle41,
  middle42,
  middle4Refine10,
  middle4Refine20,
  middle4Refine30,
  middle4Refine40,
  middle50,
  middle51,
  middle5Refine10,
  middle5Refine20,
  leftCollar0,
  leftCollar1,
  leftCollarRepair0,
  outer10,
  outer20,
  outer30,
  outer40,
  outer50,
  outer60,
  outer70,
  high10,
  high20,
  high30]

/-- Every range passes and lies below the ramp at its cutoff. -/
theorem ledgerRuns_ok : ledgerRuns.all (fun r => runOK r && belowRamp r) = true := by
  simp only [ledgerRuns, List.all_cons, List.all_nil, anchor5220_ok, anchor5220_below, anchor4170_ok, anchor4170_below, anchor4171_ok, anchor4171_below, repair4170_ok, repair4170_below, whole19800_ok, whole19800_below, whole19801_ok, whole19801_below, between6430_ok, between6430_below, betweenEnd0_ok, betweenEnd0_below, first10_ok, first10_below, first11_ok, first11_below, first12_ok, first12_below, first1Refine10_ok, first1Refine10_below, first1Refine20_ok, first1Refine20_below, first1Refine30_ok, first1Refine30_below, first1Refine40_ok, first1Refine40_below, first1Refine50_ok, first1Refine50_below, first1Refine60_ok, first1Refine60_below, first20_ok, first20_below, first21_ok, first21_below, first22_ok, first22_below, first2Refine10_ok, first2Refine10_below, first2Refine20_ok, first2Refine20_below, first2Refine30_ok, first2Refine30_below, first2Refine40_ok, first2Refine40_below, first30_ok, first30_below, first31_ok, first31_below, first32_ok, first32_below, first3Refine10_ok, first3Refine10_below, first3Refine20_ok, first3Refine20_below, first3Refine30_ok, first3Refine30_below, first3Refine40_ok, first3Refine40_below, first3Refine50_ok, first3Refine50_below, first3Refine60_ok, first3Refine60_below, middle10_ok, middle10_below, middle20_ok, middle20_below, middle21_ok, middle21_below, middle22_ok, middle22_below, middle2Refine10_ok, middle2Refine10_below, middle2Refine20_ok, middle2Refine20_below, middle30_ok, middle30_below, middle31_ok, middle31_below, middle3Refine10_ok, middle3Refine10_below, middle3Refine20_ok, middle3Refine20_below, middle40_ok, middle40_below, middle41_ok, middle41_below, middle42_ok, middle42_below, middle4Refine10_ok, middle4Refine10_below, middle4Refine20_ok, middle4Refine20_below, middle4Refine30_ok, middle4Refine30_below, middle4Refine40_ok, middle4Refine40_below, middle50_ok, middle50_below, middle51_ok, middle51_below, middle5Refine10_ok, middle5Refine10_below, middle5Refine20_ok, middle5Refine20_below, leftCollar0_ok, leftCollar0_below, leftCollar1_ok, leftCollar1_below, leftCollarRepair0_ok, leftCollarRepair0_below, outer10_ok, outer10_below, outer20_ok, outer20_below, outer30_ok, outer30_below, outer40_ok, outer40_below, outer50_ok, outer50_below, outer60_ok, outer60_below, outer70_ok, outer70_below, high10_ok, high10_below, high20_ok, high20_below, high30_ok, high30_below, Bool.and_self]

/-- The refined short rectangles of the ledgers. -/
def refinedRects : List Rect := [
  ⟨⟨403817, 1759999⟩, ⟨5977, 25999⟩, ⟨23, 624⟩, ⟨163939, 4319999⟩⟩,
  ⟨⟨5977, 25999⟩, ⟨9577, 41599⟩, ⟨23, 624⟩, ⟨80047, 2105999⟩⟩,
  ⟨⟨9577, 41599⟩, ⟨3, 12⟩, ⟨23, 624⟩, ⟨128227, 3369599⟩⟩]

/-- Every refined rectangle lies in the refined short range. -/
theorem refinedRects_ok : refinedRects.all refinedOK = true := by decide +kernel

/-- The rectangles of the ledgers: the run cells, the sixfold rectangle and the refined
rectangles. -/
def ledgerRects : List Rect :=
  ledgerRuns.flatMap runRects ++ sixfoldRect :: refinedRects

/-- The target of the `first` ledger. -/
def firstTarget : Rect := ⟨⟨400099, 1799999⟩, ⟨18629, 82499⟩, ⟨23, 624⟩, ⟨5, 65⟩⟩

/-- The slabs of the `first` ledger. -/
def firstSlabs : List Slab := [
  ⟨⟨400099, 1799999⟩, ⟨3201089, 14399999⟩, [455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 488, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482]⟩,
  ⟨⟨3201089, 14399999⟩, ⟨801899, 3599999⟩, [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 164, 166, 167, 139, 140, 141, 170, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163]⟩,
  ⟨⟨801899, 3599999⟩, ⟨2009, 8999⟩, [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 165, 168, 169, 139, 140, 141, 171, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163]⟩,
  ⟨⟨2009, 8999⟩, ⟨3219503, 14399999⟩, [172, 173, 174, 175, 131, 132, 133, 134, 135, 136, 137, 184, 185, 211, 186, 187, 188, 189, 213, 190, 191, 192, 193, 194, 195, 196, 197, 198, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 209, 210]⟩,
  ⟨⟨3219503, 14399999⟩, ⟨4027, 17999⟩, [172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 211, 186, 187, 188, 189, 213, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210]⟩,
  ⟨⟨4027, 17999⟩, ⟨1009, 4499⟩, [172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 212, 186, 187, 188, 189, 214, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210]⟩,
  ⟨⟨1009, 4499⟩, ⟨6463, 28799⟩, [172, 173, 174, 175, 176, 177, 178, 223, 180, 181, 182, 183, 184, 185, 212, 186, 187, 188, 189, 214, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254]⟩,
  ⟨⟨6463, 28799⟩, ⟨16171, 71999⟩, [172, 173, 174, 175, 176, 177, 178, 223, 180, 181, 182, 183, 184, 185, 231, 232, 255, 233, 234, 235, 257, 259, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254]⟩,
  ⟨⟨16171, 71999⟩, ⟨55691, 247499⟩, [215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 255, 233, 234, 235, 257, 259, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254]⟩,
  ⟨⟨55691, 247499⟩, ⟨18629, 82499⟩, [215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 256, 233, 234, 235, 258, 260, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254]⟩]

/-- The `first` ledger covers its target. -/
theorem first_ok : ledgerOK ledgerRects firstTarget firstSlabs = true := by
  decide +kernel

/-- The target of the `leftHigh` ledger. -/
def leftHighTarget : Rect := ⟨⟨2, 8⟩, ⟨5, 21⟩, ⟨5, 65⟩, ⟨1, 9⟩⟩

/-- The slabs of the `leftHigh` ledger. -/
def leftHighSlabs : List Slab := [
  ⟨⟨2, 8⟩, ⟨2009, 8999⟩, [489, 490, 491, 492, 493, 494, 536]⟩,
  ⟨⟨2009, 8999⟩, ⟨1009, 4499⟩, [495, 496, 497, 498, 499, 500, 536]⟩,
  ⟨⟨1009, 4499⟩, ⟨18629, 82499⟩, [501, 502, 503, 504, 505, 506, 536]⟩,
  ⟨⟨18629, 82499⟩, ⟨5, 21⟩, [507, 508, 509, 510, 511, 512]⟩]

/-- The `leftHigh` ledger covers its target. -/
theorem leftHigh_ok : ledgerOK ledgerRects leftHighTarget leftHighSlabs = true := by
  decide +kernel

/-- The target of the `collarHigh` ledger. -/
def collarHighTarget : Rect := ⟨⟨5, 21⟩, ⟨41, 179⟩, ⟨2, 24⟩, ⟨1, 9⟩⟩

/-- The slabs of the `collarHigh` ledger. -/
def collarHighSlabs : List Slab := [
  ⟨⟨5, 21⟩, ⟨41, 179⟩, [513, 514, 515, 516, 517]⟩]

/-- The `collarHigh` ledger covers its target. -/
theorem collarHigh_ok : ledgerOK ledgerRects collarHighTarget collarHighSlabs = true := by
  decide +kernel

/-- The target of the `middleLow` ledger. -/
def middleLowTarget : Rect := ⟨⟨41, 179⟩, ⟨4, 16⟩, ⟨23, 624⟩, ⟨2, 24⟩⟩

/-- The slabs of the `middleLow` ledger. -/
def middleLowSlabs : List Slab := [
  ⟨⟨41, 179⟩, ⟨50121, 219999⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 507]⟩,
  ⟨⟨50121, 219999⟩, ⟨403817, 1759999⟩, [261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293]⟩,
  ⟨⟨403817, 1759999⟩, ⟨5977, 25999⟩, [537, 328, 329, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327]⟩,
  ⟨⟨5977, 25999⟩, ⟨9577, 41599⟩, [538, 328, 329, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327]⟩,
  ⟨⟨9577, 41599⟩, ⟨3, 12⟩, [539, 331, 332, 333, 334, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327]⟩,
  ⟨⟨3, 12⟩, ⟨24069, 103999⟩, [335, 336, 337, 338, 339, 340, 341, 297, 298, 299, 300, 301, 302, 303, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366]⟩,
  ⟨⟨24069, 103999⟩, ⟨2891, 12479⟩, [335, 336, 337, 338, 339, 340, 341, 342, 371, 372, 370, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366]⟩,
  ⟨⟨2891, 12479⟩, ⟨181, 779⟩, [335, 336, 337, 338, 339, 340, 341, 342, 371, 372, 373, 374, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366]⟩,
  ⟨⟨181, 779⟩, ⟨1451, 6239⟩, [375, 376, 377, 378, 379, 380, 381, 406, 407, 408, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366]⟩,
  ⟨⟨1451, 6239⟩, ⟨121, 519⟩, [375, 376, 377, 378, 379, 380, 381, 406, 407, 408, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 413, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405]⟩,
  ⟨⟨121, 519⟩, ⟨969, 4159⟩, [375, 376, 377, 378, 379, 380, 381, 409, 410, 408, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 414, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405]⟩,
  ⟨⟨969, 4159⟩, ⟨7, 29⟩, [375, 376, 377, 378, 379, 380, 381, 409, 410, 411, 412, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 414, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405]⟩,
  ⟨⟨7, 29⟩, ⟨1459, 6239⟩, [415, 377, 378, 379, 380, 420, 421, 447, 448, 449, 450, 422, 423, 424, 425, 387, 388, 389, 390, 391, 392, 432, 433, 434, 435, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405]⟩,
  ⟨⟨1459, 6239⟩, ⟨39771, 169999⟩, [415, 416, 417, 418, 419, 420, 421, 447, 448, 449, 450, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446]⟩,
  ⟨⟨39771, 169999⟩, ⟨59813, 254999⟩, [415, 416, 417, 418, 419, 420, 421, 451, 452, 453, 454, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446]⟩,
  ⟨⟨59813, 254999⟩, ⟨957947, 4079999⟩, [40, 41, 42, 43, 420, 421, 451, 452, 49, 454, 422, 423, 424, 425, 426, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 445, 446]⟩,
  ⟨⟨957947, 4079999⟩, ⟨479443, 2039999⟩, [40, 41, 42, 43, 420, 421, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 445, 446]⟩,
  ⟨⟨479443, 2039999⟩, ⟨4, 16⟩, [40, 41, 42, 43, 44, 45, 46, 77, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]⟩]

/-- The `middleLow` ledger covers its target. -/
theorem middleLow_ok : ledgerOK ledgerRects middleLowTarget middleLowSlabs = true := by
  decide +kernel

/-- The target of the `middleHigh` ledger. -/
def middleHighTarget : Rect := ⟨⟨41, 179⟩, ⟨4, 16⟩, ⟨2, 24⟩, ⟨1, 9⟩⟩

/-- The slabs of the `middleHigh` ledger. -/
def middleHighSlabs : List Slab := [
  ⟨⟨41, 179⟩, ⟨3, 12⟩, [524, 525, 526, 527, 528]⟩,
  ⟨⟨3, 12⟩, ⟨7, 29⟩, [529, 530, 531, 532]⟩,
  ⟨⟨7, 29⟩, ⟨4, 16⟩, [533, 534, 535]⟩]

/-- The `middleHigh` ledger covers its target. -/
theorem middleHigh_ok : ledgerOK ledgerRects middleHighTarget middleHighSlabs = true := by
  decide +kernel

/-- The target of the `rightLow` ledger. -/
def rightLowTarget : Rect := ⟨⟨4, 16⟩, ⟨19, 79⟩, ⟨23, 624⟩, ⟨2, 24⟩⟩

/-- The slabs of the `rightLow` ledger. -/
def rightLowSlabs : List Slab := [
  ⟨⟨4, 16⟩, ⟨160187, 679999⟩, [78, 79, 80, 81, 45, 83, 84, 85, 86, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 117, 118]⟩,
  ⟨⟨160187, 679999⟩, ⟨643, 2719⟩, [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 119, 120, 121, 122, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118]⟩,
  ⟨⟨643, 2719⟩, ⟨19, 79⟩, [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 123, 124, 125, 126, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118]⟩]

/-- The `rightLow` ledger covers its target. -/
theorem rightLow_ok : ledgerOK ledgerRects rightLowTarget rightLowSlabs = true := by
  decide +kernel

/-- The target of the `rightHigh` ledger. -/
def rightHighTarget : Rect := ⟨⟨4, 16⟩, ⟨19, 79⟩, ⟨2, 24⟩, ⟨1, 9⟩⟩

/-- The slabs of the `rightHigh` ledger. -/
def rightHighSlabs : List Slab := [
  ⟨⟨4, 16⟩, ⟨321, 1359⟩, [518, 535]⟩,
  ⟨⟨321, 1359⟩, ⟨643, 2719⟩, [518, 519, 520]⟩,
  ⟨⟨643, 2719⟩, ⟨19, 79⟩, [521, 522, 523]⟩]

/-- The `rightHigh` ledger covers its target. -/
theorem rightHigh_ok : ledgerOK ledgerRects rightHighTarget rightHighSlabs = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
