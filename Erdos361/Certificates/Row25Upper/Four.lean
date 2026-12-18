module

public import Erdos361.Certificates.Row25Upper.Cover

/-! # Exact direct four-window cells for Row 25 -/

@[expose] public section

namespace Erdos361.Certificates.Row25Upper

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def four000 : DirectCell :=
  ⟨⟨(41 / 180), (821 / 3600), (1 / 5), (171 / 800), 4, .empty⟩, .paired, ⟨10, 0, (821 / 144000)⟩, (.standard 1 (1045133 / 20480000))⟩

theorem four000_valid : four000.valid = true := by decide +kernel

def four001 : DirectCell :=
  ⟨⟨(41 / 180), (821 / 3600), (171 / 800), (361 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (296381 / 69120000)⟩, .packed⟩

theorem four001_valid : four001.valid = true := by decide +kernel

def four002 : DirectCell :=
  ⟨⟨(41 / 180), (821 / 3600), (361 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (301307 / 80640000)⟩, .packed⟩

theorem four002_valid : four002.valid = true := by decide +kernel

def four003 : DirectCell :=
  ⟨⟨(821 / 3600), (137 / 600), (1 / 5), (171 / 800), 4, .empty⟩, .paired, ⟨10, 0, (137 / 24000)⟩, (.standard 1 (523203 / 10240000))⟩

theorem four003_valid : four003.valid = true := by decide +kernel

def four004 : DirectCell :=
  ⟨⟨(821 / 3600), (137 / 600), (171 / 800), (361 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (49457 / 11520000)⟩, .packed⟩

theorem four004_valid : four004.valid = true := by decide +kernel

def four005 : DirectCell :=
  ⟨⟨(821 / 3600), (137 / 600), (361 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (50279 / 13440000)⟩, .packed⟩

theorem four005_valid : four005.valid = true := by decide +kernel

def four006 : DirectCell :=
  ⟨⟨(137 / 600), (823 / 3600), (1 / 5), (343 / 1600), 4, .empty⟩, .paired, ⟨10, 0, (823 / 144000)⟩, (.standard 1 (18913363 / 368640000))⟩

theorem four006_valid : four006.valid = true := by decide +kernel

def four007 : DirectCell :=
  ⟨⟨(137 / 600), (823 / 3600), (343 / 1600), (361 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (297103 / 69120000)⟩, .packed⟩

theorem four007_valid : four007.valid = true := by decide +kernel

def four008 : DirectCell :=
  ⟨⟨(137 / 600), (823 / 3600), (361 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (302041 / 80640000)⟩, .packed⟩

theorem four008_valid : four008.valid = true := by decide +kernel

def four009 : DirectCell :=
  ⟨⟨(823 / 3600), (103 / 450), (1 / 5), (341 / 1600), 4, .empty⟩, .paired, ⟨10, 0, (103 / 18000)⟩, (.standard 1 (2353241 / 46080000))⟩

theorem four009_valid : four009.valid = true := by decide +kernel

def four010 : DirectCell :=
  ⟨⟨(823 / 3600), (103 / 450), (341 / 1600), (361 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (37183 / 8640000)⟩, .packed⟩

theorem four010_valid : four010.valid = true := by decide +kernel

def four011 : DirectCell :=
  ⟨⟨(823 / 3600), (103 / 450), (361 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (37801 / 10080000)⟩, .packed⟩

theorem four011_valid : four011.valid = true := by decide +kernel

def four012 : DirectCell :=
  ⟨⟨(103 / 450), (11 / 48), (1 / 5), (21 / 100), 4, .empty⟩, .paired, ⟨10, 0, (11 / 1920)⟩, (.standard 1 (5159 / 102400))⟩

theorem four012_valid : four012.valid = true := by decide +kernel

def four013 : DirectCell :=
  ⟨⟨(103 / 450), (11 / 48), (21 / 100), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (11 / 2400)⟩, .packed⟩

theorem four013_valid : four013.valid = true := by decide +kernel

def four014 : DirectCell :=
  ⟨⟨(103 / 450), (11 / 48), (357 / 1600), (73 / 320), 4, .empty⟩, .paired, ⟨13, 0, (803 / 199680)⟩, .packed⟩

theorem four014_valid : four014.valid = true := by decide +kernel

def four015 : DirectCell :=
  ⟨⟨(103 / 450), (11 / 48), (73 / 320), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (4037 / 1075200)⟩, .packed⟩

theorem four015_valid : four015.valid = true := by decide +kernel

def four016 : DirectCell :=
  ⟨⟨(11 / 48), (413 / 1800), (1 / 5), (83 / 400), 4, .empty⟩, .paired, ⟨10, 0, (413 / 72000)⟩, (.standard 1 (2296693 / 46080000))⟩

theorem four016_valid : four016.valid = true := by decide +kernel

def four017 : DirectCell :=
  ⟨⟨(11 / 48), (413 / 1800), (83 / 400), (177 / 800), 4, .empty⟩, .paired, ⟨12, 0, (7021 / 1440000)⟩, .packed⟩

theorem four017_valid : four017.valid = true := by decide +kernel

def four018 : DirectCell :=
  ⟨⟨(11 / 48), (413 / 1800), (177 / 800), (183 / 800), 4, .empty⟩, .paired, ⟨13, 0, (25193 / 6240000)⟩, .packed⟩

theorem four018_valid : four018.valid = true := by decide +kernel

def four019 : DirectCell :=
  ⟨⟨(11 / 48), (413 / 1800), (183 / 800), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (21653 / 5760000)⟩, .packed⟩

theorem four019_valid : four019.valid = true := by decide +kernel

def four020 : DirectCell :=
  ⟨⟨(413 / 1800), (827 / 3600), (1 / 5), (331 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (827 / 144000)⟩, (.standard 1 (18340379 / 368640000))⟩

theorem four020_valid : four020.valid = true := by decide +kernel

def four021 : DirectCell :=
  ⟨⟨(413 / 1800), (827 / 3600), (331 / 1600), (177 / 800), 4, .empty⟩, .paired, ⟨12, 0, (19021 / 3840000)⟩, .packed⟩

theorem four021_valid : four021.valid = true := by decide +kernel

def four022 : DirectCell :=
  ⟨⟨(413 / 1800), (827 / 3600), (177 / 800), (183 / 800), 4, .empty⟩, .paired, ⟨13, 0, (50447 / 12480000)⟩, .packed⟩

theorem four022_valid : four022.valid = true := by decide +kernel

def four023 : DirectCell :=
  ⟨⟨(413 / 1800), (827 / 3600), (183 / 800), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (303509 / 80640000)⟩, .packed⟩

theorem four023_valid : four023.valid = true := by decide +kernel

def four024 : DirectCell :=
  ⟨⟨(827 / 3600), (23 / 100), (1 / 5), (331 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (23 / 4000)⟩, (.standard 1 (510071 / 10240000))⟩

theorem four024_valid : four024.valid = true := by decide +kernel

def four025 : DirectCell :=
  ⟨⟨(827 / 3600), (23 / 100), (331 / 1600), (177 / 800), 4, .empty⟩, .paired, ⟨12, 0, (1587 / 320000)⟩, .packed⟩

theorem four025_valid : four025.valid = true := by decide +kernel

def four026 : DirectCell :=
  ⟨⟨(827 / 3600), (23 / 100), (177 / 800), (183 / 800), 4, .empty⟩, .paired, ⟨13, 0, (4209 / 1040000)⟩, .packed⟩

theorem four026_valid : four026.valid = true := by decide +kernel

def four027 : DirectCell :=
  ⟨⟨(827 / 3600), (23 / 100), (183 / 800), (367 / 1600), 4, .empty⟩, .paired, ⟨14, 0, (8441 / 2240000)⟩, .packed⟩

theorem four027_valid : four027.valid = true := by decide +kernel

def four028 : DirectCell :=
  ⟨⟨(23 / 100), (2393 / 10400), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (2393 / 416000)⟩, (.standard 1 (13307473 / 266240000))⟩

theorem four028_valid : four028.valid = true := by decide +kernel

def four029 : DirectCell :=
  ⟨⟨(23 / 100), (2393 / 10400), (83 / 400), (71 / 320), 4, .empty⟩, .paired, ⟨12, 0, (40681 / 8320000)⟩, .packed⟩

theorem four029_valid : four029.valid = true := by decide +kernel

def four030 : DirectCell :=
  ⟨⟨(23 / 100), (2393 / 10400), (71 / 320), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (878231 / 216320000)⟩, .packed⟩

theorem four030_valid : four030.valid = true := by decide +kernel

def four031 : DirectCell :=
  ⟨⟨(2393 / 10400), (1197 / 5200), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (1197 / 208000)⟩, (.standard 1 (6656517 / 133120000))⟩

theorem four031_valid : four031.valid = true := by decide +kernel

def four032 : DirectCell :=
  ⟨⟨(2393 / 10400), (1197 / 5200), (83 / 400), (71 / 320), 4, .empty⟩, .paired, ⟨12, 0, (20349 / 4160000)⟩, .packed⟩

theorem four032_valid : four032.valid = true := by decide +kernel

def four033 : DirectCell :=
  ⟨⟨(2393 / 10400), (1197 / 5200), (71 / 320), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (439299 / 108160000)⟩, .packed⟩

theorem four033_valid : four033.valid = true := by decide +kernel

def four034 : DirectCell :=
  ⟨⟨(1197 / 5200), (479 / 2080), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (479 / 83200)⟩, (.standard 1 (2663719 / 53248000))⟩

theorem four034_valid : four034.valid = true := by decide +kernel

def four035 : DirectCell :=
  ⟨⟨(1197 / 5200), (479 / 2080), (83 / 400), (71 / 320), 4, .empty⟩, .paired, ⟨12, 0, (8143 / 1664000)⟩, .packed⟩

theorem four035_valid : four035.valid = true := by decide +kernel

def four036 : DirectCell :=
  ⟨⟨(1197 / 5200), (479 / 2080), (71 / 320), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (175793 / 43264000)⟩, .packed⟩

theorem four036_valid : four036.valid = true := by decide +kernel

def four037 : DirectCell :=
  ⟨⟨(479 / 2080), (599 / 2600), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (599 / 104000)⟩, (.standard 1 (3331039 / 66560000))⟩

theorem four037_valid : four037.valid = true := by decide +kernel

def four038 : DirectCell :=
  ⟨⟨(479 / 2080), (599 / 2600), (83 / 400), (89 / 400), 4, .empty⟩, .paired, ⟨12, 0, (10183 / 2080000)⟩, .packed⟩

theorem four038_valid : four038.valid = true := by decide +kernel

def four039 : DirectCell :=
  ⟨⟨(479 / 2080), (599 / 2600), (89 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (219833 / 54080000)⟩, .packed⟩

theorem four039_valid : four039.valid = true := by decide +kernel

def four040 : DirectCell :=
  ⟨⟨(599 / 2600), (2397 / 10400), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (2397 / 416000)⟩, (.standard 1 (13329717 / 266240000))⟩

theorem four040_valid : four040.valid = true := by decide +kernel

def four041 : DirectCell :=
  ⟨⟨(599 / 2600), (2397 / 10400), (83 / 400), (89 / 400), 4, .empty⟩, .paired, ⟨12, 0, (40749 / 8320000)⟩, .packed⟩

theorem four041_valid : four041.valid = true := by decide +kernel

def four042 : DirectCell :=
  ⟨⟨(599 / 2600), (2397 / 10400), (89 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (879699 / 216320000)⟩, .packed⟩

theorem four042_valid : four042.valid = true := by decide +kernel

def four043 : DirectCell :=
  ⟨⟨(2397 / 10400), (1199 / 5200), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (1199 / 208000)⟩, (.standard 1 (6667639 / 133120000))⟩

theorem four043_valid : four043.valid = true := by decide +kernel

def four044 : DirectCell :=
  ⟨⟨(2397 / 10400), (1199 / 5200), (83 / 400), (89 / 400), 4, .empty⟩, .paired, ⟨12, 0, (20383 / 4160000)⟩, .packed⟩

theorem four044_valid : four044.valid = true := by decide +kernel

def four045 : DirectCell :=
  ⟨⟨(2397 / 10400), (1199 / 5200), (89 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (440033 / 108160000)⟩, .packed⟩

theorem four045_valid : four045.valid = true := by decide +kernel

def four046 : DirectCell :=
  ⟨⟨(1199 / 5200), (2399 / 10400), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (2399 / 416000)⟩, (.standard 1 (13340839 / 266240000))⟩

theorem four046_valid : four046.valid = true := by decide +kernel

def four047 : DirectCell :=
  ⟨⟨(1199 / 5200), (2399 / 10400), (83 / 400), (89 / 400), 4, .empty⟩, .paired, ⟨12, 0, (40783 / 8320000)⟩, .packed⟩

theorem four047_valid : four047.valid = true := by decide +kernel

def four048 : DirectCell :=
  ⟨⟨(1199 / 5200), (2399 / 10400), (89 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (880433 / 216320000)⟩, .packed⟩

theorem four048_valid : four048.valid = true := by decide +kernel

def four049 : DirectCell :=
  ⟨⟨(2399 / 10400), (3 / 13), (1 / 5), (83 / 400), 4, .empty⟩, (.separate none none), ⟨10, 0, (3 / 520)⟩, (.standard 1 (16683 / 332800))⟩

theorem four049_valid : four049.valid = true := by decide +kernel

def four050 : DirectCell :=
  ⟨⟨(2399 / 10400), (3 / 13), (83 / 400), (89 / 400), 4, .empty⟩, .paired, ⟨12, 0, (51 / 10400)⟩, .packed⟩

theorem four050_valid : four050.valid = true := by decide +kernel

def four051 : DirectCell :=
  ⟨⟨(2399 / 10400), (3 / 13), (89 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (1101 / 270400)⟩, .packed⟩

theorem four051_valid : four051.valid = true := by decide +kernel

def four052 : DirectCell :=
  ⟨⟨(3 / 13), (48019 / 208000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (48019 / 8320000)⟩, (.standard 1 (1071351909 / 21299200000))⟩

theorem four052_valid : four052.valid = true := by decide +kernel

def four053 : DirectCell :=
  ⟨⟨(3 / 13), (48019 / 208000), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (3217273 / 665600000)⟩, .packed⟩

theorem four053_valid : four053.valid = true := by decide +kernel

def four054 : DirectCell :=
  ⟨⟨(3 / 13), (48019 / 208000), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (17622973 / 4326400000)⟩, .packed⟩

theorem four054_valid : four054.valid = true := by decide +kernel

def four055 : DirectCell :=
  ⟨⟨(48019 / 208000), (24019 / 104000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (24019 / 4160000)⟩, (.standard 1 (535887909 / 10649600000))⟩

theorem four055_valid : four055.valid = true := by decide +kernel

def four056 : DirectCell :=
  ⟨⟨(48019 / 208000), (24019 / 104000), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (1609273 / 332800000)⟩, .packed⟩

theorem four056_valid : four056.valid = true := by decide +kernel

def four057 : DirectCell :=
  ⟨⟨(48019 / 208000), (24019 / 104000), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (8814973 / 2163200000)⟩, .packed⟩

theorem four057_valid : four057.valid = true := by decide +kernel

def four058 : DirectCell :=
  ⟨⟨(24019 / 104000), (48057 / 208000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (48057 / 8320000)⟩, (.standard 1 (1072199727 / 21299200000))⟩

theorem four058_valid : four058.valid = true := by decide +kernel

def four059 : DirectCell :=
  ⟨⟨(24019 / 104000), (48057 / 208000), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (3219819 / 665600000)⟩, .packed⟩

theorem four059_valid : four059.valid = true := by decide +kernel

def four060 : DirectCell :=
  ⟨⟨(24019 / 104000), (48057 / 208000), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (17636919 / 4326400000)⟩, .packed⟩

theorem four060_valid : four060.valid = true := by decide +kernel

def four061 : DirectCell :=
  ⟨⟨(48057 / 208000), (12019 / 52000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (12019 / 2080000)⟩, (.standard 1 (268155909 / 5324800000))⟩

theorem four061_valid : four061.valid = true := by decide +kernel

def four062 : DirectCell :=
  ⟨⟨(48057 / 208000), (12019 / 52000), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (805273 / 166400000)⟩, .packed⟩

theorem four062_valid : four062.valid = true := by decide +kernel

def four063 : DirectCell :=
  ⟨⟨(48057 / 208000), (12019 / 52000), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (4410973 / 1081600000)⟩, .packed⟩

theorem four063_valid : four063.valid = true := by decide +kernel

def four064 : DirectCell :=
  ⟨⟨(12019 / 52000), (9619 / 41600), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (9619 / 1664000)⟩, (.standard 1 (214609509 / 4259840000))⟩

theorem four064_valid : four064.valid = true := by decide +kernel

def four065 : DirectCell :=
  ⟨⟨(12019 / 52000), (9619 / 41600), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (644473 / 133120000)⟩, .packed⟩

theorem four065_valid : four065.valid = true := by decide +kernel

def four066 : DirectCell :=
  ⟨⟨(12019 / 52000), (9619 / 41600), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (3530173 / 865280000)⟩, .packed⟩

theorem four066_valid : four066.valid = true := by decide +kernel

def four067 : DirectCell :=
  ⟨⟨(9619 / 41600), (24057 / 104000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (24057 / 4160000)⟩, (.standard 1 (536735727 / 10649600000))⟩

theorem four067_valid : four067.valid = true := by decide +kernel

def four068 : DirectCell :=
  ⟨⟨(9619 / 41600), (24057 / 104000), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (1611819 / 332800000)⟩, .packed⟩

theorem four068_valid : four068.valid = true := by decide +kernel

def four069 : DirectCell :=
  ⟨⟨(9619 / 41600), (24057 / 104000), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (8828919 / 2163200000)⟩, .packed⟩

theorem four069_valid : four069.valid = true := by decide +kernel

def four070 : DirectCell :=
  ⟨⟨(24057 / 104000), (48133 / 208000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (48133 / 8320000)⟩, (.standard 1 (1073895363 / 21299200000))⟩

theorem four070_valid : four070.valid = true := by decide +kernel

def four071 : DirectCell :=
  ⟨⟨(24057 / 104000), (48133 / 208000), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (3224911 / 665600000)⟩, .packed⟩

theorem four071_valid : four071.valid = true := by decide +kernel

def four072 : DirectCell :=
  ⟨⟨(24057 / 104000), (48133 / 208000), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (17664811 / 4326400000)⟩, .packed⟩

theorem four072_valid : four072.valid = true := by decide +kernel

def four073 : DirectCell :=
  ⟨⟨(48133 / 208000), (463 / 2000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (463 / 80000)⟩, (.standard 1 (10329993 / 204800000))⟩

theorem four073_valid : four073.valid = true := by decide +kernel

def four074 : DirectCell :=
  ⟨⟨(48133 / 208000), (463 / 2000), (333 / 1600), (179 / 800), 4, .empty⟩, .paired, ⟨12, 0, (31021 / 6400000)⟩, .packed⟩

theorem four074_valid : four074.valid = true := by decide +kernel

def four075 : DirectCell :=
  ⟨⟨(48133 / 208000), (463 / 2000), (179 / 800), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (169921 / 41600000)⟩, .packed⟩

theorem four075_valid : four075.valid = true := by decide +kernel

def four076 : DirectCell :=
  ⟨⟨(463 / 2000), (11123 / 48000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (11123 / 1920000)⟩, (.standard 1 (82721751 / 1638400000))⟩

theorem four076_valid : four076.valid = true := by decide +kernel

def four077 : DirectCell :=
  ⟨⟨(463 / 2000), (11123 / 48000), (333 / 1600), (357 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (745241 / 153600000)⟩, .packed⟩

theorem four077_valid : four077.valid = true := by decide +kernel

def four078 : DirectCell :=
  ⟨⟨(463 / 2000), (11123 / 48000), (357 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (4082141 / 998400000)⟩, .packed⟩

theorem four078_valid : four078.valid = true := by decide +kernel

def four079 : DirectCell :=
  ⟨⟨(11123 / 48000), (5567 / 24000), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (5567 / 960000)⟩, (.standard 1 (41401779 / 819200000))⟩

theorem four079_valid : four079.valid = true := by decide +kernel

def four080 : DirectCell :=
  ⟨⟨(11123 / 48000), (5567 / 24000), (333 / 1600), (179 / 800), 4, .empty⟩, .paired, ⟨12, 0, (372989 / 76800000)⟩, .packed⟩

theorem four080_valid : four080.valid = true := by decide +kernel

def four081 : DirectCell :=
  ⟨⟨(11123 / 48000), (5567 / 24000), (179 / 800), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (2043089 / 499200000)⟩, .packed⟩

theorem four081_valid : four081.valid = true := by decide +kernel

def four082 : DirectCell :=
  ⟨⟨(5567 / 24000), (743 / 3200), (1 / 5), (333 / 1600), 4, .empty⟩, (.separate none none), ⟨10, 0, (743 / 128000)⟩, (.standard 1 (16577073 / 327680000))⟩

theorem four082_valid : four082.valid = true := by decide +kernel

def four083 : DirectCell :=
  ⟨⟨(5567 / 24000), (743 / 3200), (333 / 1600), (179 / 800), 4, .empty⟩, .paired, ⟨12, 0, (49781 / 10240000)⟩, .packed⟩

theorem four083_valid : four083.valid = true := by decide +kernel

def four084 : DirectCell :=
  ⟨⟨(5567 / 24000), (743 / 3200), (179 / 800), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (272681 / 66560000)⟩, .packed⟩

theorem four084_valid : four084.valid = true := by decide +kernel

def four085 : DirectCell :=
  ⟨⟨(743 / 3200), (2789 / 12000), (1 / 5), (167 / 800), 4, .empty⟩, (.separate none none), ⟨10, 0, (2789 / 480000)⟩, (.standard 1 (31206121 / 614400000))⟩

theorem four085_valid : four085.valid = true := by decide +kernel

def four086 : DirectCell :=
  ⟨⟨(743 / 3200), (2789 / 12000), (167 / 800), (359 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (30679 / 6400000)⟩, .packed⟩

theorem four086_valid : four086.valid = true := by decide +kernel

def four087 : DirectCell :=
  ⟨⟨(743 / 3200), (2789 / 12000), (359 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (1023563 / 249600000)⟩, .packed⟩

theorem four087_valid : four087.valid = true := by decide +kernel

def four088 : DirectCell :=
  ⟨⟨(2789 / 12000), (11167 / 48000), (1 / 5), (167 / 800), 4, .empty⟩, (.separate none none), ⟨10, 0, (11167 / 1920000)⟩, (.standard 1 (124947563 / 2457600000))⟩

theorem four088_valid : four088.valid = true := by decide +kernel

def four089 : DirectCell :=
  ⟨⟨(2789 / 12000), (11167 / 48000), (167 / 800), (359 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (122837 / 25600000)⟩, .packed⟩

theorem four089_valid : four089.valid = true := by decide +kernel

def four090 : DirectCell :=
  ⟨⟨(2789 / 12000), (11167 / 48000), (359 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (315253 / 76800000)⟩, .packed⟩

theorem four090_valid : four090.valid = true := by decide +kernel

def four091 : DirectCell :=
  ⟨⟨(11167 / 48000), (1863 / 8000), (1 / 5), (167 / 800), 4, .empty⟩, (.separate none none), ⟨10, 0, (1863 / 320000)⟩, (.standard 1 (20845107 / 409600000))⟩

theorem four091_valid : four091.valid = true := by decide +kernel

def four092 : DirectCell :=
  ⟨⟨(11167 / 48000), (1863 / 8000), (167 / 800), (89 / 400), 4, .empty⟩, .paired, ⟨12, 0, (61479 / 12800000)⟩, .packed⟩

theorem four092_valid : four092.valid = true := by decide +kernel

def four093 : DirectCell :=
  ⟨⟨(11167 / 48000), (1863 / 8000), (89 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (683721 / 166400000)⟩, .packed⟩

theorem four093_valid : four093.valid = true := by decide +kernel

def four094 : DirectCell :=
  ⟨⟨(1863 / 8000), (11189 / 48000), (1 / 5), (167 / 800), 4, .empty⟩, (.separate none none), ⟨10, 0, (11189 / 1920000)⟩, (.standard 1 (125193721 / 2457600000))⟩

theorem four094_valid : four094.valid = true := by decide +kernel

def four095 : DirectCell :=
  ⟨⟨(1863 / 8000), (11189 / 48000), (167 / 800), (11 / 50), 4, .empty⟩, .paired, ⟨12, 0, (123079 / 25600000)⟩, .packed⟩

theorem four095_valid : four095.valid = true := by decide +kernel

def four096 : DirectCell :=
  ⟨⟨(1863 / 8000), (11189 / 48000), (11 / 50), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (4106363 / 998400000)⟩, .packed⟩

theorem four096_valid : four096.valid = true := by decide +kernel

def four097 : DirectCell :=
  ⟨⟨(11189 / 48000), (7 / 30), (1 / 5), (167 / 800), 4, .empty⟩, (.separate none none), ⟨10, 0, (7 / 1200)⟩, (.standard 1 (78323 / 1536000))⟩

theorem four097_valid : four097.valid = true := by decide +kernel

def four098 : DirectCell :=
  ⟨⟨(11189 / 48000), (7 / 30), (167 / 800), (87 / 400), 4, .empty⟩, .paired, ⟨12, 0, (77 / 16000)⟩, .packed⟩

theorem four098_valid : four098.valid = true := by decide +kernel

def four099 : DirectCell :=
  ⟨⟨(11189 / 48000), (7 / 30), (87 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨13, (1 / 3900), (2729 / 624000)⟩, .packed⟩

theorem four099_valid : four099.valid = true := by decide +kernel

def four100 : DirectCell :=
  ⟨⟨(7 / 30), (1121 / 4800), (1 / 5), (67 / 320), 4, .empty⟩, (.separate none none), ⟨10, 0, (1121 / 192000)⟩, (.standard 1 (5032169 / 98304000))⟩

theorem four100_valid : four100.valid = true := by decide +kernel

def four101 : DirectCell :=
  ⟨⟨(7 / 30), (1121 / 4800), (67 / 320), (351 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (14573 / 3072000)⟩, .packed⟩

theorem four101_valid : four101.valid = true := by decide +kernel

def four102 : DirectCell :=
  ⟨⟨(7 / 30), (1121 / 4800), (351 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (411407 / 99840000)⟩, .packed⟩

theorem four102_valid : four102.valid = true := by decide +kernel

def four103 : DirectCell :=
  ⟨⟨(1121 / 4800), (187 / 800), (1 / 5), (67 / 320), 4, .empty⟩, (.separate none none), ⟨10, 0, (187 / 32000)⟩, (.standard 1 (839443 / 16384000))⟩

theorem four103_valid : four103.valid = true := by decide +kernel

def four104 : DirectCell :=
  ⟨⟨(1121 / 4800), (187 / 800), (67 / 320), (87 / 400), 4, .empty⟩, (.separate none none), ⟨12, 0, (2431 / 512000)⟩, .packed⟩

theorem four104_valid : four104.valid = true := by decide +kernel

def four105 : DirectCell :=
  ⟨⟨(1121 / 4800), (187 / 800), (87 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (68629 / 15360000)⟩, .packed⟩

theorem four105_valid : four105.valid = true := by decide +kernel

def four106 : DirectCell :=
  ⟨⟨(187 / 800), (1123 / 4800), (1 / 5), (67 / 320), 4, .empty⟩, (.separate none none), ⟨10, 0, (1123 / 192000)⟩, (.standard 1 (5041147 / 98304000))⟩

theorem four106_valid : four106.valid = true := by decide +kernel

def four107 : DirectCell :=
  ⟨⟨(187 / 800), (1123 / 4800), (67 / 320), (87 / 400), 4, .empty⟩, (.separate none none), ⟨12, 0, (14599 / 3072000)⟩, .packed⟩

theorem four107_valid : four107.valid = true := by decide +kernel

def four108 : DirectCell :=
  ⟨⟨(187 / 800), (1123 / 4800), (87 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (412141 / 92160000)⟩, .packed⟩

theorem four108_valid : four108.valid = true := by decide +kernel

def four109 : DirectCell :=
  ⟨⟨(1123 / 4800), (281 / 1200), (1 / 5), (67 / 320), 4, .empty⟩, (.separate none none), ⟨10, 0, (281 / 48000)⟩, (.standard 1 (1261409 / 24576000))⟩

theorem four109_valid : four109.valid = true := by decide +kernel

def four110 : DirectCell :=
  ⟨⟨(1123 / 4800), (281 / 1200), (67 / 320), (87 / 400), 4, .empty⟩, (.separate none none), ⟨12, 0, (3653 / 768000)⟩, .packed⟩

theorem four110_valid : four110.valid = true := by decide +kernel

def four111 : DirectCell :=
  ⟨⟨(1123 / 4800), (281 / 1200), (87 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (103127 / 23040000)⟩, .packed⟩

theorem four111_valid : four111.valid = true := by decide +kernel

def four112 : DirectCell :=
  ⟨⟨(281 / 1200), (15 / 64), (1 / 5), (67 / 320), 4, .empty⟩, (.separate none none), ⟨10, 0, (3 / 512)⟩, (.standard 1 (13467 / 262144))⟩

theorem four112_valid : four112.valid = true := by decide +kernel

def four113 : DirectCell :=
  ⟨⟨(281 / 1200), (15 / 64), (67 / 320), (87 / 400), 4, .empty⟩, (.separate none none), ⟨12, 0, (39 / 8192)⟩, .packed⟩

theorem four113_valid : four113.valid = true := by decide +kernel

def four114 : DirectCell :=
  ⟨⟨(281 / 1200), (15 / 64), (87 / 400), (367 / 1600), 4, .empty⟩, .paired, ⟨12, 0, (367 / 81920)⟩, .packed⟩

theorem four114_valid : four114.valid = true := by decide +kernel

def four115 : DirectCell :=
  ⟨⟨(15 / 64), (563 / 2400), (1 / 5), (21 / 100), 4, .empty⟩, (.separate none none), ⟨10, 0, (563 / 96000)⟩, (.standard 1 (264047 / 5120000))⟩

theorem four115_valid : four115.valid = true := by decide +kernel

def four116 : DirectCell :=
  ⟨⟨(15 / 64), (563 / 2400), (21 / 100), (349 / 1600), 4, .empty⟩, (.separate none none), ⟨12, 0, (563 / 120000)⟩, .packed⟩

theorem four116_valid : four116.valid = true := by decide +kernel

def four117 : DirectCell :=
  ⟨⟨(15 / 64), (563 / 2400), (349 / 1600), (367 / 1600), 4, .empty⟩, .paired, ⟨13, (7 / 32000), (217541 / 49920000)⟩, .packed⟩

theorem four117_valid : four117.valid = true := by decide +kernel

def four118 : DirectCell :=
  ⟨⟨(563 / 2400), (1127 / 4800), (1 / 5), (21 / 100), 4, .empty⟩, (.separate none none), ⟨10, 0, (1127 / 192000)⟩, (.standard 1 (528563 / 10240000))⟩

theorem four118_valid : four118.valid = true := by decide +kernel

def four119 : DirectCell :=
  ⟨⟨(563 / 2400), (1127 / 4800), (21 / 100), (7 / 32), 4, .empty⟩, (.separate none none), ⟨12, 0, (1127 / 240000)⟩, .packed⟩

theorem four119_valid : four119.valid = true := by decide +kernel

def four120 : DirectCell :=
  ⟨⟨(563 / 2400), (1127 / 4800), (7 / 32), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (413609 / 99840000)⟩, .packed⟩

theorem four120_valid : four120.valid = true := by decide +kernel

def four121 : DirectCell :=
  ⟨⟨(1127 / 4800), (47 / 200), (1 / 5), (21 / 100), 4, .empty⟩, (.separate none none), ⟨10, 0, (47 / 8000)⟩, (.standard 1 (66129 / 1280000))⟩

theorem four121_valid : four121.valid = true := by decide +kernel

def four122 : DirectCell :=
  ⟨⟨(1127 / 4800), (47 / 200), (21 / 100), (7 / 32), 4, .empty⟩, (.separate none none), ⟨12, 0, (47 / 10000)⟩, .packed⟩

theorem four122_valid : four122.valid = true := by decide +kernel

def four123 : DirectCell :=
  ⟨⟨(1127 / 4800), (47 / 200), (7 / 32), (367 / 1600), 4, .empty⟩, .paired, ⟨13, 0, (17249 / 4160000)⟩, .packed⟩

theorem four123_valid : four123.valid = true := by decide +kernel

def fourSlabs : List DirectSlab := [
  ⟨(41 / 180), (821 / 3600), [⟨four000, four000_valid⟩, ⟨four001, four001_valid⟩, ⟨four002, four002_valid⟩]⟩,
  ⟨(821 / 3600), (137 / 600), [⟨four003, four003_valid⟩, ⟨four004, four004_valid⟩, ⟨four005, four005_valid⟩]⟩,
  ⟨(137 / 600), (823 / 3600), [⟨four006, four006_valid⟩, ⟨four007, four007_valid⟩, ⟨four008, four008_valid⟩]⟩,
  ⟨(823 / 3600), (103 / 450), [⟨four009, four009_valid⟩, ⟨four010, four010_valid⟩, ⟨four011, four011_valid⟩]⟩,
  ⟨(103 / 450), (11 / 48), [⟨four012, four012_valid⟩, ⟨four013, four013_valid⟩, ⟨four014, four014_valid⟩, ⟨four015, four015_valid⟩]⟩,
  ⟨(11 / 48), (413 / 1800), [⟨four016, four016_valid⟩, ⟨four017, four017_valid⟩, ⟨four018, four018_valid⟩, ⟨four019, four019_valid⟩]⟩,
  ⟨(413 / 1800), (827 / 3600), [⟨four020, four020_valid⟩, ⟨four021, four021_valid⟩, ⟨four022, four022_valid⟩, ⟨four023, four023_valid⟩]⟩,
  ⟨(827 / 3600), (23 / 100), [⟨four024, four024_valid⟩, ⟨four025, four025_valid⟩, ⟨four026, four026_valid⟩, ⟨four027, four027_valid⟩]⟩,
  ⟨(23 / 100), (2393 / 10400), [⟨four028, four028_valid⟩, ⟨four029, four029_valid⟩, ⟨four030, four030_valid⟩]⟩,
  ⟨(2393 / 10400), (1197 / 5200), [⟨four031, four031_valid⟩, ⟨four032, four032_valid⟩, ⟨four033, four033_valid⟩]⟩,
  ⟨(1197 / 5200), (479 / 2080), [⟨four034, four034_valid⟩, ⟨four035, four035_valid⟩, ⟨four036, four036_valid⟩]⟩,
  ⟨(479 / 2080), (599 / 2600), [⟨four037, four037_valid⟩, ⟨four038, four038_valid⟩, ⟨four039, four039_valid⟩]⟩,
  ⟨(599 / 2600), (2397 / 10400), [⟨four040, four040_valid⟩, ⟨four041, four041_valid⟩, ⟨four042, four042_valid⟩]⟩,
  ⟨(2397 / 10400), (1199 / 5200), [⟨four043, four043_valid⟩, ⟨four044, four044_valid⟩, ⟨four045, four045_valid⟩]⟩,
  ⟨(1199 / 5200), (2399 / 10400), [⟨four046, four046_valid⟩, ⟨four047, four047_valid⟩, ⟨four048, four048_valid⟩]⟩,
  ⟨(2399 / 10400), (3 / 13), [⟨four049, four049_valid⟩, ⟨four050, four050_valid⟩, ⟨four051, four051_valid⟩]⟩,
  ⟨(3 / 13), (48019 / 208000), [⟨four052, four052_valid⟩, ⟨four053, four053_valid⟩, ⟨four054, four054_valid⟩]⟩,
  ⟨(48019 / 208000), (24019 / 104000), [⟨four055, four055_valid⟩, ⟨four056, four056_valid⟩, ⟨four057, four057_valid⟩]⟩,
  ⟨(24019 / 104000), (48057 / 208000), [⟨four058, four058_valid⟩, ⟨four059, four059_valid⟩, ⟨four060, four060_valid⟩]⟩,
  ⟨(48057 / 208000), (12019 / 52000), [⟨four061, four061_valid⟩, ⟨four062, four062_valid⟩, ⟨four063, four063_valid⟩]⟩,
  ⟨(12019 / 52000), (9619 / 41600), [⟨four064, four064_valid⟩, ⟨four065, four065_valid⟩, ⟨four066, four066_valid⟩]⟩,
  ⟨(9619 / 41600), (24057 / 104000), [⟨four067, four067_valid⟩, ⟨four068, four068_valid⟩, ⟨four069, four069_valid⟩]⟩,
  ⟨(24057 / 104000), (48133 / 208000), [⟨four070, four070_valid⟩, ⟨four071, four071_valid⟩, ⟨four072, four072_valid⟩]⟩,
  ⟨(48133 / 208000), (463 / 2000), [⟨four073, four073_valid⟩, ⟨four074, four074_valid⟩, ⟨four075, four075_valid⟩]⟩,
  ⟨(463 / 2000), (11123 / 48000), [⟨four076, four076_valid⟩, ⟨four077, four077_valid⟩, ⟨four078, four078_valid⟩]⟩,
  ⟨(11123 / 48000), (5567 / 24000), [⟨four079, four079_valid⟩, ⟨four080, four080_valid⟩, ⟨four081, four081_valid⟩]⟩,
  ⟨(5567 / 24000), (743 / 3200), [⟨four082, four082_valid⟩, ⟨four083, four083_valid⟩, ⟨four084, four084_valid⟩]⟩,
  ⟨(743 / 3200), (2789 / 12000), [⟨four085, four085_valid⟩, ⟨four086, four086_valid⟩, ⟨four087, four087_valid⟩]⟩,
  ⟨(2789 / 12000), (11167 / 48000), [⟨four088, four088_valid⟩, ⟨four089, four089_valid⟩, ⟨four090, four090_valid⟩]⟩,
  ⟨(11167 / 48000), (1863 / 8000), [⟨four091, four091_valid⟩, ⟨four092, four092_valid⟩, ⟨four093, four093_valid⟩]⟩,
  ⟨(1863 / 8000), (11189 / 48000), [⟨four094, four094_valid⟩, ⟨four095, four095_valid⟩, ⟨four096, four096_valid⟩]⟩,
  ⟨(11189 / 48000), (7 / 30), [⟨four097, four097_valid⟩, ⟨four098, four098_valid⟩, ⟨four099, four099_valid⟩]⟩,
  ⟨(7 / 30), (1121 / 4800), [⟨four100, four100_valid⟩, ⟨four101, four101_valid⟩, ⟨four102, four102_valid⟩]⟩,
  ⟨(1121 / 4800), (187 / 800), [⟨four103, four103_valid⟩, ⟨four104, four104_valid⟩, ⟨four105, four105_valid⟩]⟩,
  ⟨(187 / 800), (1123 / 4800), [⟨four106, four106_valid⟩, ⟨four107, four107_valid⟩, ⟨four108, four108_valid⟩]⟩,
  ⟨(1123 / 4800), (281 / 1200), [⟨four109, four109_valid⟩, ⟨four110, four110_valid⟩, ⟨four111, four111_valid⟩]⟩,
  ⟨(281 / 1200), (15 / 64), [⟨four112, four112_valid⟩, ⟨four113, four113_valid⟩, ⟨four114, four114_valid⟩]⟩,
  ⟨(15 / 64), (563 / 2400), [⟨four115, four115_valid⟩, ⟨four116, four116_valid⟩, ⟨four117, four117_valid⟩]⟩,
  ⟨(563 / 2400), (1127 / 4800), [⟨four118, four118_valid⟩, ⟨four119, four119_valid⟩, ⟨four120, four120_valid⟩]⟩,
  ⟨(1127 / 4800), (47 / 200), [⟨four121, four121_valid⟩, ⟨four122, four122_valid⟩, ⟨four123, four123_valid⟩]⟩
]

theorem fourSlabs_cover :
    directSlabCoverOK (41 / 180) (47 / 200) (1 / 5) (367 / 1600) fourSlabs = true := by
  decide +kernel

end Erdos361.Certificates.Row25Upper
