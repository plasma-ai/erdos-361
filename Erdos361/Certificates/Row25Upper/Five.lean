module

public import Erdos361.Certificates.Row25Upper.Cover

/-! # Exact direct five-window cells for Row 25 -/

@[expose] public section

namespace Erdos361.Certificates.Row25Upper

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def five000 : DirectCell :=
  ⟨⟨(41 / 180), (821 / 3600), (1593 / 8000), (1 / 5), 5, .empty⟩, .paired, ⟨10, 0, (821 / 144000)⟩, (.standard 1 (55007 / 1152000))⟩

theorem five000_valid : five000.valid = true := by decide +kernel

def five001 : DirectCell :=
  ⟨⟨(821 / 3600), (137 / 600), (1593 / 8000), (399 / 2000), 5, .empty⟩, .paired, ⟨10, 0, (18221 / 3200000)⟩, (.standard 1 (1220807 / 25600000))⟩

theorem five001_valid : five001.valid = true := by decide +kernel

def five002 : DirectCell :=
  ⟨⟨(821 / 3600), (137 / 600), (399 / 2000), (1 / 5), 5, .empty⟩, .paired, ⟨10, 0, (137 / 24000)⟩, (.standard 1 (9179 / 192000))⟩

theorem five002_valid : five002.valid = true := by decide +kernel

def five003 : DirectCell :=
  ⟨⟨(137 / 600), (823 / 3600), (1593 / 8000), (399 / 2000), 5, .empty⟩, (.separate none none), ⟨10, 0, (109459 / 19200000)⟩, (.standard 1 (7333753 / 153600000))⟩

theorem five003_valid : five003.valid = true := by decide +kernel

def five004 : DirectCell :=
  ⟨⟨(137 / 600), (823 / 3600), (399 / 2000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (823 / 144000)⟩, (.standard 1 (55141 / 1152000))⟩

theorem five004_valid : five004.valid = true := by decide +kernel

def five005 : DirectCell :=
  ⟨⟨(823 / 3600), (103 / 450), (1593 / 8000), (1597 / 8000), 5, .empty⟩, (.separate none none), ⟨10, 0, (164491 / 28800000)⟩, (.standard 1 (11020897 / 230400000))⟩

theorem five005_valid : five005.valid = true := by decide +kernel

def five006 : DirectCell :=
  ⟨⟨(823 / 3600), (103 / 450), (1597 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (103 / 18000)⟩, (.standard 1 (6901 / 144000))⟩

theorem five006_valid : five006.valid = true := by decide +kernel

def five007 : DirectCell :=
  ⟨⟨(103 / 450), (11 / 48), (1593 / 8000), (799 / 4000), 5, .empty⟩, (.separate none none), ⟨10, 0, (8789 / 1536000)⟩, (.standard 1 (588863 / 12288000))⟩

theorem five007_valid : five007.valid = true := by decide +kernel

def five008 : DirectCell :=
  ⟨⟨(103 / 450), (11 / 48), (799 / 4000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (11 / 1920)⟩, (.standard 1 (737 / 15360))⟩

theorem five008_valid : five008.valid = true := by decide +kernel

def five009 : DirectCell :=
  ⟨⟨(11 / 48), (413 / 1800), (1593 / 8000), (1599 / 8000), 5, .empty⟩, (.separate none none), ⟨10, 0, (220129 / 38400000)⟩, (.standard 1 (14748643 / 307200000))⟩

theorem five009_valid : five009.valid = true := by decide +kernel

def five010 : DirectCell :=
  ⟨⟨(11 / 48), (413 / 1800), (1599 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (413 / 72000)⟩, (.standard 1 (27671 / 576000))⟩

theorem five010_valid : five010.valid = true := by decide +kernel

def five011 : DirectCell :=
  ⟨⟨(413 / 1800), (827 / 3600), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (827 / 144000)⟩, (.standard 1 (55409 / 1152000))⟩

theorem five011_valid : five011.valid = true := by decide +kernel

def five012 : DirectCell :=
  ⟨⟨(827 / 3600), (23 / 100), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (23 / 4000)⟩, (.standard 1 (1541 / 32000))⟩

theorem five012_valid : five012.valid = true := by decide +kernel

def five013 : DirectCell :=
  ⟨⟨(23 / 100), (2393 / 10400), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (2393 / 416000)⟩, (.standard 1 (160331 / 3328000))⟩

theorem five013_valid : five013.valid = true := by decide +kernel

def five014 : DirectCell :=
  ⟨⟨(2393 / 10400), (1197 / 5200), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (1197 / 208000)⟩, (.standard 1 (80199 / 1664000))⟩

theorem five014_valid : five014.valid = true := by decide +kernel

def five015 : DirectCell :=
  ⟨⟨(1197 / 5200), (479 / 2080), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (479 / 83200)⟩, (.standard 1 (32093 / 665600))⟩

theorem five015_valid : five015.valid = true := by decide +kernel

def five016 : DirectCell :=
  ⟨⟨(479 / 2080), (599 / 2600), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (599 / 104000)⟩, (.standard 1 (40133 / 832000))⟩

theorem five016_valid : five016.valid = true := by decide +kernel

def five017 : DirectCell :=
  ⟨⟨(599 / 2600), (2397 / 10400), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (2397 / 416000)⟩, (.standard 1 (160599 / 3328000))⟩

theorem five017_valid : five017.valid = true := by decide +kernel

def five018 : DirectCell :=
  ⟨⟨(2397 / 10400), (1199 / 5200), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (1199 / 208000)⟩, (.standard 1 (80333 / 1664000))⟩

theorem five018_valid : five018.valid = true := by decide +kernel

def five019 : DirectCell :=
  ⟨⟨(1199 / 5200), (2399 / 10400), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (2399 / 416000)⟩, (.standard 1 (160733 / 3328000))⟩

theorem five019_valid : five019.valid = true := by decide +kernel

def five020 : DirectCell :=
  ⟨⟨(2399 / 10400), (3 / 13), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (3 / 520)⟩, (.standard 1 (201 / 4160))⟩

theorem five020_valid : five020.valid = true := by decide +kernel

def five021 : DirectCell :=
  ⟨⟨(3 / 13), (48019 / 208000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (48019 / 8320000)⟩, (.standard 1 (3217273 / 66560000))⟩

theorem five021_valid : five021.valid = true := by decide +kernel

def five022 : DirectCell :=
  ⟨⟨(48019 / 208000), (24019 / 104000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (24019 / 4160000)⟩, (.standard 1 (1609273 / 33280000))⟩

theorem five022_valid : five022.valid = true := by decide +kernel

def five023 : DirectCell :=
  ⟨⟨(24019 / 104000), (48057 / 208000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (48057 / 8320000)⟩, (.standard 1 (3219819 / 66560000))⟩

theorem five023_valid : five023.valid = true := by decide +kernel

def five024 : DirectCell :=
  ⟨⟨(48057 / 208000), (12019 / 52000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (12019 / 2080000)⟩, (.standard 1 (805273 / 16640000))⟩

theorem five024_valid : five024.valid = true := by decide +kernel

def five025 : DirectCell :=
  ⟨⟨(12019 / 52000), (9619 / 41600), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (9619 / 1664000)⟩, (.standard 1 (644473 / 13312000))⟩

theorem five025_valid : five025.valid = true := by decide +kernel

def five026 : DirectCell :=
  ⟨⟨(9619 / 41600), (24057 / 104000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (24057 / 4160000)⟩, (.standard 1 (1611819 / 33280000))⟩

theorem five026_valid : five026.valid = true := by decide +kernel

def five027 : DirectCell :=
  ⟨⟨(24057 / 104000), (48133 / 208000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (48133 / 8320000)⟩, (.standard 1 (3224911 / 66560000))⟩

theorem five027_valid : five027.valid = true := by decide +kernel

def five028 : DirectCell :=
  ⟨⟨(48133 / 208000), (463 / 2000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (463 / 80000)⟩, (.standard 1 (31021 / 640000))⟩

theorem five028_valid : five028.valid = true := by decide +kernel

def five029 : DirectCell :=
  ⟨⟨(463 / 2000), (11123 / 48000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (11123 / 1920000)⟩, (.standard 1 (745241 / 15360000))⟩

theorem five029_valid : five029.valid = true := by decide +kernel

def five030 : DirectCell :=
  ⟨⟨(11123 / 48000), (5567 / 24000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (5567 / 960000)⟩, (.standard 1 (372989 / 7680000))⟩

theorem five030_valid : five030.valid = true := by decide +kernel

def five031 : DirectCell :=
  ⟨⟨(5567 / 24000), (743 / 3200), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (743 / 128000)⟩, (.standard 1 (49781 / 1024000))⟩

theorem five031_valid : five031.valid = true := by decide +kernel

def five032 : DirectCell :=
  ⟨⟨(743 / 3200), (2789 / 12000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (2789 / 480000)⟩, (.standard 1 (186863 / 3840000))⟩

theorem five032_valid : five032.valid = true := by decide +kernel

def five033 : DirectCell :=
  ⟨⟨(2789 / 12000), (11167 / 48000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (11167 / 1920000)⟩, (.standard 1 (748189 / 15360000))⟩

theorem five033_valid : five033.valid = true := by decide +kernel

def five034 : DirectCell :=
  ⟨⟨(11167 / 48000), (1863 / 8000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (1863 / 320000)⟩, (.standard 1 (124821 / 2560000))⟩

theorem five034_valid : five034.valid = true := by decide +kernel

def five035 : DirectCell :=
  ⟨⟨(1863 / 8000), (11189 / 48000), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (11189 / 1920000)⟩, (.standard 1 (749663 / 15360000))⟩

theorem five035_valid : five035.valid = true := by decide +kernel

def five036 : DirectCell :=
  ⟨⟨(11189 / 48000), (7 / 30), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (7 / 1200)⟩, (.standard 1 (469 / 9600))⟩

theorem five036_valid : five036.valid = true := by decide +kernel

def five037 : DirectCell :=
  ⟨⟨(7 / 30), (1121 / 4800), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (1121 / 192000)⟩, (.standard 1 (75107 / 1536000))⟩

theorem five037_valid : five037.valid = true := by decide +kernel

def five038 : DirectCell :=
  ⟨⟨(1121 / 4800), (187 / 800), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (187 / 32000)⟩, (.standard 1 (12529 / 256000))⟩

theorem five038_valid : five038.valid = true := by decide +kernel

def five039 : DirectCell :=
  ⟨⟨(187 / 800), (1123 / 4800), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (1123 / 192000)⟩, (.standard 1 (75241 / 1536000))⟩

theorem five039_valid : five039.valid = true := by decide +kernel

def five040 : DirectCell :=
  ⟨⟨(1123 / 4800), (281 / 1200), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (281 / 48000)⟩, (.standard 1 (18827 / 384000))⟩

theorem five040_valid : five040.valid = true := by decide +kernel

def five041 : DirectCell :=
  ⟨⟨(281 / 1200), (15 / 64), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (3 / 512)⟩, (.standard 1 (201 / 4096))⟩

theorem five041_valid : five041.valid = true := by decide +kernel

def five042 : DirectCell :=
  ⟨⟨(15 / 64), (563 / 2400), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (563 / 96000)⟩, (.standard 1 (37721 / 768000))⟩

theorem five042_valid : five042.valid = true := by decide +kernel

def five043 : DirectCell :=
  ⟨⟨(563 / 2400), (1127 / 4800), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (1127 / 192000)⟩, (.standard 1 (75509 / 1536000))⟩

theorem five043_valid : five043.valid = true := by decide +kernel

def five044 : DirectCell :=
  ⟨⟨(1127 / 4800), (47 / 200), (1593 / 8000), (1 / 5), 5, .empty⟩, (.separate none none), ⟨10, 0, (47 / 8000)⟩, (.standard 1 (3149 / 64000))⟩

theorem five044_valid : five044.valid = true := by decide +kernel

def fiveSlabs : List DirectSlab := [
  ⟨(41 / 180), (821 / 3600), [⟨five000, five000_valid⟩]⟩,
  ⟨(821 / 3600), (137 / 600), [⟨five001, five001_valid⟩, ⟨five002, five002_valid⟩]⟩,
  ⟨(137 / 600), (823 / 3600), [⟨five003, five003_valid⟩, ⟨five004, five004_valid⟩]⟩,
  ⟨(823 / 3600), (103 / 450), [⟨five005, five005_valid⟩, ⟨five006, five006_valid⟩]⟩,
  ⟨(103 / 450), (11 / 48), [⟨five007, five007_valid⟩, ⟨five008, five008_valid⟩]⟩,
  ⟨(11 / 48), (413 / 1800), [⟨five009, five009_valid⟩, ⟨five010, five010_valid⟩]⟩,
  ⟨(413 / 1800), (827 / 3600), [⟨five011, five011_valid⟩]⟩,
  ⟨(827 / 3600), (23 / 100), [⟨five012, five012_valid⟩]⟩,
  ⟨(23 / 100), (2393 / 10400), [⟨five013, five013_valid⟩]⟩,
  ⟨(2393 / 10400), (1197 / 5200), [⟨five014, five014_valid⟩]⟩,
  ⟨(1197 / 5200), (479 / 2080), [⟨five015, five015_valid⟩]⟩,
  ⟨(479 / 2080), (599 / 2600), [⟨five016, five016_valid⟩]⟩,
  ⟨(599 / 2600), (2397 / 10400), [⟨five017, five017_valid⟩]⟩,
  ⟨(2397 / 10400), (1199 / 5200), [⟨five018, five018_valid⟩]⟩,
  ⟨(1199 / 5200), (2399 / 10400), [⟨five019, five019_valid⟩]⟩,
  ⟨(2399 / 10400), (3 / 13), [⟨five020, five020_valid⟩]⟩,
  ⟨(3 / 13), (48019 / 208000), [⟨five021, five021_valid⟩]⟩,
  ⟨(48019 / 208000), (24019 / 104000), [⟨five022, five022_valid⟩]⟩,
  ⟨(24019 / 104000), (48057 / 208000), [⟨five023, five023_valid⟩]⟩,
  ⟨(48057 / 208000), (12019 / 52000), [⟨five024, five024_valid⟩]⟩,
  ⟨(12019 / 52000), (9619 / 41600), [⟨five025, five025_valid⟩]⟩,
  ⟨(9619 / 41600), (24057 / 104000), [⟨five026, five026_valid⟩]⟩,
  ⟨(24057 / 104000), (48133 / 208000), [⟨five027, five027_valid⟩]⟩,
  ⟨(48133 / 208000), (463 / 2000), [⟨five028, five028_valid⟩]⟩,
  ⟨(463 / 2000), (11123 / 48000), [⟨five029, five029_valid⟩]⟩,
  ⟨(11123 / 48000), (5567 / 24000), [⟨five030, five030_valid⟩]⟩,
  ⟨(5567 / 24000), (743 / 3200), [⟨five031, five031_valid⟩]⟩,
  ⟨(743 / 3200), (2789 / 12000), [⟨five032, five032_valid⟩]⟩,
  ⟨(2789 / 12000), (11167 / 48000), [⟨five033, five033_valid⟩]⟩,
  ⟨(11167 / 48000), (1863 / 8000), [⟨five034, five034_valid⟩]⟩,
  ⟨(1863 / 8000), (11189 / 48000), [⟨five035, five035_valid⟩]⟩,
  ⟨(11189 / 48000), (7 / 30), [⟨five036, five036_valid⟩]⟩,
  ⟨(7 / 30), (1121 / 4800), [⟨five037, five037_valid⟩]⟩,
  ⟨(1121 / 4800), (187 / 800), [⟨five038, five038_valid⟩]⟩,
  ⟨(187 / 800), (1123 / 4800), [⟨five039, five039_valid⟩]⟩,
  ⟨(1123 / 4800), (281 / 1200), [⟨five040, five040_valid⟩]⟩,
  ⟨(281 / 1200), (15 / 64), [⟨five041, five041_valid⟩]⟩,
  ⟨(15 / 64), (563 / 2400), [⟨five042, five042_valid⟩]⟩,
  ⟨(563 / 2400), (1127 / 4800), [⟨five043, five043_valid⟩]⟩,
  ⟨(1127 / 4800), (47 / 200), [⟨five044, five044_valid⟩]⟩
]

theorem fiveSlabs_cover :
    directSlabCoverOK (41 / 180) (47 / 200) (1593 / 8000) (1 / 5) fiveSlabs = true := by
  decide +kernel

end Erdos361.Certificates.Row25Upper
