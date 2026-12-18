module

public import Erdos361.UpperBound.Rows.Row0Ranges.G38Cell
import all Erdos361.UpperBound.Rows.Row0Ranges.G38Cover

/-! # Half-open G38 cells at equality -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row0Ranges

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private def Covers (l u : ℚ) : Prop :=
  ∀ a : ℝ, (l : ℝ) ≤ a → a < u →
    ∃ c : G38Cell, (c.lo : ℝ) ≤ a ∧ a < c.hi ∧ c.valid

private theorem Covers.join {l m u : ℚ} (hl : Covers l m) (hu : Covers m u) :
    Covers l u := by
  intro a ha hb
  rcases lt_or_ge a (m : ℝ) with h | h
  · exact hl a ha h
  · exact hu a h hb

private theorem cell_cover (c : G38Cell) (hc : c.valid) : Covers c.lo c.hi :=
  fun _ hl hu => ⟨c, hl, hu, hc⟩

private theorem cover000 : Covers (2 / 45) (161 / 3600) :=
  cell_cover cell000 (by decide +kernel)

private theorem cover001 : Covers (161 / 3600) (323 / 7200) :=
  cell_cover cell001 (by decide +kernel)

private theorem cover002 : Covers (323 / 7200) (647 / 14400) :=
  cell_cover cell002 (by decide +kernel)

private theorem cover003 : Covers (647 / 14400) (259 / 5760) :=
  cell_cover cell003 (by decide +kernel)

private theorem cover004 : Covers (259 / 5760) (9 / 200) :=
  cell_cover cell004 (by decide +kernel)

private theorem cover005 : Covers (9 / 200) (649 / 14400) :=
  cell_cover cell005 (by decide +kernel)

private theorem cover006 : Covers (649 / 14400) (13 / 288) :=
  cell_cover cell006 (by decide +kernel)

private theorem cover007 : Covers (13 / 288) (163 / 3600) :=
  cell_cover cell007 (by decide +kernel)

private theorem cover008 : Covers (163 / 3600) (41 / 900) :=
  cell_cover cell008 (by decide +kernel)

private theorem cover009 : Covers (41 / 900) (11 / 240) :=
  cell_cover cell009 (by decide +kernel)

private theorem cover010 : Covers (11 / 240) (661 / 14400) :=
  cell_cover cell010 (by decide +kernel)

private theorem cover011 : Covers (661 / 14400) (331 / 7200) :=
  cell_cover cell011 (by decide +kernel)

private theorem cover012 : Covers (331 / 7200) (83 / 1800) :=
  cell_cover cell012 (by decide +kernel)

private theorem cover013 : Covers (83 / 1800) (167 / 3600) :=
  cell_cover cell013 (by decide +kernel)

private theorem cover014 : Covers (167 / 3600) (67 / 1440) :=
  cell_cover cell014 (by decide +kernel)

private theorem cover015 : Covers (67 / 1440) (7 / 150) :=
  cell_cover cell015 (by decide +kernel)

private theorem cover016 : Covers (7 / 150) (3 / 64) :=
  cell_cover cell016 (by decide +kernel)

private theorem cover017 : Covers (3 / 64) (451 / 9600) :=
  cell_cover cell017 (by decide +kernel)

private theorem cover018 : Covers (451 / 9600) (113 / 2400) :=
  cell_cover cell018 (by decide +kernel)

private theorem cover019 : Covers (113 / 2400) (151 / 3200) :=
  cell_cover cell019 (by decide +kernel)

private theorem cover020 : Covers (151 / 3200) (227 / 4800) :=
  cell_cover cell020 (by decide +kernel)

private theorem cover021 : Covers (227 / 4800) (91 / 1920) :=
  cell_cover cell021 (by decide +kernel)

private theorem cover022 : Covers (91 / 1920) (19 / 400) :=
  cell_cover cell022 (by decide +kernel)

private theorem cover023 : Covers (19 / 400) (457 / 9600) :=
  cell_cover cell023 (by decide +kernel)

private theorem cover024 : Covers (457 / 9600) (229 / 4800) :=
  cell_cover cell024 (by decide +kernel)

private theorem cover025 : Covers (229 / 4800) (153 / 3200) :=
  cell_cover cell025 (by decide +kernel)

private theorem cover026 : Covers (153 / 3200) (23 / 480) :=
  cell_cover cell026 (by decide +kernel)

private theorem cover027 : Covers (23 / 480) (461 / 9600) :=
  cell_cover cell027 (by decide +kernel)

private theorem cover028 : Covers (461 / 9600) (923 / 19200) :=
  cell_cover cell028 (by decide +kernel)

private theorem cover029 : Covers (923 / 19200) (77 / 1600) :=
  cell_cover cell029 (by decide +kernel)

private theorem cover030 : Covers (77 / 1600) (37 / 768) :=
  cell_cover cell030 (by decide +kernel)

private theorem cover031 : Covers (37 / 768) (463 / 9600) :=
  cell_cover cell031 (by decide +kernel)

private theorem cover032 : Covers (463 / 9600) (29 / 600) :=
  cell_cover cell032 (by decide +kernel)

private theorem cover033 : Covers (29 / 600) (31 / 640) :=
  cell_cover cell033 (by decide +kernel)

private theorem cover034 : Covers (31 / 640) (233 / 4800) :=
  cell_cover cell034 (by decide +kernel)

private theorem cover035 : Covers (233 / 4800) (467 / 9600) :=
  cell_cover cell035 (by decide +kernel)

private theorem cover036 : Covers (467 / 9600) (39 / 800) :=
  cell_cover cell036 (by decide +kernel)

private theorem cover037 : Covers (39 / 800) (469 / 9600) :=
  cell_cover cell037 (by decide +kernel)

private theorem cover038 : Covers (469 / 9600) (47 / 960) :=
  cell_cover cell038 (by decide +kernel)

private theorem cover039 : Covers (47 / 960) (157 / 3200) :=
  cell_cover cell039 (by decide +kernel)

private theorem cover040 : Covers (157 / 3200) (59 / 1200) :=
  cell_cover cell040 (by decide +kernel)

private theorem cover041 : Covers (59 / 1200) (79 / 1600) :=
  cell_cover cell041 (by decide +kernel)

private theorem cover042 : Covers (79 / 1600) (119 / 2400) :=
  cell_cover cell042 (by decide +kernel)

private theorem cover043 : Covers (119 / 2400) (1 / 20) :=
  cell_cover cell043 (by decide +kernel)

private theorem cover044 : Covers (1 / 20) (37 / 720) :=
  cell_cover cell044 (by decide +kernel)

private theorem cover045 : Covers (37 / 720) (5 / 96) :=
  cell_cover cell045 (by decide +kernel)

private theorem cover046 : Covers (5 / 96) (151 / 2880) :=
  cell_cover cell046 (by decide +kernel)

private theorem cover047 : Covers (151 / 2880) (19 / 360) :=
  cell_cover cell047 (by decide +kernel)

private theorem cover048 : Covers (19 / 360) (17 / 320) :=
  cell_cover cell048 (by decide +kernel)

private theorem cover049 : Covers (17 / 320) (77 / 1440) :=
  cell_cover cell049 (by decide +kernel)

private theorem cover050 : Covers (77 / 1440) (31 / 576) :=
  cell_cover cell050 (by decide +kernel)

private theorem cover051 : Covers (31 / 576) (13 / 240) :=
  cell_cover cell051 (by decide +kernel)

private theorem cover052 : Covers (13 / 240) (313 / 5760) :=
  cell_cover cell052 (by decide +kernel)

private theorem cover053 : Covers (313 / 5760) (157 / 2880) :=
  cell_cover cell053 (by decide +kernel)

private theorem cover054 : Covers (157 / 2880) (629 / 11520) :=
  cell_cover cell054 (by decide +kernel)

private theorem cover055 : Covers (629 / 11520) (7 / 128) :=
  cell_cover cell055 (by decide +kernel)

private theorem cover056 : Covers (7 / 128) (79 / 1440) :=
  cell_cover cell056 (by decide +kernel)

private theorem cover057 : Covers (79 / 1440) (53 / 960) :=
  cell_cover cell057 (by decide +kernel)

private theorem cover058 : Covers (53 / 960) (1 / 18) :=
  cell_cover cell058 (by decide +kernel)

private theorem cover059 : Covers (1 / 18) (251 / 4500) :=
  cell_cover cell059 (by decide +kernel)

private theorem cover060 : Covers (251 / 4500) (7 / 125) :=
  cell_cover cell060 (by decide +kernel)

/-- Every scale before `7/125` lies strictly below the upper endpoint
of a checked cell. -/
theorem fourth_zero_g38_cover {a : ℝ} (ha : 2 / 45 ≤ a) (hu : a < 7 / 125) :
    ∃ c : G38Cell, (c.lo : ℝ) ≤ a ∧ a < c.hi ∧ c.valid := by
  have h : Covers (2 / 45) (7 / 125) :=
    Covers.join
      (Covers.join
        (Covers.join
          (Covers.join
            (Covers.join
              cover000
              (Covers.join cover001 cover002))
            (Covers.join
              (Covers.join cover003 cover004)
              (Covers.join cover005 cover006)))
          (Covers.join
            (Covers.join
              (Covers.join cover007 cover008)
              (Covers.join cover009 cover010))
            (Covers.join
              (Covers.join cover011 cover012)
              (Covers.join cover013 cover014))))
        (Covers.join
          (Covers.join
            (Covers.join
              cover015
              (Covers.join cover016 cover017))
            (Covers.join
              (Covers.join cover018 cover019)
              (Covers.join cover020 cover021)))
          (Covers.join
            (Covers.join
              (Covers.join cover022 cover023)
              (Covers.join cover024 cover025))
            (Covers.join
              (Covers.join cover026 cover027)
              (Covers.join cover028 cover029)))))
      (Covers.join
        (Covers.join
          (Covers.join
            (Covers.join
              cover030
              (Covers.join cover031 cover032))
            (Covers.join
              (Covers.join cover033 cover034)
              (Covers.join cover035 cover036)))
          (Covers.join
            (Covers.join
              (Covers.join cover037 cover038)
              (Covers.join cover039 cover040))
            (Covers.join
              (Covers.join cover041 cover042)
              (Covers.join cover043 cover044))))
        (Covers.join
          (Covers.join
            (Covers.join
              (Covers.join cover045 cover046)
              (Covers.join cover047 cover048))
            (Covers.join
              (Covers.join cover049 cover050)
              (Covers.join cover051 cover052)))
          (Covers.join
            (Covers.join
              (Covers.join cover053 cover054)
              (Covers.join cover055 cover056))
            (Covers.join
              (Covers.join cover057 cover058)
              (Covers.join cover059 cover060)))))
  exact h a (by push_cast; exact ha) (by push_cast; exact hu)

end Erdos361.Reciprocal
