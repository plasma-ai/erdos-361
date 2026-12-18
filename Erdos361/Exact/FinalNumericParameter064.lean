module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 64 through 79 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict64 : checkedParameterFourStrip64.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (3977043 / 6654208, [(1, 42302187 / 6049280), (3, 71 / 4), (4, 43 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (227773 / 378080, [(1, 1288191 / 756160), (3, 6), (4, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (16875 / 68, [(1, 12155160689367971283 / 4890662209567024),
            (3, 183909855423712520 / 53941127311401), (7, 2),
            (10, 3691196920156298041 / 107882254622802)])
          (by decide +kernel)

theorem parameterFourStrict65 : checkedParameterFourStrip65.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (16875 / 68, [(1, 43053973224867 / 18321228100), (3, 53897774864 / 10777193),
            (4, 200112863431 / 43108772)])
          (by decide +kernel)
    · exact parameter_strict
          (853426468831 / 3252361028037, [(0, 2589146476000 / 887007553101), (4, 103 / 9),
            (7, 2), (10, 37 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (1298106306997 / 11925323769469, [(0, 183795220000 / 3252361028037), (4, 115 / 33),
            (10, 245 / 33)])
          (by decide +kernel)

theorem parameterFourStrict66 : checkedParameterFourStrip66.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (6465 / 120428, [(1, 5625 / 10948), (4, 1 / 161)])
          (by decide +kernel)

theorem parameterFourStrict67 : checkedParameterFourStrip67.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (49088937 / 33271040, [(1, 861489 / 378080), (3, 17 / 2), (4, 11)])
          (by decide +kernel)
    · exact parameter_strict (9 / 22, [(4, 8), (6, 1 / 2), (7, 3 / 2)]) (by decide +kernel)
    · exact parameter_strict
          (175489390857746033 / 126489495543990128, [(0, 20135051914141875 / 11499045049453648),
            (4, 2), (10, 8), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (87778688413 / 59540289864, [(0, 5475685625 / 1804251208), (4, 41 / 6), (7, 1),
            (10, 19 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (37989740231 / 256582129089, [(1, 498084000 / 7775216033), (10, 167 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (101250 / 391, [(1, 146754270696044898273375 / 107545778237903234537),
            (7, 446681037582177068060 / 275053141273409807),
            (10, 17863665812450528394909 / 275053141273409807),
            (11, 446681037582177068060 / 275053141273409807)])
          (by decide +kernel)

theorem parameterFourStrict68 : checkedParameterFourStrip68.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (101250 / 391, [(1, 1529230513951044 / 359114504047), (3, 23976629915600 / 2755354251),
            (4, 29665607101961 / 3673805668), (5, 1 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (29169337183 / 49986450327, [(0, 6300265625 / 1514740919), (4, 47 / 3), (7, 11 / 3),
            (10, 19 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (2250346459943 / 3832294525070, [(1, 7730256375 / 34839041137), (4, 5 / 2),
            (10, 17 / 2)])
          (by decide +kernel)

theorem parameterFourStrict69 : checkedParameterFourStrip69.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict70 : checkedParameterFourStrip70.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · exact parameter_strict
          (6930 / 29, [(1, 569538435171552 / 471428214077), (3, 1434507600000 / 378049891),
            (4, 1332038736810 / 378049891)])
          (by decide +kernel)
    · exact parameter_strict
          (42493115899 / 32885113514, [(0, 6891450075 / 1494777887), (4, 14), (7, 7 / 2),
            (12, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (159654662830181660 / 65222344594300003, [(0, 17209198463665275 / 5929304054027273),
            (10, 14), (12, 6)])
          (by decide +kernel)
    · exact parameter_strict
          (397 / 18139, [(0, 900 / 1649), (4, 391 / 97), (7, 21 / 97)])
          (by decide +kernel)
    · exact parameter_strict
          (30386227906 / 40218023615, [(0, 184009500 / 731236793), (4, 111 / 35), (10, 337 / 35)])
          (by decide +kernel)
    · exact parameter_strict
          (204714364 / 5028979593, [(0, 783609495 / 304786642), (4, 13), (7, 17 / 6),
            (12, 23 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (6930 / 29, [(1, 5055605033012199547 / 18167163646972944),
            (7, 3553703303997243181 / 6890993107472496),
            (10, 2971062024936283956 / 143562356405677),
            (11, 3567485290212188173 / 6890993107472496)])
          (by decide +kernel)

theorem parameterFourStrict71 : checkedParameterFourStrip71.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict72 : checkedParameterFourStrip72.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (153915291 / 291121600, [(1, 647163 / 236300), (3, 62 / 7), (4, 74 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (101921317 / 51374400, [(1, 144913 / 1654100), (3, 14 / 3), (4, 32 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (5002596143113320861 / 2446734323697540415,
            [(0, 226461460761987750 / 489346864739508083), (4, 4 / 5), (10, 14), (13, 8 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (4420882115 / 5840012431, [(0, 6187213125 / 11680024862), (4, 4), (7, 1), (10, 6)])
          (by decide +kernel)
    · exact parameter_strict
          (114508889081 / 65226760522, [(0, 139074811875 / 65226760522), (4, 12 / 7),
            (10, 62 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (183734567344288699 / 81652526762887234, [(0, 213426395258065875 / 81652526762887234),
            (4, 2), (10, 8), (11, 1)])
          (by decide +kernel)

theorem parameterFourStrict73 : checkedParameterFourStrip73.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (172032747 / 93158912, [(1, 77169051 / 105862400), (3, 127 / 24), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (132623475338 / 163742767551, [(0, 63068543125 / 18193640839), (4, 103 / 9),
            (7, 8 / 3), (10, 37 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (2850 / 6919, [(0, 16875 / 6919), (4, 458 / 37)])
          (by decide +kernel)

theorem parameterFourStrict74 : checkedParameterFourStrip74.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict75 : checkedParameterFourStrip75.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (2079189 / 6324406, [(0, 630000 / 287473), (4, 8), (7, 19 / 206)])
          (by decide +kernel)
    · exact parameter_strict
          (30095200269 / 103674759518, [(0, 1153759600 / 4712489069), (10, 14)])
          (by decide +kernel)
    · exact parameter_strict
          (156339 / 1015924, [(0, 62500 / 36283), (4, 2397 / 364), (7, 485 / 364)])
          (by decide +kernel)
    · exact parameter_strict
          (7596734801 / 11081065435, [(0, 564557000 / 604421751), (4, 13 / 15), (10, 107 / 15)])
          (by decide +kernel)
    · exact parameter_strict
          (208108810755 / 299217818264, [(0, 96142777500 / 37402227283), (4, 49 / 6),
            (7, 13 / 8), (12, 7 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (756045 / 2517482, [(0, 35000 / 114431), (4, 284 / 41), (7, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (2125969461303 / 3774857450221, [(0, 166811592500 / 343168859111), (7, 77 / 158),
            (10, 1034 / 79)])
          (by decide +kernel)
    · exact parameter_strict
          (610281 / 675422, [(0, 105000 / 30701), (4, 245 / 22), (7, 2)])
          (by decide +kernel)

theorem parameterFourStrict76 : checkedParameterFourStrip76.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (38141595 / 11629512772, [(0, 3396768425 / 17444269158), (4, 7 / 444), (10, 449 / 444)])
          (by decide +kernel)
    · exact parameter_strict
          (666870444 / 942659465, [(0, 49151293 / 51417789), (4, 13 / 15), (10, 107 / 15)])
          (by decide +kernel)
    · exact parameter_strict
          (2430891 / 3520000, [(0, 9030891 / 3520000), (4, 49 / 6), (7, 31 / 24), (12, 7 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (135 / 451, [(0, 25 / 82), (4, 284 / 41), (7, 59 / 41)])
          (by decide +kernel)
    · exact parameter_strict
          (24907699287 / 42761783284, [(0, 1964614625 / 3887434844), (7, 35 / 79),
            (10, 1034 / 79)])
          (by decide +kernel)
    · exact parameter_strict
          (2617996203 / 2165153584, [(0, 1635531275 / 590496432), (4, 41 / 6), (7, 1),
            (10, 19 / 6)])
          (by decide +kernel)

theorem parameterFourStrict77 : checkedParameterFourStrip77.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (212880363 / 643280000, [(1, 4423083597 / 2690080000), (3, 1223 / 138), (4, 256 / 23)])
          (by decide +kernel)
    · exact parameter_strict
          (50506293 / 83776000, [(0, 24992951 / 26488000), (3, 19 / 12), (4, 10), (7, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (4050 / 17, [(1, 5741088368336549262 / 10795678599145957),
            (3, 667377881071840000 / 635039917596821), (5, 1),
            (10, 6694735127999095093 / 635039917596821)])
          (by decide +kernel)

theorem parameterFourStrict78 : checkedParameterFourStrip78.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (515313 / 957440, [(0, 24015 / 60544), (3, 25 / 8), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (4050 / 17, [(1, 19413204051825 / 2920164698), (7, 15080838168400 / 1460082349),
            (10, 2240774610186975 / 5840329396)])
          (by decide +kernel)

theorem parameterFourStrict79 : checkedParameterFourStrip79.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (27 / 143, [(4, 8 / 13)]) (by decide +kernel)

end Erdos361.Certificates.Row24Signed
