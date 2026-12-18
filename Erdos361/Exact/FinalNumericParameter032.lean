module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 32 through 47 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict32 : checkedParameterFourStrip32.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (10125 / 17, [(0, 5567914485 / 8588144), (3, 3035530000 / 536759),
            (4, 45557104155 / 8588144)])
          (by decide +kernel)
    · exact parameter_strict
          (9739 / 4862, [(0, 1125 / 221), (4, 14), (7, 71 / 26)])
          (by decide +kernel)

theorem parameterFourStrict33 : checkedParameterFourStrip33.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict
          (362520963 / 2022018284, [(2, 2000000 / 2703233), (5, 1 / 4), (7, 7 / 52),
            (16, 427339 / 21625864)])
          (by decide +kernel)
    · exact parameter_strict
          (39777 / 16643, [(0, 3375 / 1513), (4, 47 / 89), (5, 19 / 89)])
          (by decide +kernel)
    · exact parameter_strict
          (213503005097 / 123297004864, [(0, 38642677875 / 11208818624), (4, 8), (7, 11 / 8),
            (12, 19 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (185007303797 / 36116038552, [(0, 4270003875 / 820819058), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (614410153177705937 / 2252760368856979344, [(0, 2828312473545075 / 8533183215367346),
            (7, 19 / 48), (10, 8), (12, 19 / 48)])
          (by decide +kernel)
    · exact parameter_strict
          (10125 / 17, [(0, 238002425924625 / 21732851833), (4, 12811163619329 / 232436918),
            (7, 3416085609467 / 232436918), (12, 3415388298713 / 232436918)])
          (by decide +kernel)
    · exact parameter_strict
          (48899553898425 / 80858172241, [(0, 41485776055425 / 80858172241),
            (7, 433510199142 / 4756363073), (10, 78735777580364 / 14269089219),
            (11, 428753836069 / 4756363073)])
          (by decide +kernel)

theorem parameterFourStrict34 : checkedParameterFourStrip34.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict
          (15157 / 18326, [(0, 5625 / 13328), (4, 5 / 42), (5, 11 / 168)])
          (by decide +kernel)
    · exact parameter_strict
          (2409719692411 / 603367663976, [(0, 55857155625 / 13712901454), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (792676107748725937414661858082273 / 1859603504790789088633797296032,
            [(0, 768616106951719279157853679922025 / 1859603504790789088633797296032),
            (7, 207467447926583853 / 1503784492554220),
            (10, 142976930412123999 / 75189224627711),
            (11, 363538003026379611 / 1503784492554220)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 119, [(0, 12885125625 / 4444174), (4, 224322510 / 18673),
            (7, 70686104 / 18673)])
          (by decide +kernel)
    · exact parameter_strict
          (3912 / 69377, [(0, 16875 / 6307), (4, 622 / 53), (7, 85 / 53)])
          (by decide +kernel)

theorem parameterFourStrict35 : checkedParameterFourStrip35.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict (3598 / 14025, [(0, 5 / 17), (4, 31 / 30)]) (by decide +kernel)
    · exact parameter_strict
          (22625832149 / 12765145096, [(0, 18783427125 / 6382572548), (4, 39 / 8), (10, 25 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (33768787297 / 12728463737, [(0, 9276330750 / 1157133067), (4, 24), (7, 5), (11, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (68185158323 / 37285423978, [(0, 8722953375 / 1694791999), (4, 14), (12, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict (281 / 187, [(0, 75 / 17), (4, 71 / 5)]) (by decide +kernel)

theorem parameterFourStrict36 : checkedParameterFourStrip36.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (50625 / 119, [(1, 14362743097215 / 33125422624), (3, 4496024000 / 1373511),
            (4, 45120940787 / 14650784), (7, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (9 / 22, [(0, 500 / 143), (4, 14), (7, 135 / 52)])
          (by decide +kernel)
    · exact parameter_strict
          (69769911 / 22633996, [(0, 144873625 / 22633996), (4, 14), (7, 7 / 2), (11, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (63 / 583, [(0, 1500 / 583), (4, 582 / 53), (7, 118 / 53)])
          (by decide +kernel)

theorem parameterFourStrict37 : checkedParameterFourStrip37.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict38 : checkedParameterFourStrip38.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict
          (1593 / 10318, [(1, 597375 / 3819134), (5, 43 / 268), (17, 820849 / 26733938),
            (20, 5 / 268), (23, 1085878 / 13366969)])
          (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (1340065249351 / 814232443904, [(0, 208462483125 / 74021131264), (4, 39 / 8),
            (10, 25 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (7770060901 / 3892668296, [(0, 28648918125 / 3892668296), (4, 24), (7, 5), (11, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (1100367503 / 353878936, [(0, 94990786875 / 27248678072), (4, 12 / 7), (10, 68 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (750524838121 / 291999270288, [(0, 29848760625 / 8848462736), (4, 32 / 3), (7, 5 / 2),
            (12, 7 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (15472909361 / 23155457512, [(0, 1168711875 / 2105041592), (7, 21 / 37),
            (10, 544 / 37)])
          (by decide +kernel)

theorem parameterFourStrict39 : checkedParameterFourStrip39.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (101250 / 187, [(1, 27363409875 / 31102588), (3, 6899762500 / 1205849),
            (4, 103550700705 / 19293584)])
          (by decide +kernel)
    · exact parameter_strict
          (16875 / 34, [(0, 947659625644375 / 1013195100906), (4, 7352918820593 / 3311095101),
            (11, 8170313068673 / 29799855909)])
          (by decide +kernel)
    · exact parameter_strict
          (16875 / 34, [(0, 1274842311873750 / 1500834573169),
            (4, 157675747317501 / 88284386657), (7, 101887185750845 / 176568773314),
            (11, 38922828087833 / 176568773314)])
          (by decide +kernel)
    · exact parameter_strict
          (62127999137 / 72146636056, [(0, 14889924375 / 6558785096), (4, 13 / 2), (10, 15 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (116450988463 / 45718510244, [(0, 16442956875 / 4156228204), (4, 13 / 2), (10, 15 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (9439 / 4114, [(0, 1875 / 374), (4, 134 / 11), (7, 31 / 11)])
          (by decide +kernel)

theorem parameterFourStrict40 : checkedParameterFourStrip40.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict41 : checkedParameterFourStrip41.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (6504903 / 10096163, [(0, 390000 / 131119), (4, 878 / 67), (7, 155 / 67)])
          (by decide +kernel)
    · exact parameter_strict
          (53647830374047 / 27126741873880, [(0, 249062810500 / 184955058231), (4, 347 / 120),
            (10, 1099 / 120)])
          (by decide +kernel)
    · exact parameter_strict
          (21287784713952029 / 40686827314656149, [(0, 8159542865810000 / 11096407449451677),
            (4, 5 / 3), (10, 34 / 3), (11, 1)])
          (by decide +kernel)

theorem parameterFourStrict42 : checkedParameterFourStrip42.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (69530165 / 562113024, [(0, 90585131 / 156685248), (3, 325 / 216), (4, 22 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (111922029 / 117106880, [(0, 22705473 / 2176184), (2, 10), (4, 14), (7, 4)])
          (by decide +kernel)

theorem parameterFourStrict43 : checkedParameterFourStrip43.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict44 : checkedParameterFourStrip44.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (5913 / 6853, [(0, 2250 / 623), (4, 1096 / 89)]) (by decide +kernel)
    · exact parameter_strict
          (55075250491 / 90533816912, [(0, 20861193625 / 12345520488), (4, 185 / 48),
            (10, 451 / 48)])
          (by decide +kernel)

theorem parameterFourStrict45 : checkedParameterFourStrip45.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (2538062019 / 4684275200, [(1, 1244103 / 3131200), (3, 19 / 8), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (983313 / 1047200, [(0, 122253 / 11200), (2, 10), (4, 14)])
          (by decide +kernel)

theorem parameterFourStrict46 : checkedParameterFourStrip46.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict47 : checkedParameterFourStrip47.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict
          (93316249 / 166355200, [(0, 7876361 / 3024640), (3, 1), (4, 12)])
          (by decide +kernel)
    · exact parameter_strict
          (258698587525 / 219865295628, [(0, 7342540625 / 9993877074), (4, 127 / 36),
            (10, 413 / 36)])
          (by decide +kernel)
    · exact parameter_strict
          (50114446340 / 18322107969, [(0, 4303488125 / 1665646179), (4, 6), (7, 1),
            (10, 14 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (5596025183 / 93326026464, [(0, 16186259375 / 8484184224), (4, 37 / 6), (7, 155 / 144),
            (12, 299 / 144)])
          (by decide +kernel)
    · exact parameter_strict
          (1708974692916433 / 4383128576490466, [(0, 1270664053893875 / 796932468452812),
            (4, 11 / 4), (10, 109 / 4), (11, 1)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
