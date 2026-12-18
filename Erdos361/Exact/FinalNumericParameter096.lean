module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 96 through 111 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict96 : checkedParameterFourStrip96.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (40630383 / 51282880, [(1, 4864681 / 1191230), (3, 46 / 3), (4, 13)])
          (by decide +kernel)
    · exact parameter_strict
          (5040701 / 5159680, [(0, 72614763 / 43857280), (3, 19 / 6), (4, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (180000 / 857, [(1, 1165726261646791021344 / 36322438339290207533),
            (3, 100491597422183680 / 304915409612671),
            (10, 1014673267329442272 / 304915409612671)])
          (by decide +kernel)

theorem parameterFourStrict97 : checkedParameterFourStrip97.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ⟨⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩⟩⟩
    · exact parameter_strict
          (925007217 / 2412150400, [(0, 89583867 / 274108000), (3, 19 / 10), (4, 31 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (1545575447 / 214807757769, [(0, 5779762500 / 2169775331), (4, 103 / 9), (7, 8 / 3),
            (10, 37 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (63850697683 / 119337643205, [(0, 1437075000 / 2169775331), (4, 3 / 5), (10, 52 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (402675029441711 / 1251387153558144, [(1, 84174473957689 / 2398108653647730),
            (3, 55 / 54), (4, 49 / 6), (12, 46 / 27)])
          (by decide +kernel)
    · exact parameter_strict
          (4526334072527 / 2762724524593, [(0, 394608768750 / 251156774963), (10, 316 / 23)])
          (by decide +kernel)
    · exact parameter_strict
          (14855370837445437422 / 11323489760935338987,
            [(0, 41452267664440000 / 114378684453892313), (4, 25 / 9), (10, 71 / 9), (12, 2 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (146978540259000062 / 175870443552570767,
            [(0, 210931428823571250 / 175870443552570767), (4, 2), (10, 8), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (541830645155 / 360355372773, [(0, 14764586250 / 10919859781), (4, 6), (7, 1),
            (10, 14 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (66095836058328889 / 564702396475047204, [(1, 176095179123365000 / 423526797356285403),
            (4, 1 / 36), (10, 59 / 36), (13, 1 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (637249253 / 794852561, [(0, 2226954375 / 794852561), (4, 10), (7, 2), (12, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (13 / 44, [(5, 2321249 / 3606696), (10, 20354729 / 901674), (22, 383773 / 3606696)])
          (by decide +kernel)
    · exact parameter_strict
          (6 / 11, [(5, 2321249 / 2404464), (10, 20354729 / 601116), (22, 83215 / 2404464)])
          (by decide +kernel)
    · exact parameter_strict
          (17838375 / 86768, [(0, 17010135 / 86768), (10, 251680121437 / 23455080),
            (13, 246293271397 / 2345508000)])
          (by decide +kernel)
    · exact parameter_strict
          (22988611576296603 / 19639467079696640, [(0, 4136836544798247 / 892703049077120),
            (2, 41 / 6), (7, 1), (10, 10)])
          (by decide +kernel)

theorem parameterFourStrict98 : checkedParameterFourStrip98.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (68777 / 113883, [(0, 1875 / 3451), (4, 6 / 7)]) (by decide +kernel)

theorem parameterFourStrict99 : checkedParameterFourStrip99.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict
          (34567183415 / 170931352174, [(1, 34898101875 / 124313710672), (10, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (3389325374211487 / 10681402902517853, [(0, 6922059078225424 / 8739329647514607),
            (4, 7 / 9), (10, 59 / 9), (12, 8 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (55668127465 / 317317198759, [(0, 38217304720 / 86541054207), (4, 53 / 111),
            (10, 241 / 111)])
          (by decide +kernel)
    · exact parameter_strict
          (23577585213 / 33998141155, [(0, 507356752 / 618148021), (4, 3 / 5), (10, 52 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (5241883076 / 20398884693, [(0, 9971286220 / 5563332189), (4, 61 / 9), (7, 1),
            (10, 35 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (13705348194 / 14429132729, [(0, 530446560 / 1311739339), (5, 1), (10, 71 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (38864701329 / 101003929103, [(0, 998768080 / 1311739339), (4, 12 / 7), (10, 62 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (273 / 7018, [(0, 280 / 319), (4, 94 / 11), (7, 3 / 2)])
          (by decide +kernel)

theorem parameterFourStrict100 : checkedParameterFourStrip100.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (33750 / 187, [(1, 9755015518089 / 2001043990), (3, 50619174080 / 3210231),
            (4, 30678838573 / 2140154)])
          (by decide +kernel)

theorem parameterFourStrict101 : checkedParameterFourStrip101.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (172205031 / 769392800, [(1, 38337021 / 139889600), (3, 241 / 111), (4, 98 / 37)])
          (by decide +kernel)
    · exact parameter_strict
          (5402337374073 / 21439151166400, [(1, 9576134840673 / 42878302332800), (3, 1 / 6),
            (4, 23 / 12), (11, 5 / 12)])
          (by decide +kernel)
    · exact parameter_strict
          (637793603 / 19864560452, [(1, 4468091250 / 4966140113), (4, 1 / 4), (10, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (146100323444 / 233234827903, [(0, 21267455625 / 21203166173), (4, 12 / 7),
            (10, 62 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (4812 / 34969, [(0, 16875 / 6358), (4, 245 / 22), (7, 2)])
          (by decide +kernel)

theorem parameterFourStrict102 : checkedParameterFourStrip102.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict (69967 / 133518, [(0, 1875 / 4046), (4, 6 / 7)]) (by decide +kernel)
    · exact parameter_strict
          (33750 / 187, [(1, 339465274660125 / 2102280442361),
            (10, 213589666096237 / 11242141403)])
          (by decide +kernel)
    · exact parameter_strict
          (2411324129663 / 9528258309504, [(0, 594078698625 / 288735100288), (4, 8),
            (7, 271 / 192), (13, 497 / 192)])
          (by decide +kernel)
    · exact parameter_strict
          (70240 / 371943, [(0, 26875 / 26299), (4, 352 / 117), (7, 4 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (289463315052711 / 2886370934057600, [(0, 2411228832508143 / 262397357641600),
            (2, 47 / 3), (7, 11 / 3), (10, 28 / 3)])
          (by decide +kernel)

theorem parameterFourStrict103 : checkedParameterFourStrip103.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact parameter_strict
          (1306587933 / 5423000000, [(1, 1427979 / 725000), (3, 107 / 15), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (4 / 33, [(0, 35 / 22), (4, 73 / 12), (7, 3 / 4)])
          (by decide +kernel)
    · exact parameter_strict
          (12378185583 / 322931046251, [(1, 15241523360 / 29357367841), (10, 1642 / 83)])
          (by decide +kernel)
    · exact parameter_strict
          (5040 / 29, [(1, 297849124440 / 2457777289), (5, 24614556970 / 84750941),
            (10, 200144696149 / 15409262)])
          (by decide +kernel)
    · exact parameter_strict
          (723108343 / 804979758, [(0, 70805245 / 48786652), (4, 29 / 12), (10, 91 / 12)])
          (by decide +kernel)

theorem parameterFourStrict104 : checkedParameterFourStrip104.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict105 : checkedParameterFourStrip105.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict106 : checkedParameterFourStrip106.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (12310053 / 46750000, [(1, 4391793 / 2200000), (3, 107 / 15), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (416 / 3927, [(0, 375 / 238), (4, 73 / 12), (7, 7 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (85887627401 / 223848186562, [(0, 12691411875 / 10174917571), (4, 23 / 6), (7, 1),
            (10, 41 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (128691966311 / 381501999802, [(0, 9025283475 / 34681999982), (10, 1034 / 79)])
          (by decide +kernel)
    · exact parameter_strict
          (163728171661328776 / 159763835592259591, [(0, 20165828352426900 / 14523985053841781),
            (4, 2), (10, 8), (11, 1)])
          (by decide +kernel)

theorem parameterFourStrict107 : checkedParameterFourStrip107.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · exact parameter_strict
          (1890 / 11, [(1, 4592657074228917669 / 1956908253772472),
            (3, 369745311443350000 / 66712781378607), (4, 164289245186546803 / 31767991132670),
            (11, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (6887083 / 13600000, [(1, 37040577 / 35200000), (3, 127 / 24), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (2380118036648167 / 2208471346400000, [(0, 3354854538753 / 32123219584000),
            (3, 13 / 8), (10, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (1890 / 11, [(1, 657126016899564977 / 4045301369920932),
            (3, 55568880089900000 / 146020236614793),
            (10, 2225107751852571665 / 454285180579356)])
          (by decide +kernel)
    · exact parameter_strict
          (186750060499 / 185376048242, [(0, 43342400250 / 8426184011), (4, 18), (7, 7 / 2),
            (10, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (11131 / 43758, [(0, 250 / 221), (4, 376 / 117)])
          (by decide +kernel)
    · exact parameter_strict
          (67745168620 / 273683443649, [(0, 15682216500 / 24880313059), (4, 1), (10, 101 / 57)])
          (by decide +kernel)

theorem parameterFourStrict108 : checkedParameterFourStrip108.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (19611 / 27500, [(1, 581931 / 137500), (3, 19 / 2), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (152459082877 / 171442918724, [(0, 81207190125 / 31171439768), (4, 8), (7, 19 / 8),
            (11, 19 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (1890 / 11, [(1, 1349311673463106365 / 1698856822976456),
            (7, 1640279514780164829 / 1698856822976456),
            (10, 49248945650053507757 / 849428411488228),
            (12, 1640279514780164829 / 1698856822976456)])
          (by decide +kernel)
    · exact parameter_strict
          (1 / 2, [(1, 703821687612352364217999 / 647057012220278496760),
            (3, 2542602152926223682064375 / 2223523187447866107048),
            (10, 19638922794409772627504197 / 1111761593723933053524),
            (13, 32505758095213316885407 / 8894092749791464428192)])
          (by decide +kernel)
    · exact parameter_strict
          (225732555648432356670 / 1322766859345076189,
            [(0, 14464135252361994750 / 120251532667734199),
            (7, 359509762223471045 / 7073619568690247),
            (10, 85935735574767228697 / 28294478274760988),
            (12, 345362523086090551 / 7073619568690247)])
          (by decide +kernel)
    · exact parameter_strict
          (14153 / 68068, [(0, 2250 / 1547), (4, 5), (7, 25 / 52)])
          (by decide +kernel)
    · exact parameter_strict
          (1890 / 11, [(1, 6915882834 / 565348289), (5, 9379934351 / 51395299),
            (7, 9482724949 / 51395299), (10, 1704012354076 / 154185897)])
          (by decide +kernel)
    · exact parameter_strict
          (43710547 / 3858979608, [(1, 230652835 / 643163268), (4, 41 / 72), (10, 535 / 72)])
          (by decide +kernel)

theorem parameterFourStrict109 : checkedParameterFourStrip109.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact parameter_strict
          (528950861 / 2733500000, [(0, 305103423 / 390500000), (3, 961 / 426), (4, 199 / 71)])
          (by decide +kernel)
    · exact parameter_strict (4131 / 53504, [(1, 945 / 1672), (4, 29 / 256)]) (by decide +kernel)
    · exact parameter_strict
          (442472101 / 529678385, [(0, 4475691696 / 5826462235), (10, 316 / 23)])
          (by decide +kernel)
    · exact parameter_strict
          (3198717 / 92117980, [(0, 121225671 / 506648890), (4, 11 / 12), (10, 37 / 4)])
          (by decide +kernel)
    · exact parameter_strict
          (822271268 / 3966698989, [(1, 9274780704 / 3966698989), (10, 21)])
          (by decide +kernel)

theorem parameterFourStrict110 : checkedParameterFourStrip110.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (4173317098 / 51703499903, [(1, 7820598240 / 51703499903), (4, 69 / 116),
            (10, 41 / 116)])
          (by decide +kernel)
    · exact parameter_strict (771 / 3916, [(0, 126 / 4895), (4, 257 / 445)]) (by decide +kernel)

theorem parameterFourStrict111 : checkedParameterFourStrip111.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (9801431 / 40906250, [(0, 4235676 / 2921875), (3, 107 / 15), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (7197950110919 / 20403589762500, [(0, 370597096654 / 242899878125), (3, 131 / 18),
            (4, 49 / 6), (11, 2 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (9824848963 / 15781751304, [(0, 800425360 / 657572971), (4, 32 / 3), (7, 19 / 8),
            (11, 27 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (459568506293618371 / 534947222016875976, [(1, 1475218095207125 / 2026315234912409),
            (10, 32 / 3), (12, 17 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (10094151935 / 147720908808, [(0, 230864200 / 2051679289), (4, 199 / 72),
            (11, 79 / 72)])
          (by decide +kernel)
    · exact parameter_strict
          (2811049920 / 7647168259, [(0, 2811049920 / 7647168259), (4, 196 / 123), (7, 50 / 123),
            (10, 372 / 41)])
          (by decide +kernel)
    · exact parameter_strict
          (334549557720 / 398716865437, [(0, 334549557720 / 398716865437), (4, 533 / 303),
            (10, 8063 / 606)])
          (by decide +kernel)
    · exact parameter_strict
          (9657576899 / 23686150422, [(0, 7770387800 / 3947691737), (4, 41 / 6), (10, 19 / 6)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
