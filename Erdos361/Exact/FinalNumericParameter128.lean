module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 128 through 143 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict128 : checkedParameterFourStrip128.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (408401465695313 / 5390067435440000, [(0, 408401465695313 / 5390067435440000),
            (3, 12542192000 / 16896109221), (4, 6191729755 / 3754690938)])
          (by decide +kernel)

theorem parameterFourStrict129 : checkedParameterFourStrip129.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (2250 / 7, [(1, 25655315563 / 10620974), (3, 5210092000 / 1225497),
            (4, 1159769392 / 291785), (7, 2)])
          (by decide +kernel)
    · exact parameter_strict
          (13425328199291 / 7220165820296, [(0, 299657656125 / 82047338867), (4, 8), (11, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (3395332078627 / 3027363296232, [(0, 63780444375 / 45869140852), (4, 43 / 24), (5, 1),
            (10, 401 / 24)])
          (by decide +kernel)

theorem parameterFourStrict130 : checkedParameterFourStrip130.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (268793339 / 295609600, [(1, 16357743 / 10749440), (3, 15 / 2), (4, 14)])
          (by decide +kernel)
    · exact parameter_strict
          (12279702137 / 12765764649, [(0, 12598034750 / 3481572177), (4, 103 / 9), (7, 8 / 3),
            (10, 37 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (12272022671 / 17021019532, [(0, 2183384875 / 2321048118), (4, 73 / 12), (10, 65 / 12)])
          (by decide +kernel)

theorem parameterFourStrict131 : checkedParameterFourStrip131.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (128123207 / 1478048000, [(1, 31856553 / 53747200), (3, 17 / 8), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (11089384005 / 5650718788, [(0, 507206189 / 256850854), (5, 1 / 3), (10, 11)])
          (by decide +kernel)

theorem parameterFourStrict132 : checkedParameterFourStrip132.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (1189 / 4114, [(0, 1125 / 374), (4, 134 / 11)]) (by decide +kernel)

theorem parameterFourStrict133 : checkedParameterFourStrip133.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩, ?_⟩
    · exact parameter_strict
          (35612912751 / 8676800000, [(1, 12763311407 / 5092400000), (3, 87 / 8), (4, 45 / 4)])
          (by decide +kernel)
    · exact parameter_strict
          (13866751644282476667 / 3290702272239104096, [(3, 4179635535125000 / 549916823569369),
            (4, 77 / 8), (7, 107841956731509 / 17597338354219808),
            (11, 6706843839563937 / 17597338354219808)])
          (by decide +kernel)
    · exact parameter_strict
          (258469161 / 60775000, [(0, 40767651 / 5525000), (4, 14), (7, 53 / 13)])
          (by decide +kernel)
    · exact parameter_strict
          (4706927150748737 / 14768803271200000, [(0, 2319773961668067 / 1342618479200000),
            (4, 13 / 2), (10, 15 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (1038118933 / 278314718, [(0, 230081625 / 25301338), (4, 24), (7, 6), (10, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (24352486730320513 / 84348598337196468, [(0, 1473777544815375 / 2556018131430196),
            (4, 11 / 6), (10, 73 / 6), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (172014503 / 7066125616, [(0, 1446382125 / 642375056), (4, 21 / 2), (5, 1),
            (10, 15 / 2)])
          (by decide +kernel)

theorem parameterFourStrict134 : checkedParameterFourStrip134.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact parameter_strict
          (6930 / 29, [(1, 10881646671662224687229 / 4686555343117031478),
            (3, 227595145718000000 / 36845726552487), (4, 3185939018968773472 / 552685898287305),
            (11, 2)])
          (by decide +kernel)
    · exact parameter_strict
          (4050 / 17, [(0, 27252628950303 / 19489814866), (4, 32073068931359 / 5732298490)])
          (by decide +kernel)
    · exact parameter_strict
          (4050 / 17, [(0, 69978103524135 / 120697084942), (4, 5814783958528 / 3549914263)])
          (by decide +kernel)
    · exact parameter_strict
          (22689447249 / 45991709203, [(0, 2058619050 / 4181064473), (7, 1792561 / 267406934943),
            (10, 3348 / 281)])
          (by decide +kernel)
    · exact parameter_strict
          (15611126969 / 15594164872, [(0, 167640425 / 177206419), (10, 29 / 2)])
          (by decide +kernel)

theorem parameterFourStrict135 : checkedParameterFourStrip135.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (39258261 / 17353600, [(1, 77954877 / 39904000), (3, 19 / 2), (4, 8)])
          (by decide +kernel)

theorem parameterFourStrict136 : checkedParameterFourStrip136.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict (4397 / 4620, [(0, 2300 / 693), (4, 125 / 12)]) (by decide +kernel)
    · exact parameter_strict
          (692773853 / 1296216831, [(0, 136496546000 / 42775155423), (4, 103 / 9), (7, 8 / 3),
            (10, 37 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (90911470781055 / 311008649490539, [(0, 21116276248300 / 28273513590049), (10, 14),
            (13, 6)])
          (by decide +kernel)
    · exact parameter_strict
          (2525 / 12012, [(0, 8500 / 9009), (4, 3587 / 468), (7, 157 / 117)])
          (by decide +kernel)
    · exact parameter_strict
          (14236743597 / 15028481930, [(0, 3896542750 / 1502848193), (4, 13 / 10), (10, 97 / 10)])
          (by decide +kernel)
    · exact parameter_strict
          (440269961 / 12022785544, [(0, 29669897875 / 9017089158), (4, 227 / 24), (7, 2),
            (10, 49 / 24)])
          (by decide +kernel)

theorem parameterFourStrict137 : checkedParameterFourStrip137.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩, ⟨?_, ⟨⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ?_⟩⟩⟩
    · exact parameter_strict
          (1689478587 / 1164486400, [(1, 17407683 / 2646560), (3, 19 / 2), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (102940957545 / 69004501984, [(0, 55875700125 / 17251125496), (4, 8), (7, 59 / 32),
            (11, 59 / 32)])
          (by decide +kernel)
    · exact parameter_strict
          (48286855995 / 24437674624, [(0, 90983361375 / 24437674624), (4, 8), (11, 59 / 32)])
          (by decide +kernel)
    · exact parameter_strict
          (33750 / 119, [(1, 4979573604258562125 / 20953872180908527),
            (7, 17145769304201176209 / 32927513427141971),
            (10, 4122788453690514937287 / 131710053708567884),
            (12, 17046986763919750296 / 32927513427141971)])
          (by decide +kernel)
    · exact parameter_strict
          (14973828175601483 / 34144285825176626, [(0, 6710907591774000 / 17072142912588313),
            (7, 1 / 2), (10, 14), (12, 1 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (177389738916820295101875 / 649067390288677725574,
            [(0, 140584498436692609588125 / 649067390288677725574),
            (10, 15793677394035676521755 / 3470948611169399602),
            (11, 1284375193278438676637 / 5206422916754099403)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 187, [(0, 1989611150625 / 4499375227), (4, 5242193163702 / 4499375227),
            (7, 3217658484936 / 4499375227), (10, 18890245473318 / 4499375227)])
          (by decide +kernel)
    · exact parameter_strict
          (2556602305505082837 / 758954601805840000,
            [(0, 2556602305505082837 / 758954601805840000), (4, 14), (12, 445 / 583)])
          (by decide +kernel)
    · exact parameter_strict
          (22018800797 / 6348304237, [(0, 56068796250 / 6348304237), (4, 24), (11, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 187, [(0, 69470629782921503469 / 195955695048536324),
            (4, 5349229184215996477 / 9431022756346668),
            (10, 19181369899789866215 / 9431022756346668)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 187, [(0, 1894388618934 / 1400914801), (4, 3008665994 / 576271)])
          (by decide +kernel)
    · exact parameter_strict
          (143723267 / 246361874, [(0, 66262500 / 123180937), (10, 14)])
          (by decide +kernel)

theorem parameterFourStrict138 : checkedParameterFourStrip138.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩⟩, ?_⟩
    · exact parameter_strict
          (96541749 / 41888000, [(1, 19261917 / 9856000), (3, 19 / 2), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 221, [(0, 22531111875 / 9613942), (4, 444768349 / 43502),
            (7, 55144292 / 21751)])
          (by decide +kernel)
    · exact parameter_strict
          (44371674047391447355125 / 191328796948905893992,
            [(0, 1572951286046618499375 / 17393526995355081272),
            (7, 1376672148393542137 / 9837967757553779),
            (10, 469300849774154496647 / 59027806545322674),
            (12, 1347158245120880800 / 9837967757553779)])
          (by decide +kernel)
    · exact parameter_strict
          (5033940979586414166677769983911437 / 21975327535580340110133298640000,
            [(0, 247009280032121443581956564023767 / 1997757048689121828193936240000),
            (7, 238700010069 / 2275855496), (10, 1682848311837 / 284481937),
            (12, 240975865565 / 2275855496)])
          (by decide +kernel)
    · exact parameter_strict
          (205213754856749 / 57235541792000, [(0, 32609915589159 / 5203231072000), (4, 23 / 2),
            (11, 7 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (10031146102996181 / 9014597832240000, [(0, 134321208185719 / 91056543760000),
            (4, 91 / 72), (10, 485 / 72)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 221, [(0, 4792565901819375 / 2840112923921),
            (4, 1123074582479975 / 167065466113), (7, 266918831123790 / 167065466113),
            (11, 88877477727294 / 23866495159)])
          (by decide +kernel)
    · exact parameter_strict
          (2087715577 / 27868677694, [(0, 37316250 / 1266758077), (10, 14)])
          (by decide +kernel)

theorem parameterFourStrict139 : checkedParameterFourStrip139.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict
          (1890 / 11, [(0, 1890 / 11), (3, 41745314484800000 / 6382230068667),
            (4, 131825566990066306 / 19146690206001), (5, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (5040 / 29, [(1, 2294434595080574016 / 240064000483717553),
            (3, 188404289991200000 / 752551725654287), (5, 1),
            (10, 143155652510395168 / 57888594281099)])
          (by decide +kernel)
    · exact parameter_strict
          (3 / 22, [(1, 9 / 22),
            (10, 4251092080531388663962831337033 / 2640571036543255898872479144),
            (13, 59782486397531144715053250037 / 10562284146173023595489916576),
            (26, 133601582371186292866129037675 / 1320285518271627949436239572)])
          (by decide +kernel)
    · exact parameter_strict
          (83163 / 484, [(0, 82899 / 484), (10, 65934161720861630879 / 50164317822969042),
            (11, 3), (13, 12999552224299908419 / 1003286356459380840)])
          (by decide +kernel)
    · exact parameter_strict
          (1890 / 11, [(0, 311912728533 / 639974434), (4, 43679692362 / 29089747)])
          (by decide +kernel)

theorem parameterFourStrict140 : checkedParameterFourStrip140.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (262046742739911 / 638742970096000, [(1, 533826540110643 / 150292463552000), (3, 14),
            (4, 14), (11, 6)])
          (by decide +kernel)
    · exact parameter_strict
          (97284559 / 271564800, [(0, 2345493 / 90521600), (3, 37 / 9), (4, 49 / 6), (7, 1 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (331059630313 / 356525038870, [(0, 387258750 / 3241136717), (4, 5 / 2), (10, 17 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (84950358575089 / 166687031160000, [(0, 16898687841121 / 18520781240000),
            (4, 335 / 72), (10, 49 / 72)])
          (by decide +kernel)
    · exact parameter_strict
          (4021 / 2915, [(10, 21623858048 / 1983645045), (19, 196237447 / 1983645045)])
          (by decide +kernel)
    · exact parameter_strict
          (180314363 / 11948851200, [(0, 132377547 / 362086400), (2, 79 / 72), (4, 5 / 3),
            (7, 1 / 6)])
          (by decide +kernel)

theorem parameterFourStrict141 : checkedParameterFourStrip141.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (29067 / 442442, [(0, 16875 / 5746), (4, 8), (7, 288 / 91)])
          (by decide +kernel)

theorem parameterFourStrict142 : checkedParameterFourStrip142.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict
          (1890 / 11, [(1, 920141201007 / 479327288), (3, 106708150000 / 16340703),
            (4, 64704122409 / 10893802)])
          (by decide +kernel)
    · exact parameter_strict
          (20250 / 119, [(0, 20250 / 119),
            (3, 168944091157053096800000 / 1711553654283687211197),
            (10, 1684070206830720970956201 / 1141035769522458140798)])
          (by decide +kernel)
    · exact parameter_strict
          (215939840493557567286 / 1266396501705664945,
            [(0, 3093944794529574870 / 23025390940102999),
            (7, 585482013847115058 / 16446707814359285),
            (10, 14235771459851585384 / 9868024688615571),
            (12, 634822137290192913 / 16446707814359285)])
          (by decide +kernel)
    · exact parameter_strict
          (1559298 / 9163, [(0, 141300 / 833), (10, 745647931760373772 / 580358026082421),
            (11, 3), (13, 36740729097008429 / 2901790130412105)])
          (by decide +kernel)
    · exact parameter_strict
          (20250 / 119, [(0, 159759379727919 / 343153169758), (4, 6101294474896 / 4325460123)])
          (by decide +kernel)

theorem parameterFourStrict143 : checkedParameterFourStrip143.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩⟩
    · exact parameter_strict
          (65256791 / 69300000, [(0, 4559953 / 900000), (3, 143 / 18), (4, 31 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (7636688408633 / 6432409331250, [(0, 4742043532829 / 918915618750), (3, 8), (4, 10),
            (11, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (348895758136856147 / 2283202577623726, [(0, 345503561431761341 / 2283202577623726),
            (3, 87573976495075000 / 311345806039599), (5, 1),
            (10, 1151849564095677757 / 415127741386132)])
          (by decide +kernel)
    · exact parameter_strict
          (46501262512742628640 / 300156458756688721,
            [(0, 34635929356308669760 / 300156458756688721),
            (10, 259864807000926089797 / 163721704776375666),
            (12, 1091069810037661085 / 27286950796062611)])
          (by decide +kernel)
    · exact parameter_strict
          (5041 / 33, [(0, 5023 / 33), (10, 180767752530522971 / 105634203442920), (11, 3),
            (13, 25548561188241383 / 1478878848200880)])
          (by decide +kernel)
    · exact parameter_strict
          (47267507143114673583 / 304922281535359400,
            [(0, 34711450715165845089 / 304922281535359400),
            (10, 5147530620728477883 / 2772020741230540)])
          (by decide +kernel)
    · exact parameter_strict
          (46399937813025954213 / 301193784973429766,
            [(0, 39210153323696607819 / 301193784973429766),
            (10, 14739981629802930036 / 13690626589701353)])
          (by decide +kernel)
    · exact parameter_strict
          (962949960406520879060101069 / 6186044255721465212819511,
            [(0, 6347807828223732308038040 / 80338237087291756010643),
            (2, 79247890221169657 / 792189501638581), (10, 830445135634432022 / 792189501638581)])
          (by decide +kernel)
    · exact parameter_strict
          (43105640661 / 276222419, [(2, 12871027170974305218814817 / 19066459019713224222211),
            (4, 19223694067015984157481498 / 19066459019713224222211),
            (7, 613339722894633541 / 759283225366459),
            (10, 6452082923376247343555554 / 19066459019713224222211)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
