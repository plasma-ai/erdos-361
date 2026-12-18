module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 144 through 150 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict144 : checkedParameterFourStrip144.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    · exact parameter_strict
          (30240 / 187, [(0, 2364105813930 / 474267343), (3, 29894046875 / 2536189),
            (4, 108692944055 / 10144756)])
          (by decide +kernel)
    · exact parameter_strict
          (26867418970822914951 / 166068500687356817,
            [(0, 26620372332564491376 / 166068500687356817),
            (3, 622837187748387500 / 2664200545786473), (5, 3),
            (10, 8204339529409091911 / 3552267394381964)])
          (by decide +kernel)
    · exact parameter_strict
          (1 / 88, [(1, 3 / 88),
            (10, 9345347549460879211238448350531 / 6180457177922328740240074548),
            (13, 124600705239408218957475718429 / 24721828711689314960960298192),
            (26, 616646519430380967365240795281 / 6180457177922328740240074548)])
          (by decide +kernel)
    · exact parameter_strict
          (30240 / 187, [(0, 30325 / 187), (10, 15079205030761 / 12395616408),
            (13, 609200734549 / 49582465632)])
          (by decide +kernel)
    · exact parameter_strict
          (30240 / 187, [(0, 115824254069349 / 258587997118), (4, 2825894736367 / 2074235271)])
          (by decide +kernel)
    · exact parameter_strict
          (30240 / 187, [(0, 30240 / 187), (4, 577983184030211 / 5377311292801),
            (10, 5477767140367961 / 5377311292801)])
          (by decide +kernel)
    · exact parameter_strict
          (30240 / 187, [(0, 88344141669 / 201609188), (4, 11347875009 / 8624992),
            (7, 6789750023 / 8624992)])
          (by decide +kernel)

theorem parameterFourStrict145 : checkedParameterFourStrip145.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩⟩, ?_⟩
    · exact parameter_strict
          (1876004 / 4090625, [(0, 1001477 / 584375), (3, 8), (4, 145 / 17)])
          (by decide +kernel)
    · exact parameter_strict
          (21777104257313 / 122622807037500, [(0, 30154401941669 / 17517543862500), (3, 26 / 3),
            (4, 32 / 3), (11, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (3772606895 / 10181741592, [(0, 286106870 / 115701609), (4, 21 / 2), (11, 25 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (1377510088905510671224407 / 1782092918440109831875000,
            [(0, 1377510088905510671224407 / 1782092918440109831875000), (4, 263 / 309),
            (10, 1011 / 103), (12, 2 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (3690704153135201 / 4037546019375000, [(0, 3078954756260201 / 4037546019375000),
            (4, 6), (7, 1), (10, 14 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (320408923 / 15841354914, [(0, 343730120 / 1131525351), (4, 37 / 42), (10, 215 / 42)])
          (by decide +kernel)
    · exact parameter_strict
          (1169506931 / 1131525351, [(0, 998063696 / 1131525351), (4, 6), (10, 14 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (103692220 / 224342919, [(0, 1240322384 / 2467772109), (4, 5 / 9), (10, 118 / 9)])
          (by decide +kernel)

theorem parameterFourStrict146 : checkedParameterFourStrip146.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    · exact parameter_strict
          (4558634 / 4571875, [(0, 70004733 / 2612500), (3, 262 / 3), (4, 74)])
          (by decide +kernel)
    · exact parameter_strict
          (437957 / 415625, [(0, 714117 / 118750), (3, 12), (4, 21), (7, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (307423334962840446 / 2123269983706399, [(0, 303442180421736132 / 2123269983706399),
            (3, 12121856791100000 / 30477559574733), (5, 1),
            (10, 39721128539872152 / 10159186524911)])
          (by decide +kernel)
    · exact parameter_strict
          (1853690659350315824360 / 12593939467445170329,
            [(0, 418484210429679318960 / 4197979822481723443),
            (7, 2889772947373328575 / 60258083576292681),
            (10, 114907992947735159282 / 60258083576292681),
            (12, 2889772947373328575 / 60258083576292681)])
          (by decide +kernel)
    · exact parameter_strict
          (1018113551709385710558 / 6965816101708589345,
            [(0, 823617788837215554756 / 6965816101708589345),
            (7, 1858173539402364001 / 66658527289077410),
            (10, 90185541947920725457 / 79990232746892892),
            (11, 912422137878912648 / 33329263644538705)])
          (by decide +kernel)
    · exact parameter_strict
          (185445517439366392068 / 1264563680310802421,
            [(0, 138381203600374507416 / 1264563680310802421),
            (7, 221887807806457554 / 6050543924932069),
            (10, 17531119134126175765 / 12101087849864138),
            (12, 240039439581253761 / 6050543924932069)])
          (by decide +kernel)
    · exact parameter_strict
          (35553025350 / 239218331, [(2, 10459381312078620732260275 / 16540906137875453517348),
            (4, 1286211543706618696229468 / 1378408844822954459779),
            (10, 449331064952392202933970 / 1378408844822954459779)])
          (by decide +kernel)
    · exact parameter_strict
          (3 / 22, [(1, 9 / 22),
            (10, 11402621829661819076342072242303 / 11650005118235448616912260000),
            (20, 17998696856947860520847187697 / 11650005118235448616912260000),
            (26, 13271721937629634344 / 138611390018150215)])
          (by decide +kernel)
    · exact parameter_strict
          (1702755701887505579517 / 11671012679013679244,
            [(0, 717536110893070708827 / 5835506339506839622),
            (10, 172618771524211182031 / 167526497784885348)])
          (by decide +kernel)

theorem parameterFourStrict147 : checkedParameterFourStrip147.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict148 : checkedParameterFourStrip148.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (76799007 / 246400000, [(0, 73066941 / 246400000), (2, 39 / 64), (5, 13 / 64)])
          (by decide +kernel)

theorem parameterFourStrict149 : checkedParameterFourStrip149.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (294131 / 5236000, [(0, 12219 / 93500), (3, 25 / 12), (4, 5)])
          (by decide +kernel)
    · exact parameter_strict
          (575869913173 / 876266853748, [(0, 171925293120 / 219066713437), (7, 17 / 52), (10, 5)])
          (by decide +kernel)

theorem parameterFourStrict150 : checkedParameterFourStrip150.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (2454027 / 6545000, [(1, 109647 / 23800), (3, 35 / 4), (4, 8)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
