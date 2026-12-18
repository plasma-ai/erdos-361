module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 48 through 63 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict48 : checkedParameterFourStrip48.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (335 / 374, [(0, 125 / 187), (4, 2 / 5), (5, 19 / 110)])
          (by decide +kernel)

theorem parameterFourStrict49 : checkedParameterFourStrip49.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict
          (1620950007 / 2092604800, [(0, 283256491 / 97216600), (3, 1), (4, 12), (7, 2)])
          (by decide +kernel)
    · exact parameter_strict
          (17691214371035 / 9362707469544, [(0, 799179968125 / 638366418378), (4, 223 / 72),
            (10, 575 / 72)])
          (by decide +kernel)
    · exact parameter_strict
          (5940275278733 / 2104765064974, [(0, 1040518010000 / 287013417951), (4, 32 / 3),
            (7, 5 / 2), (12, 7 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (2362235297235974682 / 829728577001931893,
            [(0, 118747009847675000 / 75429870636539263), (4, 4 / 3), (10, 16), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (18728512028245593 / 3318914308007727572, [(0, 152999704515460000 / 75429870636539263),
            (4, 27 / 4), (10, 93 / 4), (12, 2)])
          (by decide +kernel)
    · exact parameter_strict
          (6777196312117 / 2246495292704, [(0, 1111426098125 / 210608933691), (4, 10),
            (7, 167 / 96), (12, 23 / 96)])
          (by decide +kernel)
    · exact parameter_strict
          (1806354590448261865563 / 1184937230728410756454,
            [(0, 113194768779935045000 / 53860783214927761657), (10, 30), (11, 1)])
          (by decide +kernel)

theorem parameterFourStrict50 : checkedParameterFourStrip50.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (968882407161 / 4324878246700, [(0, 476908600 / 3931707497), (4, 23 / 20), (10, 1 / 4)])
          (by decide +kernel)

theorem parameterFourStrict51 : checkedParameterFourStrip51.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩⟩
    · exact parameter_strict
          (12075 / 10693, [(0, 33750 / 10693), (4, 458 / 37)])
          (by decide +kernel)
    · exact parameter_strict
          (6851724763 / 3337250620, [(0, 75483375 / 60677284), (4, 5 / 2), (10, 17 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (1 / 2, [(0, 43 / 33), (4, 32 / 3), (7, 53 / 54), (12, 243985198829 / 242763500250),
            (22, 19619442398 / 121381750125)])
          (by decide +kernel)
    · exact parameter_strict
          (301570480661 / 99363466158, [(0, 5778217500 / 1505507063), (4, 32 / 3), (7, 11 / 6),
            (12, 7 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (10340856233964759 / 11555192767023829, [(0, 367093074144375 / 1050472069729439),
            (10, 30), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (1655086855947411901 / 3334652019712477398,
            [(0, 974777399314810125 / 555775336618746233), (4, 5 / 2), (10, 43 / 6), (11, 2 / 3)])
          (by decide +kernel)

theorem parameterFourStrict52 : checkedParameterFourStrip52.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (914800516769 / 2123930514904, [(0, 12315335625 / 24135574033), (5, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)

theorem parameterFourStrict53 : checkedParameterFourStrip53.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict
          (142314 / 116501, [(0, 11250 / 10591), (4, 47 / 89), (5, 19 / 89)])
          (by decide +kernel)
    · exact parameter_strict
          (9076340065064 / 15431434641007, [(0, 1357505891250 / 1402857694637), (4, 400 / 149),
            (11, 127 / 149)])
          (by decide +kernel)
    · exact parameter_strict
          (40979501470526250 / 143178510586727, [(0, 26173454959046250 / 143178510586727),
            (5, 121357916982316 / 1203180761233), (7, 123764278504782 / 1203180761233),
            (10, 7476390302258706 / 1203180761233)])
          (by decide +kernel)
    · exact parameter_strict
          (1260000 / 4331, [(1, 616014332911460000 / 3167344402523961),
            (5, 32102904416492 / 66483583521), (7, 32302355167055 / 66483583521),
            (10, 602364170070333 / 22161194507)])
          (by decide +kernel)
    · exact parameter_strict
          (15179 / 68068, [(0, 3750 / 1547), (4, 29 / 3), (7, 1135 / 312)])
          (by decide +kernel)
    · exact parameter_strict
          (27532090595 / 31340880417, [(0, 3481120625 / 3798894596), (10, 29 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (129622728463 / 297116405982, [(0, 9762490625 / 4501763727), (4, 143 / 18),
            (10, 109 / 18)])
          (by decide +kernel)
    · exact parameter_strict
          (2099 / 20944, [(0, 1875 / 952), (4, 129 / 16), (7, 5 / 4)])
          (by decide +kernel)
    · exact parameter_strict
          (1160037783 / 10937420780, [(1, 132725375 / 99431098), (4, 15 / 4), (10, 71 / 4)])
          (by decide +kernel)
    · exact parameter_strict
          (9581696914 / 7044811543, [(0, 23671320000 / 7044811543), (4, 10), (7, 2), (12, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (19981277347 / 92434113464, [(0, 2628958125 / 11554264183), (4, 1 / 8), (10, 79 / 8)])
          (by decide +kernel)

theorem parameterFourStrict54 : checkedParameterFourStrip54.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ⟨⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (115719112997157 / 111856269598480, [(0, 121821344750 / 127109397271), (4, 2 / 5),
            (11, 19 / 80)])
          (by decide +kernel)
    · exact parameter_strict
          (14856994301 / 29060922000, [(1, 234047283 / 880634000), (3, 152 / 177),
            (4, 352 / 177), (5, 38 / 177)])
          (by decide +kernel)
    · exact parameter_strict
          (66530714176143 / 34500324368488, [(0, 787216570000 / 392049140551), (5, 3 / 8),
            (7, 3 / 8), (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (1530458374933 / 1096801773584, [(0, 19778526250 / 6231828259), (4, 8), (7, 21 / 16),
            (12, 21 / 16)])
          (by decide +kernel)
    · exact parameter_strict
          (1260000 / 4331, [(0, 59170332894420000 / 124846250774543),
            (4, 250959138129046 / 201783365371), (7, 154063869558728 / 201783365371),
            (10, 19245103905562 / 4293263093)])
          (by decide +kernel)
    · exact parameter_strict
          (707271 / 2477332, [(0, 140000 / 56303), (4, 29 / 3), (7, 361 / 156)])
          (by decide +kernel)
    · exact parameter_strict
          (10095113982945 / 13162644802252, [(0, 722297660000 / 897453054699), (7, 7 / 24),
            (10, 29 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (51897762826771 / 57111222999204, [(0, 326869165000 / 144220260099), (4, 637 / 108),
            (10, 407 / 108)])
          (by decide +kernel)
    · exact parameter_strict
          (115101 / 524051, [(0, 140000 / 47641), (4, 134 / 11), (7, 26 / 11)])
          (by decide +kernel)
    · exact parameter_strict
          (45456795764235 / 36998577151382, [(0, 224970930000 / 240250500983), (4, 43 / 14),
            (10, 111 / 14)])
          (by decide +kernel)
    · exact parameter_strict
          (32069078523 / 48690691477, [(0, 80759770000 / 48690691477), (4, 10), (7, 5 / 2),
            (12, 3 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (1078227926973 / 6902005882376, [(0, 13143861500 / 78431885027), (4, 1 / 8),
            (10, 79 / 8)])
          (by decide +kernel)

theorem parameterFourStrict55 : checkedParameterFourStrip55.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (95496661125 / 115259541901, [(0, 95496661125 / 115259541901),
            (3, 972400000 / 356840687), (4, 4259422558 / 356840687)])
          (by decide +kernel)
    · exact parameter_strict
          (47687008379 / 128998117248, [(0, 11113996875 / 3909033856), (4, 265 / 24),
            (10, 11 / 24)])
          (by decide +kernel)

theorem parameterFourStrict56 : checkedParameterFourStrip56.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict57 : checkedParameterFourStrip57.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict
          (661691307 / 739024000, [(1, 91380771 / 26873600), (3, 17 / 2), (4, 11)])
          (by decide +kernel)
    · exact parameter_strict
          (217681695591 / 95490164990, [(0, 1276558829 / 868092409), (4, 5 / 2), (10, 17 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (1491074221185375 / 1214911820151271, [(0, 125511608370974 / 110446529104661), (4, 1),
            (10, 19), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (466170465135386897 / 340460443372083892, [(0, 44270244254798051 / 23213212048096629),
            (7, 5 / 12), (10, 30), (11, 17 / 12)])
          (by decide +kernel)
    · exact parameter_strict
          (101250 / 323, [(1, 5846761541828476510625 / 5658222022807067219),
            (7, 23583108071352729487 / 17517715240888753),
            (10, 2831479492073043971198 / 52553145722666259),
            (11, 23600625786593618240 / 17517715240888753)])
          (by decide +kernel)

theorem parameterFourStrict58 : checkedParameterFourStrip58.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict59 : checkedParameterFourStrip59.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · exact parameter_strict
          (254322711 / 255200000, [(1, 1057548723 / 318275000), (3, 17 / 2), (4, 11)])
          (by decide +kernel)
    · exact parameter_strict
          (2144499659 / 1084600000, [(1, 24221533 / 238706250), (3, 14 / 3), (4, 32 / 3), (7, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (2022037345 / 877113402, [(0, 171740125 / 79737582), (4, 6), (10, 14 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (153422628373 / 65942340145, [(0, 3638882925 / 2397903278), (4, 5 / 2), (10, 17 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (9511438418571682713 / 12850166547163032010,
            [(0, 225731677957652025 / 233639391766600582), (10, 146 / 7), (12, 16 / 35)])
          (by decide +kernel)
    · exact parameter_strict
          (8820 / 29, [(1, 867836859764336563395 / 815585113185541897),
            (7, 38435406170714967724 / 28123624592604893),
            (10, 6157230242329805552057 / 112494498370419572),
            (11, 38435406170714967724 / 28123624592604893)])
          (by decide +kernel)

theorem parameterFourStrict60 : checkedParameterFourStrip60.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict61 : checkedParameterFourStrip61.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (589274172826 / 592179017331, [(0, 127436758125 / 71779274828), (4, 35 / 12),
            (10, 25 / 12)])
          (by decide +kernel)
    · exact parameter_strict
          (24605021429 / 26967459244, [(0, 114087954375 / 26967459244), (4, 14), (7, 7 / 2),
            (11, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (967 / 460207, [(0, 78750 / 41837), (4, 1088 / 107), (7, 175 / 107)])
          (by decide +kernel)
    · exact parameter_strict
          (19003381354 / 26890382277, [(1, 4546195000 / 7333740621), (4, 112 / 27),
            (10, 470 / 27)])
          (by decide +kernel)
    · exact parameter_tight (.inl rfl)
          (1242169615314387 / 1866775323191317, [(0, 946030853064375 / 169706847562847), (4, 2),
            (11, 2), (12, 1)])
          (21081958659 / 8376429754, [(0, 2048591250 / 380746807), (4, 3), (7, 1 / 2),
            (12, 1 / 2)])
          (13846921729 / 9137923368, [(0, 2835541875 / 761493614), (7, 19 / 24), (12, 19 / 24)])
          (192703785 / 330249514, [(1, 316460000 / 165124757), (7, 5 / 2), (12, 5 / 2)])
          (104200 / 4301, [(0, 11250 / 391), (4, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (315000 / 1187, [(1, 4844597368150655000 / 11203391045708013),
            (7, 72390426800230406 / 103822494947589),
            (10, 2898939391847539088 / 103822494947589),
            (11, 72390426800230406 / 103822494947589)])
          (by decide +kernel)

theorem parameterFourStrict62 : checkedParameterFourStrip62.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (2248839248775 / 3225941911016, [(0, 98455280000 / 36658430807), (4, 71 / 8), (5, 1),
            (10, 25 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (301454395881 / 262191584666, [(0, 53247897500 / 11917799303), (4, 14), (7, 5 / 2),
            (11, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (845487 / 3277307, [(0, 735000 / 297937), (4, 3094 / 251), (7, 666 / 251)])
          (by decide +kernel)
    · exact parameter_strict
          (3441974869951 / 3600599769327, [(0, 98591325000 / 109109083919), (4, 115 / 33),
            (10, 245 / 33)])
          (by decide +kernel)
    · exact parameter_strict
          (20944381201 / 77101402202, [(0, 29459221750 / 10513827573), (4, 13), (7, 17 / 6),
            (12, 23 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (50884409529 / 29111250968, [(0, 172757633125 / 43666876452), (4, 10), (7, 43 / 24),
            (12, 19 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 187, [(1, 996347063284821259875 / 266357673097123994),
            (7, 31416984131757312056 / 7834049208738941),
            (10, 1256663697171875004358 / 7834049208738941),
            (11, 31416984131757312056 / 7834049208738941)])
          (by decide +kernel)

theorem parameterFourStrict63 : checkedParameterFourStrip63.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
    · exact parameter_strict
          (114165 / 1829443, [(1, 12000 / 23759), (4, 1 / 161)])
          (by decide +kernel)
    · exact parameter_strict
          (252000 / 1033, [(1, 358494704916000 / 165906810971), (7, 1 / 6),
            (10, 301279323696409 / 2248495018)])
          (by decide +kernel)
    · exact parameter_strict
          (9855809353 / 18973765591, [(0, 49304342780 / 15523990029), (4, 103 / 9), (7, 8 / 3),
            (11, 37 / 9)])
          (by decide +kernel)
    · exact parameter_strict
          (206796276 / 1148533661, [(0, 730516325 / 208824302), (4, 14), (7, 5 / 2), (11, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (295 / 1276, [(0, 6545 / 6786), (4, 3587 / 468), (7, 105 / 104)])
          (by decide +kernel)
    · exact parameter_strict (2775 / 14674, [(0, 385 / 2001), (4, 123 / 46)]) (by decide +kernel)
    · exact parameter_strict
          (364515199731 / 969379070297, [(0, 26343269260 / 88125370027), (7, 35 / 79),
            (10, 1034 / 79)])
          (by decide +kernel)
    · exact parameter_strict
          (9971494737 / 7943042464, [(0, 10472280115 / 2978640924), (4, 10), (7, 167 / 96),
            (12, 23 / 96)])
          (by decide +kernel)
    · exact parameter_strict
          (1021855549951514674702 / 4211622272838135243,
            [(0, 72810501965764838846 / 1148624256228582339),
            (7, 78289456879733576155 / 435685062707393301),
            (10, 3126640511145325922122 / 435685062707393301),
            (11, 78289456879733576155 / 435685062707393301)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
