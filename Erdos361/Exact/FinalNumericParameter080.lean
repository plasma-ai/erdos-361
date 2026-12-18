module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 80 through 95 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict80 : checkedParameterFourStrip80.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (5007485 / 1123113024, [(0, 5007485 / 1123113024), (4, 276 / 10427),
            (10, 4747 / 10427)])
          (by decide +kernel)
    · exact parameter_strict
          (36467 / 48960, [(0, 469681 / 538560), (4, 3 / 5), (10, 52 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (25393 / 39168, [(0, 98833 / 39168), (4, 49 / 6), (7, 31 / 24), (12, 7 / 24)])
          (by decide +kernel)
    · exact parameter_tight (.inr rfl)
          (8309 / 430848, [(0, 1947125 / 430848), (12, 1 / 2), (22, 11 / 4)])
          (713333 / 430848, [(0, 1947125 / 430848), (4, 3), (7, 1 / 2), (12, 1 / 2)])
          (4457903 / 5170176, [(0, 15875375 / 5170176), (7, 19 / 24), (12, 19 / 24)])
          (9265 / 16896, [(1, 32975 / 16896), (7, 5 / 2), (12, 5 / 2)])
          (11200 / 561, [(0, 1250 / 51), (4, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (2387063 / 2154240, [(0, 3190007 / 2154240), (4, 9 / 5), (10, 49 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (941687 / 861696, [(0, 687095 / 861696), (10, 20), (12, 3 / 4)])
          (by decide +kernel)
    · exact parameter_strict
          (247567 / 1122, [(0, 122075 / 561), (7, 2), (10, 63945600 / 12301),
            (13, 376871147 / 7380600)])
          (by decide +kernel)
    · exact parameter_strict
          (10537729 / 10340352, [(0, 31884289 / 10340352), (4, 217 / 24), (7, 3 / 2),
            (10, 23 / 24)])
          (by decide +kernel)

theorem parameterFourStrict81 : checkedParameterFourStrip81.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict
          (796263 / 1659152, [(0, 3750 / 9427), (4, 13 / 11)])
          (by decide +kernel)
    · exact parameter_strict
          (1040625094779 / 3783570653203, [(0, 1141128131250 / 2407726779311), (10, 311 / 532)])
          (by decide +kernel)
    · exact parameter_strict
          (1794058821897 / 1936489485095, [(0, 37100384000 / 35208899729), (4, 3 / 5),
            (10, 52 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (915021408331 / 1580527463988, [(0, 313563245000 / 107763236181), (4, 32 / 3),
            (7, 83 / 36), (12, 35 / 36)])
          (by decide +kernel)
    · exact parameter_strict
          (37847 / 739585, [(1, 1125 / 13447), (4, 1089 / 565), (7, 276 / 565)])
          (by decide +kernel)
    · exact parameter_strict
          (910519 / 1025829, [(0, 5472752 / 11284119), (7, 6 / 7), (10, 194 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (1059547 / 3224034, [(0, 2801252 / 1612017), (4, 13 / 2), (7, 1), (10, 13 / 2)])
          (by decide +kernel)

theorem parameterFourStrict82 : checkedParameterFourStrip82.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
    · exact parameter_strict
          (64037 / 76160, [(1, 573893 / 591360), (3, 25 / 3), (4, 32 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (49173553251561 / 40958141378000, [(1, 6448854218153 / 9637209736000), (3, 8), (4, 10),
            (11, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (2219846460764708021 / 1365204826187702786,
            [(0, 246934961761674375 / 124109529653427526), (4, 2), (10, 8), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (18000 / 77, [(1, 4557778249778384 / 12953431212183),
            (3, 401064369920000 / 504679138137), (7, 1), (10, 8142915070691017 / 1009358276274)])
          (by decide +kernel)

theorem parameterFourStrict83 : checkedParameterFourStrip83.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (27 / 143, [(4, 8 / 13)]) (by decide +kernel)

theorem parameterFourStrict84 : checkedParameterFourStrip84.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩, ⟨⟨⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩, ?_⟩⟩
    · exact parameter_strict
          (169129 / 6821760, [(1, 368621 / 310080), (3, 15 / 2), (4, 14)])
          (by decide +kernel)
    · exact parameter_strict
          (11995 / 127806, [(0, 54375 / 42602), (4, 844 / 179), (7, 433 / 537)])
          (by decide +kernel)
    · exact parameter_strict
          (2036986506349237951 / 2067352651334222868,
            [(0, 97796377488406875 / 62647050040430996), (4, 1), (10, 25 / 3), (13, 11 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (128637392190424126 / 172279387611185239, [(0, 13118104972775625 / 15661762510107749),
            (4, 2 / 3), (10, 10), (12, 2 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (1725680265380564032 / 3144409815021479829,
            [(1, 36577696357909375 / 285855437729225439), (4, 37 / 9), (10, 59 / 9), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (1134285273563 / 1787106181476, [(0, 62973481875 / 54154732772), (4, 43 / 21),
            (10, 109 / 21)])
          (by decide +kernel)
    · exact parameter_strict
          (268275283211 / 255300883068, [(0, 4378576875 / 7736390396), (4, 7 / 3), (10, 25 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (666735445 / 16144567956, [(0, 27882725 / 326152888), (4, 199 / 72), (7, 1 / 2),
            (11, 79 / 72)])
          (by decide +kernel)
    · exact parameter_strict
          (13596934073 / 18835329282, [(1, 944155750 / 856151331), (4, 9 / 14), (10, 145 / 14)])
          (by decide +kernel)
    · exact parameter_strict
          (520850797847 / 332757483982, [(0, 16580512575 / 30250680362), (10, 32 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (6375260345 / 12556886188, [(0, 320129325 / 1141535108), (4, 4), (7, 1), (10, 6)])
          (by decide +kernel)
    · exact parameter_strict
          (719650486217 / 1496794174414, [(0, 10640458125 / 136072197674), (10, 194 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (3 / 22, [(1, 9 / 22), (10, 2662157670485413296 / 55193400299675),
            (12, 2591828586321604821 / 5519340029967500), (25, 191122058736 / 1539779615)])
          (by decide +kernel)
    · exact parameter_strict
          (40683 / 57596, [(0, 16875 / 5236), (4, 245 / 22), (7, 2)])
          (by decide +kernel)

theorem parameterFourStrict85 : checkedParameterFourStrip85.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (2667127 / 17054400, [(1, 1143793 / 8527200), (2, 1 / 11), (5, 1 / 11)])
          (by decide +kernel)

theorem parameterFourStrict86 : checkedParameterFourStrip86.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (899449938043 / 1856574620296, [(0, 662554904375 / 253169266404), (4, 8),
            (11, 73 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (5471240833 / 29515369587, [(1, 1411060375 / 7155241112), (4, 23 / 12), (7, 1 / 24),
            (11, 11 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (34326080093 / 50709091070, [(1, 60928950 / 460991737), (4, 5 / 2), (10, 17 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (15993710873 / 212549910452, [(0, 1858997525 / 14492039349), (4, 211 / 60),
            (7, 3 / 10), (11, 79 / 60)])
          (by decide +kernel)
    · exact parameter_strict
          (30388249055 / 53137477613, [(0, 6091940750 / 14492039349), (4, 38 / 21),
            (10, 88 / 21)])
          (by decide +kernel)
    · exact parameter_strict
          (378403419213 / 484216294331, [(0, 7282735000 / 6288523303), (4, 12 / 7), (10, 62 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (610112093117 / 528477251984, [(0, 1291587233125 / 396357938988), (4, 10),
            (7, 43 / 48), (11, 91 / 48)])
          (by decide +kernel)

theorem parameterFourStrict87 : checkedParameterFourStrip87.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict88 : checkedParameterFourStrip88.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict
          (12959 / 556512, [(1, 1875 / 16864), (4, 17 / 48), (11, 13 / 192)])
          (by decide +kernel)
    · exact parameter_strict
          (35741737108537 / 143521620699072, [(0, 5586204575625 / 4349140021184),
            (4, 2837 / 588), (10, 2491 / 588)])
          (by decide +kernel)
    · exact parameter_strict
          (314163553079 / 8899474788864, [(0, 166389428125 / 89893684736), (4, 22 / 3),
            (7, 41 / 36), (13, 37 / 36)])
          (by decide +kernel)
    · exact parameter_strict
          (886547570637 / 2247342118400, [(0, 86701303125 / 89893684736), (4, 52 / 25),
            (7, 39 / 100), (12, 83 / 100)])
          (by decide +kernel)
    · exact parameter_strict
          (4834251526198 / 69464026033633, [(1, 4411382429250 / 6314911457603), (7, 13 / 1841),
            (10, 4899 / 1841)])
          (by decide +kernel)
    · exact parameter_strict
          (1636479621769 / 2090288184534, [(1, 5435573125 / 42228044132), (4, 59 / 36),
            (10, 115 / 12)])
          (by decide +kernel)
    · exact parameter_strict
          (12103 / 275264, [(0, 1125 / 25024), (4, 313 / 92), (7, 1 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (1902926353 / 3124554576, [(0, 2934328125 / 1041518192), (4, 10), (7, 43 / 24),
            (12, 19 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (101250 / 527, [(1, 3532630617587557327500 / 3020808708700366133),
            (10, 936665215861255181714 / 17196254508730737),
            (11, 7807167556214062195 / 5732084836243579)])
          (by decide +kernel)

theorem parameterFourStrict89 : checkedParameterFourStrip89.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩, ⟨⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict
          (50116581253 / 105708845154, [(0, 17646350375 / 6406596676), (4, 28 / 3), (7, 17 / 12),
            (11, 19 / 12)])
          (by decide +kernel)
    · exact parameter_strict
          (14423 / 33847, [(0, 4875 / 3077), (4, 828 / 181), (7, 176 / 181)])
          (by decide +kernel)
    · exact parameter_strict
          (19609677199 / 22445192990, [(0, 408478875 / 408094418), (4, 3 / 5), (10, 52 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (2605836103071216045 / 2486554918781446744,
            [(0, 280929992583477375 / 226050447161949704), (4, 1), (10, 57 / 7), (12, 5 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (10653196896339715829 / 13086977523349624488,
            [(0, 54434955210654125 / 396575076465140136), (4, 37 / 9), (10, 59 / 9), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (156661203964 / 105500093501, [(0, 13597478625 / 9590917591), (10, 316 / 23)])
          (by decide +kernel)
    · exact parameter_strict
          (4179145427890507058 / 3343112828730438093,
            [(0, 30450808527854000 / 101306449355467821), (4, 25 / 9), (10, 71 / 9), (12, 2 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (8080 / 186813, [(0, 250 / 5661), (4, 113 / 37), (7, 184 / 333)])
          (by decide +kernel)
    · exact parameter_strict
          (13351191797440 / 7020504829151, [(1, 3734435835000 / 638227711741), (10, 53)])
          (by decide +kernel)
    · exact parameter_strict
          (7461129047 / 36126096891, [(1, 1526967750 / 12042032297), (4, 7 / 15), (10, 253 / 30)])
          (by decide +kernel)
    · exact parameter_strict
          (29537258720 / 24178232507, [(0, 302734875 / 2198021137), (10, 350 / 13)])
          (by decide +kernel)
    · exact parameter_strict
          (2227891 / 11220, [(0, 2216161 / 11220), (10, 101246265443572 / 14526039825),
            (12, 101193003297547 / 1452603982500)])
          (by decide +kernel)
    · exact parameter_strict
          (2 / 8415, [(0, 125 / 102), (4, 443 / 90), (7, 11 / 30)])
          (by decide +kernel)
    · exact parameter_strict
          (3375 / 17, [(0, 72719574074625 / 23817360298), (4, 66820276060139 / 4203063582),
            (7, 9186062950924 / 2101531791), (12, 9186062950924 / 2101531791)])
          (by decide +kernel)
    · exact parameter_strict
          (17390411736637083633450 / 86426928300015808967,
            [(0, 10426676718501083918700 / 86426928300015808967),
            (7, 36987128648369422464 / 462176087165859941),
            (10, 1492888252462586836849 / 462176087165859941),
            (11, 37449304735535282405 / 462176087165859941)])
          (by decide +kernel)

theorem parameterFourStrict90 : checkedParameterFourStrip90.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict91 : checkedParameterFourStrip91.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (573810980668700605 / 1331262856963738919,
            [(0, 107175496464251250 / 121023896087612629), (10, 14), (12, 6)])
          (by decide +kernel)
    · exact parameter_strict
          (24372873 / 744188863, [(1, 23800000 / 67653533), (4, 7487 / 9901)])
          (by decide +kernel)
    · exact parameter_strict
          (14848189 / 60123833, [(0, 37492230 / 60123833), (4, 12 / 7), (10, 62 / 7)])
          (by decide +kernel)
    · exact parameter_strict
          (30504422558 / 75879554553, [(0, 45118493125 / 50586369702), (4, 16 / 3), (7, 8 / 9),
            (12, 13 / 18)])
          (by decide +kernel)
    · exact parameter_strict
          (83284003944572701 / 101932150417028041, [(0, 120350240459855625 / 101932150417028041),
            (4, 2), (10, 8), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (10799 / 44693, [(0, 116250 / 44693), (4, 2480 / 239), (7, 418 / 239)])
          (by decide +kernel)
    · exact parameter_strict
          (1260000 / 6833, [(1, 1564813964462999255180000 / 11919055142750597553333),
            (10, 242295104565054944421002 / 19187707678948715511),
            (11, 6085199790260849248016 / 19187707678948715511)])
          (by decide +kernel)

theorem parameterFourStrict92 : checkedParameterFourStrip92.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩, ?_⟩⟩
    · exact parameter_strict
          (10325516019 / 38844238400, [(0, 37516339 / 1353446475), (3, 101 / 57), (4, 158 / 57)])
          (by decide +kernel)
    · exact parameter_strict
          (789995927399 / 3186606884736, [(1, 13003715625 / 96563844992), (4, 23 / 12),
            (11, 11 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (4634944354009 / 9053422811136, [(1, 8759798125 / 91448715264), (4, 151 / 54),
            (10, 697 / 108)])
          (by decide +kernel)
    · exact parameter_strict
          (562551145813 / 8882684642304, [(1, 10489525625 / 89724087296), (4, 5 / 3),
            (7, 65 / 288), (13, 79 / 288)])
          (by decide +kernel)
    · exact parameter_strict
          (7635339 / 17437816, [(0, 437500 / 198157), (4, 999 / 116), (7, 325 / 232)])
          (by decide +kernel)
    · exact parameter_strict (2807 / 53856, [(1, 625 / 5984), (4, 103 / 54)]) (by decide +kernel)
    · exact parameter_strict
          (167909513731 / 328785756200, [(1, 2289255975 / 1195584568), (10, 102 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (333729149194730991 / 623504073788441296, [(1, 578543814781875 / 56682188526221936),
            (10, 30), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (443869475066748972 / 336383041450387327, [(0, 51471871004428000 / 30580276495489757),
            (4, 2), (10, 8), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 272, [(1, 12404215002980926175625 / 79038248483911941488),
            (7, 198185656438433500245 / 581163591793470158),
            (10, 11929786765160275780207 / 871745387690205237),
            (12, 198766820030226970403 / 581163591793470158)])
          (by decide +kernel)
    · exact parameter_strict
          (709386207966551250 / 3834905538536237, [(0, 468094776827580000 / 3834905538536237),
            (10, 1564081490585388 / 561233065789)])
          (by decide +kernel)
    · exact parameter_strict
          (425250807195 / 8065359319312, [(0, 3072738961250 / 1512254872371), (4, 10),
            (7, 49 / 48), (11, 145 / 48)])
          (by decide +kernel)

theorem parameterFourStrict93 : checkedParameterFourStrip93.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict94 : checkedParameterFourStrip94.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ?_⟩, ?_⟩⟩
    · exact parameter_strict
          (45622224973 / 164350236864, [(0, 12739108125 / 4980310208), (4, 28 / 3), (7, 25 / 12),
            (11, 19 / 12)])
          (by decide +kernel)
    · exact parameter_strict
          (316715846773 / 1584041055872, [(1, 78899961875 / 432011197056), (4, 23 / 12),
            (11, 11 / 24)])
          (by decide +kernel)
    · exact parameter_strict
          (2732371685865 / 6548213833238, [(0, 37224208125 / 297646083329), (4, 43 / 14),
            (10, 111 / 14)])
          (by decide +kernel)
    · exact parameter_strict
          (848230998985 / 2806377357102, [(0, 9630706875 / 42520869047), (4, 13 / 3), (7, 1 / 2),
            (10, 13 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (286976675245 / 2586732418347, [(0, 5302936875 / 78385830859), (4, 43 / 21),
            (7, 2 / 7), (10, 7 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (78750 / 401, [(1, 552405726851200 / 153899132761), (10, 11150070501667 / 383788361)])
          (by decide +kernel)
    · exact parameter_strict
          (2640030736729 / 7065039948043, [(0, 60122992050 / 642276358913), (10, 10559 / 991)])
          (by decide +kernel)
    · exact parameter_strict
          (162091411183784714 / 135952207260052799, [(0, 19229870678197050 / 12359291569095709),
            (4, 2), (10, 8), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (35 / 44, [(5, 10182866 / 8594649), (10, 384517424 / 8594649),
            (22, 2241781 / 34378596)])
          (by decide +kernel)
    · exact parameter_strict
          (6 / 11, [(5, 5091433 / 5729766), (10, 96129356 / 2864883), (22, 638333 / 5729766)])
          (by decide +kernel)
    · exact parameter_strict
          (101250 / 527, [(0, 1116385 / 5797), (10, 3973496692639 / 843912270),
            (12, 995941072981 / 21097806750)])
          (by decide +kernel)
    · exact parameter_strict
          (84489218179 / 106871691768, [(0, 26708128125 / 8905974314), (4, 10), (7, 43 / 24),
            (11, 19 / 24)])
          (by decide +kernel)

theorem parameterFourStrict95 : checkedParameterFourStrip95.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

end Erdos361.Certificates.Row24Signed
