module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 0 through 15 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict0 : checkedParameterFourStrip0.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (1611062 / 69003, [(0, 16250 / 697), (4, 43 / 41), (5, 43 / 123)])
          (by decide +kernel)
    · exact parameter_strict
          (160721922719 / 7241442604, [(0, 29326899375 / 1316625928), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict (101327 / 7293, [(0, 3750 / 221), (4, 14)]) (by decide +kernel)

theorem parameterFourStrict1 : checkedParameterFourStrip1.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (139359344603 / 18592157848, [(0, 6401739375 / 845098084), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (21619 / 13090, [(0, 1125 / 238), (4, 14), (7, 393 / 70)])
          (by decide +kernel)

theorem parameterFourStrict2 : checkedParameterFourStrip2.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (817244 / 69003, [(0, 8125 / 697), (4, 37 / 123), (5, 20 / 123)])
          (by decide +kernel)
    · exact parameter_strict
          (219832870583 / 17735163028, [(0, 40226113125 / 3224575096), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (5803 / 7293, [(0, 1875 / 442), (4, 14), (7, 60 / 13)])
          (by decide +kernel)

theorem parameterFourStrict3 : checkedParameterFourStrip3.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (20709 / 9707, [(0, 20250 / 9707), (4, 122 / 571)])
          (by decide +kernel)
    · exact parameter_strict
          (47528422099 / 7203490184, [(0, 546607125 / 81857843), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (36953 / 6732, [(0, 625 / 68), (4, 287 / 18), (7, 5), (12, 7 / 72)])
          (by decide +kernel)

theorem parameterFourStrict4 : checkedParameterFourStrip4.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (436 / 77, [(0, 60 / 11), (4, 3 / 7), (5, 5 / 28)])
          (by decide +kernel)
    · exact parameter_strict
          (91550759 / 65522248, [(0, 50995245 / 16380562), (4, 8), (7, 19 / 8), (12, 19 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (60968089 / 8341124, [(0, 123263175 / 16682248), (5, 3 / 8), (7, 3 / 8), (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (1171 / 165, [(0, 112 / 11), (4, 14), (7, 28 / 5)])
          (by decide +kernel)

theorem parameterFourStrict5 : checkedParameterFourStrip5.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · exact parameter_strict
          (253227736969 / 74763815126, [(0, 19836230625 / 6796710466), (5, 1 / 4), (11, 1 / 4)])
          (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (10870914913 / 1982326808, [(0, 125325000 / 22526441), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (619802175829 / 296659727672, [(0, 33930129375 / 6742266538), (4, 14), (7, 15 / 8),
            (12, 15 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (64250 / 11781, [(0, 1250 / 119), (4, 190 / 9), (7, 13 / 3), (12, 2 / 9)])
          (by decide +kernel)

theorem parameterFourStrict6 : checkedParameterFourStrip6.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (14539 / 561, [(0, 625 / 17), (4, 128 / 3), (7, 9), (10, 5 / 6)])
          (by decide +kernel)

theorem parameterFourStrict7 : checkedParameterFourStrip7.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict8 : checkedParameterFourStrip8.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (1322 / 33, [(0, 560 / 11), (4, 128 / 3), (10, 5 / 6)])
          (by decide +kernel)

theorem parameterFourStrict9 : checkedParameterFourStrip9.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (84952256986 / 6749145689, [(0, 83913926880 / 6749145689), (4, 9 / 13), (5, 3 / 13),
            (10, 10 / 13)])
          (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict10 : checkedParameterFourStrip10.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (878514053 / 167381368, [(0, 111478560 / 20922671), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (1037 / 286, [(0, 960 / 143), (4, 14), (7, 97 / 26)])
          (by decide +kernel)
    · exact parameter_strict
          (203 / 33, [(0, 160 / 11), (4, 92 / 3), (7, 6), (12, 5 / 6)])
          (by decide +kernel)

theorem parameterFourStrict11 : checkedParameterFourStrip11.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (11207 / 1122, [(0, 625 / 34), (4, 92 / 3), (7, 5), (10, 5 / 6)])
          (by decide +kernel)

theorem parameterFourStrict12 : checkedParameterFourStrip12.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact parameter_strict
          (16875 / 17, [(0, 267813951075 / 252319168), (3, 1247998750 / 231911),
            (4, 75101863827 / 14842304), (7, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (16875 / 17, [(0, 191606291782875 / 139539985378), (4, 7898670703581 / 4104117217),
            (7, 5104568387545 / 8208234434), (11, 1950025046773 / 8208234434)])
          (by decide +kernel)
    · exact parameter_strict
          (4131005452 / 1053758651, [(0, 1021063125 / 191592482), (4, 13 / 2), (10, 15 / 2)])
          (by decide +kernel)

theorem parameterFourStrict13 : checkedParameterFourStrip13.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (30230 / 17391, [(0, 625 / 527), (4, 1 / 31)]) (by decide +kernel)

theorem parameterFourStrict14 : checkedParameterFourStrip14.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict (3 / 22, [(4, 1 / 6), (5, 1 / 6)]) (by decide +kernel)
    · exact parameter_strict
          (111561647 / 25575000, [(0, 16015909 / 3196875), (4, 21 / 8), (5, 1 / 2), (10, 59 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (343293635885 / 316124792016, [(0, 18315606400 / 6585933167), (4, 8), (7, 115 / 48),
            (12, 115 / 48)])
          (by decide +kernel)
    · exact parameter_strict
          (65538657683968 / 91291288649, [(0, 41584683114240 / 91291288649),
            (5, 70100232614 / 267716389), (7, 70100232614 / 267716389),
            (10, 4217525761567 / 267716389)])
          (by decide +kernel)
    · exact parameter_strict
          (241920 / 341, [(0, 12464315880746688 / 11403121153567),
            (4, 64811608225821 / 33440237987), (7, 20927358220649 / 33440237987),
            (11, 7784459290355 / 33440237987)])
          (by decide +kernel)
    · exact parameter_strict
          (10877 / 6138, [(0, 5600 / 1023), (4, 287 / 18), (7, 6), (12, 7 / 72)])
          (by decide +kernel)

theorem parameterFourStrict15 : checkedParameterFourStrip15.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (283 / 33, [(0, 560 / 33), (4, 92 / 3), (7, 6), (10, 5 / 6)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
