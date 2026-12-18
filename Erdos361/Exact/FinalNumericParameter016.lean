module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 16 through 31 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict16 : checkedParameterFourStrip16.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict17 : checkedParameterFourStrip17.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict (3 / 22, [(4, 1 / 6), (5, 1 / 6)]) (by decide +kernel)
    · exact parameter_strict
          (12228174721 / 2465434136, [(0, 141185100 / 28016297), (5, 3 / 8), (7, 3 / 8),
            (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (7560 / 11, [(0, 956027647800 / 1165719181), (4, 2009797228448 / 2225463891),
            (7, 1233374503828 / 2225463891), (10, 14514405058889 / 4450927782)])
          (by decide +kernel)
    · exact parameter_strict
          (7560 / 11, [(0, 21020580 / 1067), (4, 17971755 / 194), (7, 2839102 / 97)])
          (by decide +kernel)
    · exact parameter_strict
          (317 / 198, [(0, 175 / 33), (4, 287 / 18), (7, 6), (12, 7 / 72)])
          (by decide +kernel)

theorem parameterFourStrict18 : checkedParameterFourStrip18.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict
          (976053992 / 376553749, [(0, 918122646 / 376553749), (4, 9 / 13), (5, 11 / 26),
            (11, 5 / 26)])
          (by decide +kernel)
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (25133890 / 5815337, [(0, 26191224 / 5815337), (4, 1 / 2), (5, 1 / 2), (10, 19 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (292954067 / 218472232, [(0, 116994696 / 27309029), (4, 14), (7, 7 / 8), (12, 15 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (6876787999 / 1048195313, [(0, 12498926496 / 1048195313), (4, 24), (7, 5), (11, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (632 / 363, [(0, 448 / 121), (4, 281 / 33), (7, 15 / 11)])
          (by decide +kernel)

theorem parameterFourStrict19 : checkedParameterFourStrip19.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (57 / 11, [(0, 448 / 33), (4, 92 / 3), (7, 6), (10, 5 / 6)])
          (by decide +kernel)

theorem parameterFourStrict20 : checkedParameterFourStrip20.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (3 / 22, [(4, 1 / 6), (5, 1 / 6)]) (by decide +kernel)

theorem parameterFourStrict21 : checkedParameterFourStrip21.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (6474 / 2057, [(0, 1250 / 187), (4, 178 / 11), (7, 36 / 11)])
          (by decide +kernel)

theorem parameterFourStrict22 : checkedParameterFourStrip22.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact parameter_strict
          (11250 / 17, [(0, 116885055425 / 163606368), (3, 5098463750 / 902241),
            (4, 51011002987 / 9623904), (7, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (11250 / 17, [(0, 202917222278125 / 248053524141), (4, 46515432169627 / 43774151319),
            (7, 28557536486972 / 43774151319), (10, 335988795235111 / 87548302638)])
          (by decide +kernel)
    · exact parameter_strict
          (11250 / 17, [(0, 52476250 / 10387), (4, 39187570 / 1833), (7, 40695220 / 5499)])
          (by decide +kernel)
    · exact parameter_strict
          (2525686782 / 1945747529, [(0, 1247163125 / 353772278), (4, 21 / 2), (5, 1),
            (10, 15 / 2)])
          (by decide +kernel)

theorem parameterFourStrict23 : checkedParameterFourStrip23.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (3 / 22, [(4, 1 / 6), (5, 1 / 6)]) (by decide +kernel)

theorem parameterFourStrict24 : checkedParameterFourStrip24.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (24203 / 4488, [(0, 1875 / 136), (4, 92 / 3), (7, 5), (10, 5 / 6)])
          (by decide +kernel)

theorem parameterFourStrict25 : checkedParameterFourStrip25.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩, ?_⟩
    · exact parameter_strict
          (50625 / 68, [(0, 142184550825 / 174697664), (3, 45647863750 / 8188953),
            (4, 914144673185 / 174697664), (7, 2)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 68, [(0, 8682296734861875 / 9664677288988),
            (4, 448557863562232 / 426382821573), (7, 277380354167873 / 426382821573),
            (10, 1641388406182208 / 426382821573)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 68, [(0, 74676028080903750 / 54719843484557),
            (4, 19256487569665035 / 6437628645242), (7, 14635672591674903 / 12875257290484),
            (12, 730891692185673 / 12875257290484)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 68, [(0, 162964510419999375 / 45843307882588),
            (4, 8859085739594290 / 674166292391), (7, 2436699671069555 / 674166292391),
            (10, 4286481670944175 / 674166292391)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 68, [(0, 46779800575820625 / 30076908102596),
            (4, 1784181194900130 / 442307472097), (7, 452103358298688 / 442307472097),
            (10, 482970208674765 / 442307472097)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 68, [(0, 18367899397733475 / 10389955001948),
            (4, 775003381675020 / 152793455911), (7, 196132822773941 / 152793455911),
            (12, 41284939894848 / 152793455911)])
          (by decide +kernel)
    · exact parameter_strict
          (50625 / 68, [(0, 2081418131289375 / 13656985292), (4, 328733020614609 / 401676038),
            (7, 88504742754597 / 401676038), (12, 88504742754597 / 401676038)])
          (by decide +kernel)
    · exact parameter_strict
          (369976886416741239760 / 487226897809224243,
            [(0, 7003136087682410000 / 14764451448764371),
            (7, 743822793021139975 / 2605491432134889),
            (10, 38633623385608940624 / 2605491432134889),
            (12, 743822793021139975 / 2605491432134889)])
          (by decide +kernel)
    · exact parameter_strict
          (31853 / 9724, [(0, 5625 / 884), (4, 14), (7, 97 / 26)])
          (by decide +kernel)

theorem parameterFourStrict26 : checkedParameterFourStrip26.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict
          (221236498729 / 64980487676, [(0, 211239500625 / 64980487676), (4, 9 / 13),
            (5, 3 / 13), (10, 10 / 13)])
          (by decide +kernel)
    · exact parameter_strict
          (100295 / 69564, [(0, 1875 / 2108), (4, 1 / 31)])
          (by decide +kernel)

theorem parameterFourStrict27 : checkedParameterFourStrip27.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (101250 / 187, [(0, 2241894013875 / 3607900208), (3, 6825690625 / 1205849),
            (4, 410695434993 / 77174336), (7, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (7489 / 4862, [(0, 11250 / 2431), (4, 14), (7, 97 / 26)])
          (by decide +kernel)
    · exact parameter_strict
          (104500109821 / 37275131498, [(0, 78512079375 / 18637565749), (4, 13 / 2),
            (10, 15 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (3974 / 2057, [(0, 11250 / 2057), (4, 178 / 11), (7, 115 / 33)])
          (by decide +kernel)

theorem parameterFourStrict28 : checkedParameterFourStrip28.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ?_⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (5435 / 4114, [(0, 2250 / 2057), (4, 2 / 5), (5, 19 / 110)])
          (by decide +kernel)

theorem parameterFourStrict29 : checkedParameterFourStrip29.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (1141724034827 / 508454754808, [(0, 78947600625 / 23111579764), (4, 39 / 8),
            (10, 25 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (24511 / 58344, [(0, 1875 / 442), (4, 211 / 12), (7, 29 / 8)])
          (by decide +kernel)

theorem parameterFourStrict30 : checkedParameterFourStrip30.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
    · exact parameter_strict (375 / 341, [(0, 560 / 1023), (4, 1 / 31)]) (by decide +kernel)
    · exact parameter_strict
          (372321489 / 168106136, [(0, 71135260 / 21013267), (4, 39 / 8), (10, 25 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (2831642673 / 679573103, [(0, 6476625680 / 679573103), (4, 24), (7, 6), (11, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (159847243 / 229324722, [(0, 741838160 / 114662361), (4, 26), (7, 9 / 2), (12, 5 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (2136155893 / 458649444, [(0, 786817360 / 114662361), (4, 11), (7, 13 / 4),
            (11, 13 / 4)])
          (by decide +kernel)

theorem parameterFourStrict31 : checkedParameterFourStrip31.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (3875 / 1683, [(0, 125 / 17), (4, 190 / 9), (7, 13 / 3), (10, 2 / 9)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
