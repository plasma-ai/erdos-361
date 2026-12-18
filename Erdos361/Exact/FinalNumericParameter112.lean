module

public import Erdos361.Exact.FinalNumericParameterBasic
import Mathlib.Tactic.IntervalCases

/-! # Strictness for parameter-four strips 112 through 127 -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

set_option maxHeartbeats 2000000

theorem parameterFourStrict112 : checkedParameterFourStrip112.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
    · exact parameter_strict
          (102876553 / 166600000, [(1, 3539313 / 6664000), (3, 179 / 24), (4, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (369453551 / 531374338, [(0, 1283705520 / 265687169), (4, 18), (7, 9 / 2), (10, 10)])
          (by decide +kernel)
    · exact parameter_strict
          (8671 / 60027, [(0, 15680 / 20009), (4, 665 / 321), (7, 143 / 321)])
          (by decide +kernel)
    · exact parameter_strict
          (31602355324763 / 377412424556250, [(0, 216771692374132 / 691922778353125), (2, 7 / 9),
            (10, 146 / 57)])
          (by decide +kernel)

theorem parameterFourStrict113 : checkedParameterFourStrip113.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict (107 / 2178, [(0, 280 / 363), (4, 8 / 3)]) (by decide +kernel)
    · exact parameter_strict
          (4136062985 / 14274442512, [(1, 114165050 / 892152657), (4, 95 / 432), (10, 527 / 432)])
          (by decide +kernel)
    · exact parameter_strict
          (18940 / 57717, [(0, 4480 / 19239), (4, 116 / 477)])
          (by decide +kernel)
    · exact parameter_strict (369 / 2816, [(1, 45 / 88), (4, 29 / 256)]) (by decide +kernel)
    · exact parameter_strict
          (13782038851 / 29941605485, [(0, 3518557728 / 5988321097), (4, 3 / 5), (10, 52 / 5)])
          (by decide +kernel)
    · exact parameter_strict
          (96001819522704343 / 462498683874881148, [(1, 72645419085602740 / 115624670968720287),
            (4, 109 / 36), (10, 155 / 36), (12, 2 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (9 / 44, [(1, 18 / 11), (4, 8), (6, 1 / 2), (7, 3 / 2), (22, 63 / 44)])
          (by decide +kernel)
    · exact parameter_strict
          (1440 / 11, [(1, 6323144974006273560 / 34933233053315047),
            (10, 79281344454537839075 / 6351496918784554),
            (11, 988833478615890798 / 3175748459392277)])
          (by decide +kernel)

theorem parameterFourStrict114 : checkedParameterFourStrip114.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (419859938 / 1750715967, [(1, 85857760 / 583571989), (4, 7 / 39), (10, 19 / 39)])
          (by decide +kernel)
    · exact parameter_strict
          (19578 / 91597, [(1, 5040 / 91597), (4, 188 / 757)])
          (by decide +kernel)
    · exact parameter_strict
          (2212653968 / 22562672649, [(1, 3390493120 / 22562672649), (4, 109 / 123),
            (12, 13 / 123)])
          (by decide +kernel)
    · exact parameter_strict
          (89697358800 / 172657039423, [(0, 89697358800 / 172657039423), (4, 17 / 82),
            (10, 516 / 41)])
          (by decide +kernel)
    · exact parameter_strict
          (379756561807976255 / 2384410988557866906,
            [(0, 414531752723574080 / 397401831426311151), (4, 17 / 18), (10, 169 / 18), (12, 1)])
          (by decide +kernel)
    · exact parameter_strict
          (9706566141 / 17870173288, [(0, 2883549375 / 4467543322), (4, 21 / 2), (7, 9 / 8),
            (12, 1 / 8)])
          (by decide +kernel)
    · exact parameter_strict
          (15120 / 121, [(1, 28533820380804314100 / 193670806803984499),
            (10, 383548869180622139685 / 35212873964360818),
            (11, 4802063680937480675 / 17606436982180409)])
          (by decide +kernel)

theorem parameterFourStrict115 : checkedParameterFourStrip115.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (3037 / 770000, [(1, 64619 / 110000), (3, 5 / 2), (4, 11 / 4)])
          (by decide +kernel)

theorem parameterFourStrict116 : checkedParameterFourStrip116.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict117 : checkedParameterFourStrip117.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict
          (20812153 / 73150000, [(0, 6258711 / 41800000), (2, 23 / 72)])
          (by decide +kernel)

theorem parameterFourStrict118 : checkedParameterFourStrip118.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict (0, []) (by decide +kernel)
    · exact parameter_strict
          (2549573792033 / 9027672905812, [(1, 187290637800 / 2256918226453), (11, 27 / 386)])
          (by decide +kernel)
    · exact parameter_strict
          (12400369478 / 58783831227, [(1, 652738520 / 19594610409), (4, 26 / 99), (10, 10 / 99)])
          (by decide +kernel)
    · exact parameter_strict
          (302013368431 / 1857625137544, [(1, 117450222540 / 232203142193), (4, 31 / 44),
            (12, 5 / 44)])
          (by decide +kernel)
    · exact parameter_strict
          (10164089036 / 44189207953, [(1, 46499584320 / 44189207953), (10, 8)])
          (by decide +kernel)
    · exact parameter_strict
          (1680007127 / 10920902652, [(0, 237289780 / 910075221), (4, 23 / 108), (10, 769 / 108)])
          (by decide +kernel)

theorem parameterFourStrict119 : checkedParameterFourStrip119.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ?_⟩
    · exact parameter_strict
          (303642 / 2646875, [(0, 2084571 / 2646875), (3, 4 / 3), (4, 31 / 11)])
          (by decide +kernel)
    · exact parameter_strict (149 / 1568, [(1, 6 / 77), (4, 1285 / 1568)]) (by decide +kernel)
    · exact parameter_strict
          (1568152045 / 4709374164, [(1, 129961531 / 392447847), (4, 17 / 36), (10, 367 / 36)])
          (by decide +kernel)
    · exact parameter_strict
          (2247809897677 / 8113371927001, [(4, 7278251809387 / 737579266091),
            (7, 1635168135824 / 737579266091), (10, 8210912778524 / 737579266091),
            (12, 160009603642 / 737579266091)])
          (by decide +kernel)
    · exact parameter_strict
          (14112757 / 58552153, [(1, 108314472 / 58552153), (4, 1), (10, 10)])
          (by decide +kernel)

theorem parameterFourStrict120 : checkedParameterFourStrip120.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · exact parameter_strict (0, []) (by decide +kernel)

theorem parameterFourStrict121 : checkedParameterFourStrip121.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict
          (30240 / 11, [(0, 206045716086 / 73226329), (3, 34995137500 / 6656939),
            (4, 525226624755 / 106511024)])
          (by decide +kernel)
    · exact parameter_strict
          (30240 / 11, [(0, 17498954340720 / 2847077729), (4, 690073497126533 / 39859088206),
            (7, 178278785450205 / 39859088206), (11, 258735211141231 / 119577264618)])
          (by decide +kernel)
    · exact parameter_strict
          (2814591848375785 / 1020973941812, [(0, 678137808780040 / 255243485453),
            (5, 9132976766951 / 92815812892), (7, 9411424205627 / 92815812892),
            (10, 1557428030304653 / 278447438676)])
          (by decide +kernel)
    · exact parameter_strict
          (3 / 22, [(1, 9 / 22), (6, 3),
            (10, 15111990046769562569657593 / 6599620720961881655625),
            (19, 125661729859386189715253 / 26398482883847526622500),
            (25, 244950099999213 / 1402795516793)])
          (by decide +kernel)
    · exact parameter_strict
          (30240 / 11, [(0, 106960609590597 / 33506281336), (4, 6549886714297 / 3046025576),
            (7, 926288558565 / 3046025576)])
          (by decide +kernel)
    · exact parameter_strict
          (30240 / 11, [(0, 379980790254 / 36867919), (2, 692628025000 / 23461403),
            (4, 12006076404667 / 375382448), (7, 2770676329821 / 187691224)])
          (by decide +kernel)

theorem parameterFourStrict122 : checkedParameterFourStrip122.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict
          (33750 / 17, [(0, 265786762725 / 129614392), (3, 5054952500 / 953047),
            (4, 75867174615 / 15248752)])
          (by decide +kernel)
    · exact parameter_strict
          (33750 / 17, [(0, 35427986251845750 / 15295569657523),
            (4, 1505333219246514 / 899739391619), (7, 2435375376092294 / 4498696958095),
            (11, 919245284146352 / 4498696958095)])
          (by decide +kernel)
    · exact parameter_strict
          (33750 / 17, [(0, 72665869289231250 / 30725682506761),
            (4, 307666009301142 / 164308462603), (7, 851088163502592 / 1807393088633),
            (10, 612722163940396 / 1807393088633)])
          (by decide +kernel)
    · exact parameter_strict
          (5530573641270948934185 / 2769923087478715168,
            [(0, 492485051369992876875 / 251811189770792288),
            (10, 70193783965324241 / 30520102186182)])
          (by decide +kernel)
    · exact parameter_strict
          (33750 / 17, [(0, 350848032110955 / 140409931172), (4, 10288911787303 / 4129703858)])
          (by decide +kernel)
    · exact parameter_strict
          (33750 / 17, [(0, 94580066925 / 786508), (2, 272532110000 / 589881),
            (4, 787306311009 / 1573016), (7, 181686434775 / 786508)])
          (by decide +kernel)

theorem parameterFourStrict123 : checkedParameterFourStrip123.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ?_⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict
          (10080 / 11, [(0, 28469931 / 29408), (3, 481323125 / 88224), (4, 2409839477 / 470528),
            (7, 3 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (10080 / 11, [(0, 10029760686120 / 7675894039), (4, 1377633902457 / 697808549),
            (7, 445169257435 / 697808549), (11, 170061162073 / 697808549)])
          (by decide +kernel)
    · exact parameter_strict
          (1417119605510715 / 1533899659369, [(0, 181049686629120 / 219128522767),
            (5, 13121220689754 / 139445423579), (7, 13539556960491 / 139445423579),
            (10, 1306391244664943 / 239049297564)])
          (by decide +kernel)
    · exact parameter_strict
          (10080 / 11, [(0, 33666028540272521729 / 19646799626121712),
            (4, 1796077754950819677 / 446518173320948),
            (7, 735212316689356129 / 1786072693283792),
            (12, 735212316689356129 / 1786072693283792)])
          (by decide +kernel)
    · exact parameter_strict
          (5197077247733871277011 / 5652422165431514275,
            [(0, 4970617116594770147136 / 5652422165431514275),
            (10, 138981318726902617354 / 61662787259252883)])
          (by decide +kernel)
    · exact parameter_strict
          (10080 / 11, [(0, 11816606617641 / 7493018060), (4, 1091917799299 / 340591730)])
          (by decide +kernel)
    · exact parameter_strict
          (10080 / 11, [(0, 6173126983968 / 3684309277), (2, 2991964300000 / 1004811621),
            (4, 1048008075043 / 334937207), (7, 559116273200 / 334937207)])
          (by decide +kernel)

theorem parameterFourStrict124 : checkedParameterFourStrip124.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
    · exact parameter_strict
          (101250 / 289, [(1, 298911805746831 / 32731215200), (3, 6230480678 / 424713),
            (4, 3880710667 / 283142), (7, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (222477493 / 1555840000, [(0, 456908863 / 141440000), (4, 14), (7, 135 / 52)])
          (by decide +kernel)
    · exact parameter_strict
          (1314175286 / 3708170543, [(0, 1188968125 / 674212826), (4, 13 / 2), (10, 15 / 2)])
          (by decide +kernel)
    · exact parameter_strict
          (20730471 / 16635520, [(0, 3243639 / 302464), (2, 10), (4, 14), (7, 6)])
          (by decide +kernel)

theorem parameterFourStrict125 : checkedParameterFourStrip125.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (1260000 / 3497, [(1, 131773342861347264 / 4613143976935), (3, 84917899520 / 1898089),
            (4, 396415764627 / 9490445), (7, 3)])
          (by decide +kernel)
    · exact parameter_strict
          (309193904762267 / 437816775660000, [(0, 591738914824089 / 145938925220000),
            (4, 91 / 6), (10, 7 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (9319131251 / 14593892522, [(0, 4327886250 / 7296946261), (10, 14)])
          (by decide +kernel)
    · exact parameter_strict
          (83587377749 / 30371005478, [(0, 3736676250 / 1380500249), (10, 14)])
          (by decide +kernel)
    · exact parameter_strict
          (66352269 / 35350480, [(0, 29192751 / 2570944), (2, 10), (4, 14)])
          (by decide +kernel)

theorem parameterFourStrict126 : checkedParameterFourStrip126.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨⟨?_, ?_⟩, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · exact parameter_strict
          (50625 / 136, [(1, 616288232794041 / 15669009208), (3, 11918903500800 / 115213303),
            (4, 15216062732820 / 115213303), (7, 2028808364376 / 115213303)])
          (by decide +kernel)
    · exact parameter_strict
          (20837327955701460197703750 / 57517369050022987495819,
            [(0, 17302880262409707373380000 / 57517369050022987495819),
            (7, 1001737084043703515808 / 16447631984564766227),
            (10, 363832638492723395105145 / 16447631984564766227),
            (12, 71715447718547281206540 / 16447631984564766227)])
          (by decide +kernel)
    · exact parameter_strict
          (1260000 / 3497, [(0, 603208330492509 / 895741226146), (4, 384679324785 / 256145618)])
          (by decide +kernel)
    · exact parameter_strict
          (1260000 / 3497, [(0, 164641307600000000 / 291008953687569),
            (4, 30305648785341 / 27738914659), (7, 24266710160000 / 83216743977),
            (11, 24266710160000 / 83216743977)])
          (by decide +kernel)
    · exact parameter_strict
          (358121062573771 / 68576371077500, [(0, 125439977253983 / 18702646657500), (4, 20 / 3),
            (10, 22 / 3)])
          (by decide +kernel)
    · exact parameter_strict
          (25605995625 / 457035050602, [(0, 25605995625 / 457035050602), (4, 13 / 64),
            (10, 883 / 64)])
          (by decide +kernel)
    · exact parameter_strict
          (5413408130089 / 2531053820152, [(0, 177030670000 / 86285925687), (5, 13 / 24),
            (10, 97 / 6)])
          (by decide +kernel)
    · exact parameter_strict
          (2112651 / 884741, [(0, 420000 / 80431), (4, 292 / 23), (7, 55 / 23)])
          (by decide +kernel)

theorem parameterFourStrict127 : checkedParameterFourStrip127.Strict := by
  intro h hlo hhi
  interval_cases h <;> try exact parameter_empty
  · refine ⟨⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ⟨⟨⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · exact parameter_strict
          (8064 / 11, [(0, 6037877013 / 7691596), (3, 3891140625 / 699236),
            (4, 58398574995 / 11187776)])
          (by decide +kernel)
    · exact parameter_strict
          (8064 / 11, [(0, 11756567395104 / 8634446227), (4, 4758688207515 / 1569899314),
            (7, 1808426854377 / 1569899314), (12, 90338730687 / 1569899314)])
          (by decide +kernel)
    · exact parameter_strict
          (8064 / 11, [(0, 10798705762688 / 2928783539), (4, 3677653525548 / 266253049),
            (7, 1011545685997 / 266253049), (10, 1779507690903 / 266253049)])
          (by decide +kernel)
    · exact parameter_strict
          (8064 / 11, [(0, 483396398464 / 218367897), (4, 52147665358 / 6617209),
            (7, 20853772376 / 6617209), (10, 52220454657 / 6617209)])
          (by decide +kernel)
    · exact parameter_strict
          (8064 / 11, [(0, 3484516313888 / 1035610125), (4, 1178527759509 / 87869950),
            (7, 2872318171811 / 659024625), (12, 442601442569 / 263609850)])
          (by decide +kernel)
    · exact parameter_strict
          (1490477428215631 / 2029081463816, [(0, 162001907652032 / 253635182977),
            (5, 17208839305837 / 184461951256), (10, 371092935607424 / 69173231721)])
          (by decide +kernel)
    · exact parameter_strict
          (8064 / 11, [(0, 388267941187 / 229773984), (4, 96982454477 / 20888544),
            (7, 1145508127 / 2611068)])
          (by decide +kernel)
    · exact parameter_strict
          (3 / 22, [(1, 9 / 22),
            (10, 1179767116759300539187825973807 / 365296469554641843192186216),
            (14, 2310570174450039554242679941 / 228310293471651151995116385),
            (27, 273707383204904536908161278181 / 1826482347773209215960931080)])
          (by decide +kernel)
    · exact parameter_strict
          (8064 / 11, [(0, 1091947160864 / 673955535), (4, 263831107327 / 61268685)])
          (by decide +kernel)
    · exact parameter_strict
          (1037027691443828587691 / 1413391038447217500,
            [(0, 244824266018003592704 / 353347759611804375),
            (7, 920560594834561 / 22842683449652), (10, 13116370377679213 / 5710670862413)])
          (by decide +kernel)
    · exact parameter_strict
          (2662927987806035828629 / 3626974515876277500,
            [(0, 599970327112406661376 / 906743628969069375),
            (7, 4219286135280431 / 58617769953556), (10, 59994357532453940 / 14654442488389)])
          (by decide +kernel)
    · exact parameter_strict
          (8064 / 11, [(0, 2212354667040 / 1308495001), (2, 446505000000 / 118954091),
            (4, 469629618660 / 118954091), (7, 250469129952 / 118954091)])
          (by decide +kernel)

end Erdos361.Certificates.Row24Signed
