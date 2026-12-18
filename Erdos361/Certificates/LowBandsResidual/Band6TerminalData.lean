module

public import Erdos361.Certificates.LowBandsResidual.Rank
public import Erdos361.Certificates.LowBandsResidual.TerminalCells
public import Erdos361.Certificates.LowBandsResidual.TerminalCosts

/-! # Band-six cells with a terminal mixed word

Each of the 59 leaves gives separate witnesses for the diverging and bounded
top. The bounded branch uses the top cap `8/45`. The checker
verifies the row count, the strict budget, the rank costs, and the numerical
bound on each listed interval. The mass bound assumes the recorded caps and
budget alternatives for the selected branch.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar (real le_real)

/-- The closing test for one top branch. -/
inductive Band6TerminalBranch where
  /-- The sum of the ordinary box caps. -/
  | plain (cap : NQ)
  /-- The earlier row, the multiplicities, the remaining row cap, the two box caps,
  and the large and small normalized budgets. -/
  | word (earlier r h : ℕ) (rest L R large small : NQ)
  /-- The branch requires a physical donor argument. -/
  | donor

/-- An interval with one case for each top branch. -/
structure Band6TerminalCell where
  /-- The left endpoint. -/
  lo : NQ
  /-- The right endpoint. -/
  hi : NQ
  /-- The number of rows. -/
  rows : ℕ
  /-- The witness when the top index diverges. -/
  diverging : Band6TerminalBranch
  /-- The witness when the top index is bounded, with top cap `8/45`. -/
  fixed : Band6TerminalBranch

/-- The upper width of the terminal row in this interval. -/
def Band6TerminalCell.width (c : Band6TerminalCell) : NQ :=
  (NQ.ofFrac 9 56).tsub (NQ.nsmul c.rows c.lo)

/-- Check one top branch against the baseline, including the mixed word's strict budget. -/
def Band6TerminalBranch.check (c : Band6TerminalCell) : Band6TerminalBranch → Bool
  | .plain cap => cap.le (NQ.ofFrac 1 56)
  | .word i r h rest L R large small =>
    let top := NQ.ofFrac 9 56
    let earlier := top.tsub (NQ.nsmul i c.lo)
    let last := top.tsub (NQ.nsmul (Nat.sub c.rows 1) c.lo)
    Nat.blt (Nat.succ i) c.rows &&
      ((NQ.nsmul r earlier).add (NQ.nsmul h last)).lt ((NQ.ofNat 1).add c.lo) &&
      terminalCostsOK 420 32 48 r h large small &&
      terminalWordOK (NQ.ofFrac 1 56) rest L R c.hi c.width r h large small
  | .donor => false

/-- Check the row count and both top branches. -/
def Band6TerminalCell.check (c : Band6TerminalCell) : Bool :=
  let top := NQ.ofFrac 9 56
  c.lo.lt c.hi && (top.divNat (Nat.succ c.rows)).le c.lo &&
    (NQ.nsmul c.rows c.hi).le top && c.diverging.check c && c.fixed.check c

/-- The bounds required of the masses of a branch. The word branch splits the sum into
the earlier row `X`, the terminal row `Y`, and the other rows `S`. -/
def Band6TerminalBranch.massBounds (c : Band6TerminalCell) (S X Y : ℝ) :
    Band6TerminalBranch → Prop
  | .plain cap => S + (X + Y) ≤ real cap
  | .word _ r h rest L R large small =>
    0 ≤ X ∧ 0 ≤ Y ∧ X ≤ real L ∧ Y ≤ real R ∧ S ≤ real rest ∧
      ((r : ℝ) * X / real c.hi + h * Y / real c.width ≤ real large ∨
        2 * r * X / real c.hi + h * Y / real c.width ≤ real small ∨
        r * X + h * Y ≤ real c.hi)
  | .donor => False

private theorem Band6TerminalBranch.mass_le {c : Band6TerminalCell} {b : Band6TerminalBranch}
    {S X Y : ℝ} (hok : b.check c = true) (hb : b.massBounds c S X Y) :
    S + (X + Y) ≤ real (NQ.ofFrac 1 56) := by
  cases b with
  | plain cap => exact hb.trans (le_real hok)
  | word i r h rest L R large small =>
    simp only [check, Bool.and_eq_true] at hok
    obtain ⟨hX₀, hY₀, hX, hY, hS, hbudget⟩ := hb
    exact terminalWordOK_sound hok.2 hX₀ hY₀ hX hY hS hbudget
  | donor => contradiction

/-- Terminal-word leaves, in increasing order of the left endpoint. -/
def band6TerminalCells : List Band6TerminalCell :=
  [⟨⟨9, 3639⟩, ⟨9, 3583⟩, 64,
      .plain ⟨84265399436157, 4776717048463359⟩,
      .word 0 6 5 ⟨16489894787983, 955343409692671⟩ ⟨1, 2239⟩ ⟨9, 57343⟩ ⟨41, 31⟩ ⟨17, 7⟩⟩,
    ⟨⟨3, 1119⟩, ⟨9, 3303⟩, 59,
      .plain ⟨11103775885701, 629076575578879⟩,
      .word 0 6 5 ⟨75777226768161, 4403536029052159⟩ ⟨1, 2064⟩ ⟨9, 52863⟩ ⟨41, 31⟩ ⟨17, 7⟩⟩,
    ⟨⟨3, 1063⟩, ⟨9, 3135⟩, 56,
      .plain ⟨73801318059057, 4179627417405439⟩,
      .word 0 6 4 ⟨71852113627311, 4179627417405439⟩ ⟨1, 1959⟩ ⟨9, 50175⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨9, 3135⟩, ⟨9, 3079⟩, 55,
      .plain ⟨1547902273391, 87340238585599⟩,
      .word 15 8 8 ⟨8663942847, 499087077631⟩ ⟨27, 66219⟩ ⟨9, 49279⟩ ⟨4, 2⟩ ⟨24, 10⟩⟩,
    ⟨⟨9, 2743⟩, ⟨3, 895⟩, 48,
      .plain ⟨96430795069, 5444586301439⟩,
      .word 1 6 6 ⟨163215371777, 9528026027519⟩ ⟨1, 1679⟩ ⟨3, 14335⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨3, 895⟩, ⟨9, 2631⟩, 47,
      .plain ⟨1323731546691, 74636203882239⟩,
      .word 13 8 8 ⟨184169078499, 10662314840319⟩ ⟨27, 56587⟩ ⟨9, 42111⟩ ⟨4, 2⟩ ⟨24, 10⟩⟩,
    ⟨⟨9, 2631⟩, ⟨9, 2575⟩, 46,
      .plain ⟨7612367364479, 429158172322879⟩,
      .word 13 8 8 ⟨29637591523763, 1716632689291519⟩ ⟨27, 55383⟩ ⟨9, 41215⟩ ⟨4, 2⟩ ⟨24, 10⟩⟩,
    ⟨⟨1, 279⟩, ⟨9, 2463⟩, 44,
      .plain ⟨246836647165, 13974438173695⟩,
      .word 0 6 3 ⟨1187039357043, 69872190868479⟩ ⟨1, 1539⟩ ⟨9, 39423⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨9, 2463⟩, ⟨9, 2407⟩, 43,
      .plain ⟨28450387026431, 1604678383468159⟩,
      .word 1 6 6 ⟨13671252937527, 802339191734079⟩ ⟨1, 1504⟩ ⟨9, 38527⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨9, 2407⟩, ⟨3, 783⟩, 42,
      .plain ⟨7961099353591, 447817223293439⟩,
      .word 12 8 8 ⟨53970660671327, 3134720563054079⟩ ⟨9, 16855⟩ ⟨3, 12543⟩ ⟨4, 2⟩ ⟨24, 10⟩⟩,
    ⟨⟨249, 64287⟩, ⟨9, 2295⟩, 41,
      .plain ⟨94563192760021, 5355147628550719⟩,
      .word 0 5 32 ⟨51838197703263, 3060084359171839⟩ ⟨1, 1434⟩ ⟨3, 12543⟩ ⟨67, 31⟩ ⟨43, 7⟩⟩,
    ⟨⟨9, 2295⟩, ⟨9, 2239⟩, 40,
      .plain ⟨561659979553, 31760086758399⟩,
      .word 0 6 4 ⟨269044020081, 15880043379199⟩ ⟨1, 1399⟩ ⟨9, 35839⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨237, 58239⟩, ⟨3, 727⟩, 39,
      .plain ⟨4378306741681, 247728676715519⟩,
      .word 0 6 4 ⟨1047831580049, 61932169178879⟩ ⟨1, 1364⟩ ⟨9, 35839⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨3, 727⟩, ⟨9, 2127⟩, 38,
      .plain ⟨1256441011297, 70904393688127⟩,
      .word 1 6 6 ⟨24020939074563, 1418087873762559⟩ ⟨1, 1329⟩ ⟨9, 34047⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨9, 2127⟩, ⟨675, 157471⟩, 37,
      .plain ⟨562078307955, 31896201415935⟩,
      .word 0 6 2 ⟨1073645317215, 63792402831871⟩ ⟨15, 19683⟩ ⟨675, 2519551⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨675, 157471⟩, ⟨9, 2071⟩, 37,
      .plain ⟨9781024461409, 552307908728575⟩,
      .word 0 6 4 ⟨23354544397043, 1380769771821439⟩ ⟨1, 1294⟩ ⟨9, 34047⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨1, 223⟩, ⟨9, 1959⟩, 35,
      .plain ⟨4637392759567, 261226713587839⟩,
      .word 1 6 6 ⟨11006221589353, 653066783969599⟩ ⟨1, 1224⟩ ⟨9, 31359⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨621, 133279⟩, ⟨9, 1903⟩, 34,
      .plain ⟨2308426767973, 130613356793919⟩,
      .word 0 5 26 ⟨10630453234963, 634407732999039⟩ ⟨1, 1189⟩ ⟨9, 31359⟩ ⟨61, 31⟩ ⟨37, 7⟩⟩,
    ⟨⟨201, 41887⟩, ⟨3, 615⟩, 33,
      .plain ⟨743602361230049, 41870910377936639⟩,
      .word 0 6 3 ⟨5176790494013, 307874341014239⟩ ⟨1, 1154⟩ ⟨9, 30463⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨195, 39423⟩, ⟨9, 1791⟩, 32,
      .plain ⟨112876383797, 6352017351679⟩,
      .word 0 6 3 ⟨106689353909, 6352017351679⟩ ⟨1, 1119⟩ ⟨3, 9855⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨9, 1791⟩, ⟨9, 1735⟩, 31,
      .plain ⟨2050287703319, 115686116017471⟩,
      .word 0 6 4 ⟨19328356414061, 1156861160174719⟩ ⟨1, 1084⟩ ⟨9, 27775⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨183, 34719⟩, ⟨3, 559⟩, 30,
      .plain ⟨122911221203933, 6941166961048319⟩,
      .word 0 6 3 ⟨18661961736541, 1119543058233599⟩ ⟨1, 1049⟩ ⟨9, 27775⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨177, 32479⟩, ⟨9, 1623⟩, 29,
      .plain ⟨11701732151, 657887511423⟩,
      .word 0 6 3 ⟨769673347637, 46052125799679⟩ ⟨1, 1014⟩ ⟨3, 8959⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨513, 90943⟩, ⟨9, 1567⟩, 28,
      .plain ⟨327970896809, 18420850319871⟩,
      .word 0 6 3 ⟨371112160163, 22232060730879⟩ ⟨1, 979⟩ ⟨9, 25983⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨9, 1567⟩, ⟨55, 9407⟩, 27,
      .plain ⟨387103947353, 21827841444863⟩,
      .word 1 6 4 ⟨60116047655, 3637973574143⟩ ⟨11, 10583⟩ ⟨55, 150527⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨53, 8735⟩, ⟨9, 1455⟩, 26,
      .plain ⟨3230445168323, 181925746962959⟩,
      .word 0 6 2 ⟨228596629047, 13861009292415⟩ ⟨1, 909⟩ ⟨1, 2687⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨459, 72799⟩, ⟨9, 1399⟩, 25,
      .plain ⟨5432266523, 305385449599⟩,
      .word 0 6 2 ⟨653992822699, 39700108447999⟩ ⟨1, 874⟩ ⟨9, 23295⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨21, 3199⟩, ⟨3, 447⟩, 24,
      .plain ⟨3391087813439, 190560520550399⟩,
      .word 0 6 2 ⟨208680092433, 12704034703359⟩ ⟨1, 839⟩ ⟨9, 22399⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨141, 20607⟩, ⟨285, 41215⟩, 23,
      .plain ⟨376445001749, 21154908622847⟩,
      .word 0 6 2 ⟨115487172835, 7051636207615⟩ ⟨19, 15455⟩ ⟨3, 7167⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨285, 41215⟩, ⟨9, 1287⟩, 23,
      .plain ⟨25260390695, 1425330722815⟩,
      .word 0 6 2 ⟨1837774293, 111353962719⟩ ⟨1, 804⟩ ⟨3, 14335⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨9, 1287⟩, ⟨9, 1231⟩, 22,
      .plain ⟨124303690055, 6987219086847⟩,
      .word 1 6 6 ⟨568703127429, 34936095434239⟩ ⟨1, 769⟩ ⟨9, 19711⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨129, 17247⟩, ⟨261, 34495⟩, 21,
      .plain ⟨42464762113, 2385879688191⟩,
      .word 0 6 2 ⟨193839744393, 11929398440959⟩ ⟨29, 21559⟩ ⟨9, 19711⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨123, 15679⟩, ⟨9, 1119⟩, 20,
      .word 0 5 15 ⟨511154270041, 31760086758399⟩ ⟨3, 2239⟩ ⟨3, 6271⟩ ⟨25, 15⟩ ⟨25, 7⟩,
      .word 1 6 6 ⟨103365142821, 6352017351679⟩ ⟨1, 699⟩ ⟨3, 6271⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨351, 42559⟩, ⟨711, 85119⟩, 19,
      .plain ⟨9833762552987, 553400145858559⟩,
      .word 0 6 2 ⟨44440661260287, 2767000729292799⟩ ⟨79, 53199⟩ ⟨9, 17919⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨9, 1063⟩, ⟨37, 4255⟩, 18,
      .word 1 6 4 ⟨35834411287, 2258201594879⟩ ⟨37, 25535⟩ ⟨37, 68095⟩ ⟨40, 32⟩ ⟨16, 8⟩,
      .word 4 7 7 ⟨2423940553, 150546772991⟩ ⟨3, 2127⟩ ⟨37, 68095⟩ ⟨49, 36⟩ ⟨7, 2⟩⟩,
    ⟨⟨37, 4255⟩, ⟨1, 111⟩, 18,
      .plain ⟨101714928983, 5716815616511⟩,
      .word 0 5 15 ⟨453763123007, 28584078082559⟩ ⟨1, 629⟩ ⟨9, 17023⟩ ⟨25, 15⟩ ⟨25, 7⟩⟩,
    ⟨⟨5, 543⟩, ⟨9, 951⟩, 17,
      .word 0 5 13 ⟨2080161235, 131688164607⟩ ⟨3, 1903⟩ ⟨1, 1791⟩ ⟨3, 1⟩ ⟨3, 0⟩,
      .word 0 6 3 ⟨10469970127, 658440823039⟩ ⟨1, 594⟩ ⟨1, 1791⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨9, 951⟩, ⟨297, 30463⟩, 16,
      .plain ⟨21567107805, 1208215887871⟩,
      .word 6 8 8 ⟨5142837141, 317951549439⟩ ⟨1485, 1157631⟩ ⟨297, 487423⟩ ⟨4, 2⟩ ⟨24, 10⟩⟩,
    ⟨⟨297, 30463⟩, ⟨603, 60927⟩, 16,
      .plain ⟨6154288180233, 345549743931391⟩,
      .word 0 6 2 ⟨27090673703629, 1727748719656959⟩ ⟨67, 38079⟩ ⟨9, 15231⟩ ⟨38, 32⟩ ⟨14, 8⟩⟩,
    ⟨⟨243, 20383⟩, ⟨9, 727⟩, 13,
      .word 0 5 9 ⟨3313646543, 217305856767⟩ ⟨3, 1455⟩ ⟨9, 12543⟩ ⟨11, 7⟩ ⟨5, 1⟩,
      .word 1 6 4 ⟨16717481243, 1086529283839⟩ ⟨1, 454⟩ ⟨9, 12543⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨75, 5823⟩, ⟨3, 223⟩, 12,
      .word 0 5 10 ⟨21983846883, 1456316173311⟩ ⟨1, 447⟩ ⟨9, 11647⟩ ⟨45, 31⟩ ⟨5, 1⟩,
      .word 1 6 4 ⟨333008408989, 21844742599679⟩ ⟨1, 419⟩ ⟨9, 11647⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨19, 1119⟩, ⟨1, 55⟩, 9,
      .word 0 5 6 ⟨24863437, 1745059711⟩ ⟨1, 335⟩ ⟨9, 8959⟩ ⟨41, 31⟩ ⟨17, 7⟩,
      .word 1 6 6 ⟨215817971, 14856589439⟩ ⟨3, 1035⟩ ⟨9, 8959⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨17, 895⟩, ⟨5, 255⟩, 8,
      .word 0 4 12 ⟨1447819895, 106235830271⟩ ⟨5, 1535⟩ ⟨1, 895⟩ ⟨11, 7⟩ ⟨5, 1⟩,
      .word 0 5 5 ⟨1447819895, 106235830271⟩ ⟨1, 287⟩ ⟨1, 895⟩ ⟨5, 3⟩ ⟨15, 7⟩⟩,
    ⟨⟨261, 12543⟩, ⟨135, 6271⟩, 7,
      .plain ⟨16653984255, 936086767615⟩,
      .word 0 4 8 ⟨752287995, 58505422975⟩ ⟨3, 783⟩ ⟨135, 100351⟩ ⟨5, 3⟩ ⟨2, 0⟩⟩,
    ⟨⟨135, 6271⟩, ⟨279, 12543⟩, 7,
      .word 0 5 5 ⟨4768380537, 360033372159⟩ ⟨93, 25087⟩ ⟨9, 7167⟩ ⟨5, 3⟩ ⟨15, 7⟩,
      .word 0 5 6 ⟨4768380537, 360033372159⟩ ⟨31, 7839⟩ ⟨9, 7167⟩ ⟨41, 31⟩ ⟨17, 7⟩⟩,
    ⟨⟨39, 1567⟩, ⟨81, 3135⟩, 6,
      .word 0 5 6 ⟨15885, 1259775⟩ ⟨27, 6271⟩ ⟨9, 6271⟩ ⟨41, 31⟩ ⟨17, 7⟩,
      .word 3 8 8 ⟨631899, 44092159⟩ ⟨9, 3135⟩ ⟨9, 6271⟩ ⟨4, 2⟩ ⟨24, 10⟩⟩,
    ⟨⟨81, 3135⟩, ⟨3, 111⟩, 6,
      .word 1 5 10 ⟨205, 15807⟩ ⟨9, 2071⟩ ⟨3, 3583⟩ ⟨45, 31⟩ ⟨5, 1⟩,
      .word 1 7 2 ⟨22019, 1659839⟩ ⟨9, 2071⟩ ⟨3, 3583⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨129, 4479⟩, ⟨33, 1119⟩, 5,
      .word 0 4 8 ⟨744381, 64563519⟩ ⟨11, 2239⟩ ⟨33, 17919⟩ ⟨5, 3⟩ ⟨2, 0⟩,
      .word 1 6 4 ⟨313819, 26174399⟩ ⟨99, 20719⟩ ⟨33, 17919⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨33, 1119⟩, ⟨27, 895⟩, 5,
      .word 0 4 8 ⟨18945, 1667071⟩ ⟨9, 1791⟩ ⟨3, 1791⟩ ⟨5, 3⟩ ⟨2, 0⟩,
      .word 0 4 8 ⟨18945, 1667071⟩ ⟨3, 559⟩ ⟨3, 1791⟩ ⟨5, 3⟩ ⟨2, 0⟩⟩,
    ⟨⟨27, 895⟩, ⟨69, 2239⟩, 5,
      .word 0 5 5 ⟨9683, 833535⟩ ⟨23, 4479⟩ ⟨9, 7167⟩ ⟨5, 3⟩ ⟨15, 7⟩,
      .word 0 5 5 ⟨9683, 833535⟩ ⟨23, 4199⟩ ⟨9, 7167⟩ ⟨5, 3⟩ ⟨15, 7⟩⟩,
    ⟨⟨69, 2239⟩, ⟨141, 4479⟩, 5,
      .word 1 5 9 ⟨18941, 1576959⟩ ⟨423, 82879⟩ ⟨47, 40319⟩ ⟨11, 7⟩ ⟨5, 1⟩,
      .word 1 6 6 ⟨292387, 23654399⟩ ⟨423, 82879⟩ ⟨47, 40319⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨141, 4479⟩, ⟨57, 1791⟩, 5,
      .word 1 5 11 ⟨7657, 630783⟩ ⟨171, 33151⟩ ⟨57, 51967⟩ ⟨23, 15⟩ ⟨11, 3⟩,
      .word 1 6 6 ⟨118199, 9461759⟩ ⟨171, 33151⟩ ⟨1, 1679⟩ ⟨14, 10⟩ ⟨2, 0⟩⟩,
    ⟨⟨81, 2239⟩, ⟨171, 4479⟩, 4,
      .word 0 4 7 ⟨1843, 192639⟩ ⟨57, 8959⟩ ⟨9, 4479⟩ ⟨41, 31⟩ ⟨17, 7⟩,
      .word 0 5 4 ⟨1843, 192639⟩ ⟨19, 2799⟩ ⟨9, 4479⟩ ⟨39, 31⟩ ⟨15, 7⟩⟩,
    ⟨⟨171, 4479⟩, ⟨9, 223⟩, 4,
      .word 0 5 5 ⟨87, 8943⟩ ⟨3, 447⟩ ⟨9, 4927⟩ ⟨5, 3⟩ ⟨15, 7⟩,
      .word 0 5 5 ⟨87, 8943⟩ ⟨1, 139⟩ ⟨1, 699⟩ ⟨5, 3⟩ ⟨15, 7⟩⟩,
    ⟨⟨39, 895⟩, ⟨3, 63⟩, 3,
      .plain ⟨341, 19263⟩,
      .word 1 6 4 ⟨1, 119⟩ ⟨9, 1375⟩ ⟨3, 895⟩ ⟨40, 32⟩ ⟨16, 8⟩⟩,
    ⟨⟨3, 63⟩, ⟨45, 895⟩, 3,
      .word 0 4 6 ⟨225, 34047⟩ ⟨15, 1791⟩ ⟨3, 895⟩ ⟨40, 32⟩ ⟨16, 8⟩,
      .word 1 6 5 ⟨1, 111⟩ ⟨225, 34047⟩ ⟨3, 895⟩ ⟨41, 31⟩ ⟨17, 7⟩⟩,
    ⟨⟨45, 895⟩, ⟨3, 55⟩, 3,
      .word 1 6 6 ⟨1, 111⟩ ⟨15, 2127⟩ ⟨3, 951⟩ ⟨14, 10⟩ ⟨2, 0⟩,
      .word 0 6 1 ⟨15, 2127⟩ ⟨1, 104⟩ ⟨1, 559⟩ ⟨37, 31⟩ ⟨13, 7⟩⟩,
    ⟨⟨27, 447⟩, ⟨15, 223⟩, 2,
      .plain ⟨1, 55⟩,
      .word 0 4 4 ⟨0, 0⟩ ⟨1, 83⟩ ⟨3, 447⟩ ⟨44, 38⟩ ⟨3, 1⟩⟩,
    ⟨⟨15, 223⟩, ⟨33, 447⟩, 2,
      .word 0 6 1 ⟨0, 0⟩ ⟨11, 895⟩ ⟨3, 447⟩ ⟨37, 31⟩ ⟨13, 7⟩,
      .plain ⟨1, 55⟩⟩]

/-- The next leaf uses a donor argument when the top index diverges. -/
def band6TerminalDonorCell : Band6TerminalCell :=
  ⟨⟨33, 447⟩, ⟨69, 895⟩, 2, .donor, .plain ⟨9, 559⟩⟩

/-- Both numerical branches of each terminal-priority leaf pass. -/
theorem band6TerminalCells_checked :
    band6TerminalCells.length = 59 ∧ band6TerminalCells.all Band6TerminalCell.check = true := by
  decide +kernel

/-- Either branch of a listed leaf passes its numerical checks. -/
theorem band6TerminalCells_branch_checked {c : Band6TerminalCell} (hc : c ∈ band6TerminalCells)
    {b : Band6TerminalBranch} (hbranch : b = c.diverging ∨ b = c.fixed) :
    b.check c = true := by
  have h := List.all_eq_true.mp band6TerminalCells_checked.2 c hc
  simp only [Band6TerminalCell.check, Bool.and_eq_true] at h
  rcases hbranch with rfl | rfl
  · exact h.1.2
  · exact h.2

/-- Either recorded branch gives the mass bound on its interval. -/
theorem band6TerminalCells_mass_le {c : Band6TerminalCell} (hc : c ∈ band6TerminalCells)
    {b : Band6TerminalBranch} (hbranch : b = c.diverging ∨ b = c.fixed) {S X Y : ℝ}
    (hm : b.massBounds c S X Y) : S + (X + Y) ≤ real (NQ.ofFrac 1 56) :=
  Band6TerminalBranch.mass_le (band6TerminalCells_branch_checked hc hbranch) hm

/-- The top cap holds at each order from 44 with the even saving. -/
theorem band6TerminalSourceTop_checked : largeCapOK 420 44 6 (NQ.ofFrac 8 45) = true := by
  decide +kernel

/-- The bounded-top case of the donor leaf closes by its ordinary box caps. -/
theorem band6TerminalDonorCell_fixed_checked :
    band6TerminalDonorCell.fixed.check band6TerminalDonorCell = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsResidual
