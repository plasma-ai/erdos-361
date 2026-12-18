module

public import Mathlib.Data.List.Sublists

/-! # The doubled pair of ranges B and C of row 3: the checker

The doubled pair uses the least scale `a₀ = 11/500` on multiples of `60060`. After contraction,
a violation fixes an odd order `e ∤ 60060`, a tail support `T ∋ 0` of `(e - 1)/2` labels with
the target `b ∉ T + T`, and full tails of `T` from `1/2 - a₀`. So every word of first heights
whose label complements the target into `T` costs at least `ℓ = 1/2 + a₀`.
The checks bound `e P(c)` by `e μ`, with `c = 67/220` and
`μ = 3/55`, in integer units of `1/W`:

* the census: every odd order `9 ≤ e < 251` with `e ∤ 60060` other than `9` and `17`, and every
  count `m` of occupied nonzero labels other than `mixedCases`, by the floors `ℓ/h` of repeated
  ranks and the paired ranks;
* the supports at orders `9` (targets `3` and `6`) and `17` (target `1`): every tail support and
  every set of occupied labels, by the widths of first heights, symmetric reflections and pairs,
  or by a listed repair: one pair of occupied labels whose
  word reaches the tail, or one label with three copies on the target charged against the
  missing multiples of the order. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Doubled

/-- The unit `1/W` of the widths: every denominator below is a divisor of `W`. -/
def unitW : ℕ := 2677114440000

/-- The cutoff `c = 67/220` in units of `1/W`. -/
def cutU : ℕ := 815303034000

/-- The least scale `a₀ = 11/500` in units of `1/W`. -/
def minU : ℕ := 58896517680

/-- The word budget `ℓ = 261/500` in units of `1/W`. -/
def budU : ℕ := 1397453737680

/-- The bound `μ = 3/55` in units of `1/W`. -/
def capU : ℕ := 146024424000

/-- The rank a word must reach modulo `d` in a contracted support of order `e`: `(e + 1)/2` at
`d = e` and `(d - 3)/2` at a proper divisor. -/
def rankAt (e d : ℕ) : ℕ := if d = e then (e + 1) / 2 else (d - 3) / 2

/-! ## The census -/

/-- The orders whose supports are checked instead. -/
def supportOrders : List ℕ := [9, 17]

/-- The cardinalities `(e, m)` closed by a mixed rank word instead. -/
def mixedCases : List (ℕ × ℕ) :=
  [(19, 4), (19, 5), (19, 6), (25, 6), (25, 7), (27, 6), (27, 7), (27, 8), (45, 11)]

/-- The odd orders below `251` with `e ∤ 60060` other than the support orders. -/
def censusOrders : List ℕ :=
  (List.range' 9 242).filter fun e => e % 2 == 1 && 60060 % e != 0 && !supportOrders.contains e

/-- The divisors of `e` that can carry a nonzero target. -/
def divisorsOf (e : ℕ) : List ℕ :=
  (List.range' 9 (e - 8)).filter fun d => e % d == 0 && 60060 % d != 0

/-- Whether `h` copies of rank `j` reach every quotient rank. -/
def repTest (e j h : ℕ) (ds : List ℕ) : Bool :=
  ds.all fun d => decide (rankAt e d ≤ h * (j * d / e))

/-- The least number of copies of rank `j` that reach every quotient rank, at most `23`, or `0`. -/
def repsUsing (e j : ℕ) (ds : List ℕ) : ℕ :=
  ((List.range' 1 23).find? fun h => repTest e j h ds).getD 0

/-- `repsUsing` with the divisors of `e`. -/
def reps (e j : ℕ) : ℕ := repsUsing e j (divisorsOf e)

/-- The width `c - max(a₀, ℓ/h)` of a rank with `h` copies, and `c - a₀` at `h = 0`. -/
def widthU (h : ℕ) : ℕ := if h = 0 then cutU - minU else cutU - max minU (budU / h)

/-- The running sums of a list of widths, from `a`. -/
def accumulate (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | w :: ws => a :: accumulate (a + w) ws

/-- The zero label's width and the running sums of the rank widths. -/
def widthScan (e : ℕ) : List ℕ :=
  let ds := divisorsOf e
  accumulate (widthU 0) ((List.range' 1 ((e - 1) / 2)).map fun j => widthU (repsUsing e j ds))

/-- The bound at `m` occupied labels: the first `min(m, (e - 1)/2 - m)` ranks by their repeated
floors and the others paired. -/
def cardinalityOK (e m : ℕ) : Bool :=
  let r := min m ((e - 1) / 2 - m)
  decide ((widthScan e).getD r 0 + (m - r) * widthU 2 ≤ e * capU)

/-- Every cardinality of an order, other than the mixed cases. -/
def orderOK (e : ℕ) : Bool :=
  let scan := widthScan e
  (List.range ((e - 1) / 2 + 1)).all fun m =>
    mixedCases.contains (e, m) ||
      let r := min m ((e - 1) / 2 - m)
      decide (scan.getD r 0 + (m - r) * widthU 2 ≤ e * capU)

/-! ## The supports -/

/-- Whether the residue `x` complements the target into the tail support `T`. -/
def tailHit (e b : ℕ) (T : List ℕ) (x : ℕ) : Bool :=
  T.any fun t => (x + t) % e == b

/-- The least number of copies of `r` that reach the tail, or `0`. -/
def tailMult (e b : ℕ) (T : List ℕ) (r : ℕ) : ℕ :=
  ((List.range' 1 e).find? fun h => tailHit e b T (h * r)).getD 0

/-- The least `h ≥ 4` with `h r = b`, or `0`. -/
def pureMult (e b r : ℕ) : ℕ :=
  ((List.range' 4 (e - 3)).find? fun h => (h * r) % e == b).getD 0

/-- The floor of the first height of `r`: `a₀`, or `ℓ/k` for `k` copies that reach the tail. -/
def floorU (e b : ℕ) (T : List ℕ) (r : ℕ) : ℕ :=
  max minU (budU / tailMult e b T r)

/-- The width `2c - ℓ` of a label that pairs into the tail. -/
def pairU : ℕ := 2 * cutU - budU

/-- The symmetric width `max(c - 1/h, 1/h - floor)` about a pure hit `h r = b`. -/
def pureWidth (e b r fl : ℕ) : ℕ :=
  let h := pureMult e b r
  if h = 0 then cutU - fl else max (cutU - unitW / h) (unitW / h - fl)

/-- The width of an occupied label. -/
def labelWidth (e b : ℕ) (T E : List ℕ) (r : ℕ) : ℕ :=
  let fl := floorU e b T r
  let w := min (cutU - fl) (pureWidth e b r fl)
  if E.any (fun s => tailHit e b T (r + s)) then min w pairU else w

/-- The nonzero labels outside the reflection of the tail. -/
def allowed (e b : ℕ) (T : List ℕ) : List ℕ :=
  (List.range' 1 (e - 1)).filter fun r => !tailHit e b T r

/-- A tail support: it contains `0`, has `(e - 1)/2` labels and misses the target doubled. -/
def tailValid (e b : ℕ) (T : List ℕ) : Bool :=
  T.contains 0 && 2 * T.length + 1 == e && T.all fun r => !tailHit e b T r

/-- The zero label's width and the widths of the occupied labels. -/
def widthTotal (e b : ℕ) (T E : List ℕ) : ℕ :=
  (cutU - minU) + (E.map (labelWidth e b T E)).sum

/-- A repair `(r, s)` of the occupied labels `E`: for `s = 0`, the label `r` with `3 r = b` and
floor above `(1 - c)/3`, charged with the zero label at `c - a₀ + a₀/3`; otherwise the pair
`r ≠ s` whose word reaches the tail, at `2c - ℓ`. The other labels keep their widths. -/
def repairOK (e b : ℕ) (T E : List ℕ) (r s : ℕ) : Bool :=
  if s = 0 then
    E.contains r && (3 * r) % e == b && decide (unitW < 3 * floorU e b T r + cutU) &&
      decide ((cutU - minU) + minU / 3 +
        ((E.filter fun x => x != r).map (labelWidth e b T E)).sum ≤ e * capU)
  else
    E.contains r && E.contains s && r != s && tailHit e b T (r + s) &&
      decide ((cutU - minU) + pairU +
        ((E.filter fun x => x != r && x != s).map (labelWidth e b T E)).sum ≤ e * capU)

/-- The width sum when every pending label is priced against the labels already chosen. -/
def optimisticWidth (e b : ℕ) (T chosen pending : List ℕ) : ℕ :=
  widthTotal e b T chosen + (pending.map (labelWidth e b T chosen)).sum

/-- Check every continuation of the chosen labels, stopping once the optimistic width fits;
a leaf that does not fit needs a listed repair. -/
def continuations (e b : ℕ) (T : List ℕ) (repairs : List (List ℕ × List ℕ × ℕ × ℕ)) :
    List ℕ → List ℕ → Bool
  | chosen, [] => decide (widthTotal e b T chosen ≤ e * capU) ||
      repairs.any fun q => q.1 == T && q.2.1 == chosen && repairOK e b T chosen q.2.2.1 q.2.2.2
  | chosen, r :: rs =>
    if decide (optimisticWidth e b T chosen (r :: rs) ≤ e * capU) then true
    else continuations e b T repairs chosen rs && continuations e b T repairs (chosen ++ [r]) rs

/-- The tails of `(e - 1)/2` labels containing `0`. -/
def tailCandidates (e : ℕ) : List (List ℕ) :=
  (List.sublistsLen ((e - 3) / 2) (List.range' 1 (e - 1))).map (0 :: ·)

/-- Every tail support at the target `b` and every set of occupied labels. -/
def targetOK (e b : ℕ) (repairs : List (List ℕ × List ℕ × ℕ × ℕ)) : Bool :=
  ((tailCandidates e).filter (tailValid e b)).all fun T =>
    continuations e b T repairs [] (allowed e b T)

end Erdos361.Certificates.Row3Doubled
