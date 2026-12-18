module

public import Erdos361.UpperBound.Rows.T3.PairRows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Certificates.T3PairRanks.Cover
import Erdos361.Certificates.T3Pairs.Cover
import Erdos361.Certificates.T3QuarterRanks.Cover
import Erdos361.Certificates.T3Receivers.Cover
import Erdos361.Certificates.T3UpperRanks.Cover
import Erdos361.UpperBound.Rows.T1.RankProfile
import Erdos361.UpperBound.Rows.T3.EqualSlots
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The moving half-pair bound at class 30

Consider multiples of 30 with cutoff `s ∈ [2/5, 11/24]` and excess `P(s) > (3s - 1/2)/7`. A
pair of cutoffs `u ≤ v` within the double budget, with tail height `u + v - 3Y/2 ≤ 9/20` and
zero tail `2u - Y ≤ s` when `u < v`, has `Z_Y(u) + Z_Y(v) ≤ Y/2`. An excess gives the rows of
`pairExcess_rows` at an odd order `e ∤ 30`. At `e = 7` and `e = 9` with the zero tail a unit
of `ZMod e` normalizes the target, and the pairs certificate bounds the label masses. Without
the zero tail the slots are equal, so `e ≡ 3 (mod 4)` excludes order nine and
`equalSlotSeven_le` bounds order seven. At `e ≥ 11` the sorted label minima satisfy the rank
costs with budget `11/20` (`T1.saturated_rank_profile_of_tail`), and the rank certificate
bounds them. Either way `P(s) ≤ (3s - 1/2)/7`.

`quarterPairCap_le` is the half-pair bound of row 18: on multiples of
210 with `s ∈ [2/5, 5/12]` and `P(s) > s/4`, the tail gate is `u + v - 3Y/2 ≤ s`. The half-word
contains zero, so the zero label has its tail from `s` and no zero gate is needed. Order 7
divides 210, order 9 takes the quarter test of the pairs certificate, and orders `e ≥ 11` take
the class-210 rank certificate with budget `1 - s`.

`quarterPairCap_upper` extends it to `s ∈ [2/5, 4/9]`. There the rank
certificate fails at orders 11 and 13, which take the receiver certificate after a unit carries
the target to `e - 1`, and orders `e ≥ 15` take the upper rank certificate. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T3

open Shared

/-- A unit of `ZMod e` carries the rows of a half pair at the target `b` to the rows at the
target `u b`, with the sets and the words multiplied by `u` and the masses read through the
inverse `u'`. -/
private theorem rows_unit {e : ℕ} {b u u' : ZMod e} {C L : Finset (ZMod e)} {μ : ZMod e → ℝ}
    {s : ℝ} (huu : u * u' = 1) (hmiss : b ∉ C + C) (hLb : ∀ c ∈ C, b - c ∉ L)
    (hL0 : (0 : ZMod e) ∉ L)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ L) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ L) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    Disjoint (C.image (u * ·)) ((C.image (u * ·)).image fun c => u * b - c) ∧
      Disjoint (L.image (u * ·)) ((C.image (u * ·)).image fun c => u * b - c) ∧
      (0 : ZMod e) ∉ L.image (u * ·) ∧
      (∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ L.image (u * ·)) →
        u * b - ∑ i, w i ∈ C.image (u * ·) → ∑ i, μ (u' * w i) ≤ k * s - 11 / 20) ∧
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ L.image (u * ·)) →
        ∑ i, w i = u * b → μ (u' * 0) + ∑ i, μ (u' * w i) ≤ s + max 0 (k * s - 1)) := by
  have hu'u : u' * u = 1 := by rw [mul_comm]; exact huu
  have hcancel (x : ZMod e) : u' * (u * x) = x := by rw [← mul_assoc, hu'u, one_mul]
  have hpre {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ∈ L.image (u * ·)) (i : Fin k) :
      u' * w i ∈ L := by
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp (hw i)
    rw [← hpw, hcancel]
    exact hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hy'
    refine hmiss (Finset.mem_add.mpr ⟨c₁, hc₁, c₂, hc₂, ?_⟩)
    have := congrArg (u' * ·) hxy
    simp only [mul_sub, hcancel] at this
    rw [← this]
    ring
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy'
    apply hLb c hc
    have := congrArg (u' * ·) hxy
    simp only [mul_sub, hcancel] at this
    rw [this]
    exact hp
  · intro h0
    obtain ⟨p, hp, hp0⟩ := Finset.mem_image.mp h0
    have := congrArg (u' * ·) hp0
    simp only [hcancel, mul_zero] at this
    exact hL0 (this ▸ hp)
  · intro k w hk hk7 hw hwC
    refine hii k (fun i => u' * w i) hk hk7 (hpre w hw) ?_
    obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hwC
    have := congrArg (u' * ·) hcw
    simp only [mul_sub, hcancel, Finset.mul_sum] at this
    rw [← this]
    exact hc
  · intro k w hk hk7 hw hwb
    rw [mul_zero]
    refine hiii k (fun i => u' * w i) hk hk7 (hpre w hw) ?_
    rw [← Finset.mul_sum, hwb, hcancel]

/-- Every nonzero label of `ZMod 7` is carried to `6` by a unit. -/
private theorem units_seven : ∀ b : ZMod 7, b ≠ 0 → ∃ u u' : ZMod 7, u * u' = 1 ∧ u * b = 6 := by
  decide +kernel

/-- Every nonzero multiple of `3` in `ZMod 9` is carried to `3` by a unit. -/
private theorem units_nine :
    ∀ x : ZMod 9, 3 * x ≠ 0 → ∃ u u' : ZMod 9, u * u' = 1 ∧ u * (3 * x) = 3 := by
  decide +kernel

/-- A unit of `ZMod e` carries the unbounded rows of a half pair at the target `b` to those at
the target `u b`, as `rows_unit` does for the rows of bounded length. -/
private theorem rows_unit_tail {e : ℕ} {b u u' : ZMod e} {C L : Finset (ZMod e)}
    {μ : ZMod e → ℝ} {s : ℝ} (huu : u * u' = 1) (hmiss : b ∉ C + C) (hLb : ∀ c ∈ C, b - c ∉ L)
    (hL0 : (0 : ZMod e) ∉ L)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ L) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ L) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    Disjoint (C.image (u * ·)) ((C.image (u * ·)).image fun c => u * b - c) ∧
      Disjoint (L.image (u * ·)) ((C.image (u * ·)).image fun c => u * b - c) ∧
      (0 : ZMod e) ∉ L.image (u * ·) ∧
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ L.image (u * ·)) →
        u * b - ∑ i, w i ∈ C.image (u * ·) → ∑ i, μ (u' * w i) ≤ k * s - 1 + s) ∧
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ L.image (u * ·)) →
        ∑ i, w i = u * b → μ (u' * 0) + ∑ i, μ (u' * w i) ≤ s + max 0 (k * s - 1)) := by
  have hu'u : u' * u = 1 := by rw [mul_comm]; exact huu
  have hcancel (x : ZMod e) : u' * (u * x) = x := by rw [← mul_assoc, hu'u, one_mul]
  have hpre {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ∈ L.image (u * ·)) (i : Fin k) :
      u' * w i ∈ L := by
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp (hw i)
    rw [← hpw, hcancel]
    exact hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hy'
    refine hmiss (Finset.mem_add.mpr ⟨c₁, hc₁, c₂, hc₂, ?_⟩)
    have := congrArg (u' * ·) hxy
    simp only [mul_sub, hcancel] at this
    rw [← this]
    ring
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy'
    apply hLb c hc
    have := congrArg (u' * ·) hxy
    simp only [mul_sub, hcancel] at this
    rw [this]
    exact hp
  · intro h0
    obtain ⟨p, hp, hp0⟩ := Finset.mem_image.mp h0
    have := congrArg (u' * ·) hp0
    simp only [hcancel, mul_zero] at this
    exact hL0 (this ▸ hp)
  · intro k w hk hw hwC
    refine hii k (fun i => u' * w i) hk (hpre w hw) ?_
    obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hwC
    have := congrArg (u' * ·) hcw
    simp only [mul_sub, hcancel, Finset.mul_sum] at this
    rw [← this]
    exact hc
  · intro k w hk hw hwb
    rw [mul_zero]
    refine hiii k (fun i => u' * w i) hk (hpre w hw) ?_
    rw [← Finset.mul_sum, hwb, hcancel]

/-- Every nonzero label of `ZMod 11` is carried to `10` by a unit. -/
private theorem units_eleven :
    ∀ b : ZMod 11, b ≠ 0 → ∃ u u' : ZMod 11, u * u' = 1 ∧ u * b = 10 := by
  decide +kernel

/-- Every nonzero label of `ZMod 13` is carried to `12` by a unit. -/
private theorem units_thirteen :
    ∀ b : ZMod 13, b ≠ 0 → ∃ u u' : ZMod 13, u * u' = 1 ∧ u * b = 12 := by
  decide +kernel

/-- At a receiver order `e`, a unit carrying the target `b` to `bn` reduces the half-pair rows to
the receiver certificate `hcert` at the target `bn`, which bounds the label masses by `e s/4`. -/
private theorem receiver_le {e : ℕ} [NeZero e] {b bn : ZMod e} {C L : Finset (ZMod e)}
    {μ : ZMod e → ℝ} {s : ℝ}
    (hcert : ∀ {C Q : Finset (ZMod e)} {μ : ZMod e → ℝ}, (0 : ZMod e) ∈ C →
      2 * C.card + 1 = e → Disjoint C (C.image fun c => bn - c) →
      Disjoint Q (C.image fun c => bn - c) → (0 : ZMod e) ∉ Q → (∀ r, 0 ≤ μ r) →
      (∀ r ∈ insert 0 Q, μ r ≤ s) →
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
        bn - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s) →
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
        ∑ i, w i = bn → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) →
      (μ 0 + ∑ r ∈ Q, μ r) / e ≤ s / 4)
    (hunit : ∃ u u' : ZMod e, u * u' = 1 ∧ u * b = bn) (h0C : (0 : ZMod e) ∈ C)
    (hCcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C) (hLb : ∀ c ∈ C, b - c ∉ L)
    (hL0 : (0 : ZMod e) ∉ L) (hμ0 : ∀ r, 0 ≤ μ r) (hpack : ∀ r, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ L) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ L) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ L, μ r) / e ≤ s / 4 := by
  obtain ⟨u, u', huu, hub⟩ := hunit
  obtain ⟨hC', hQ', h0Q', hii', hiii'⟩ := rows_unit_tail (μ := μ) (s := s) huu hmiss hLb hL0
    hii hiii
  rw [hub] at hC' hQ' hii' hiii'
  have hcancel (x : ZMod e) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hinj : Function.Injective (fun x : ZMod e => u * x) := fun x x' h => by
    rw [← hcancel x, ← hcancel x']
    exact congrArg (u' * ·) h
  have hbound := hcert (C := C.image (u * ·)) (Q := L.image (u * ·))
    (μ := fun x => μ (u' * x)) (Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩)
    (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard) hC' hQ' h0Q'
    (fun _ => hμ0 _) (fun x _ => hpack _) hii' hiii'
  rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hbound
  simpa only [hcancel] using hbound

/-- **The moving half-pair bound at class 30**. On multiples of 30 with
`s ∈ [2/5, 11/24]` and `P(s) > (3s - 1/2)/7`, every actual period of scale `Y` and cutoffs
`0 ≤ u ≤ v` with `2(u + v) ≤ 1 + Y`, `u + v - 3Y/2 ≤ 9/20`, and `2u - Y ≤ s` when `u < v`, have
`Z_Y(u) + Z_Y(v) ≤ Y/2`. No spacing between `u` and `v` is assumed, and equal slots need no
zero gate. -/
theorem pairCap_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} {Y s u v : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (hR : (3 * s - 1 / 2) / 7 < P s)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y)
    (htail : u + v - 3 * Y / 2 ≤ 9 / 20) (hzero : u < v → 2 * u - Y ≤ s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  classical
  by_contra! hgt
  have ha0 : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun n => by positivity)
  have has : a ≤ s := by
    by_contra! h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h.le
    linarith
  obtain ⟨e, heZ, b, C, θ, μ, heodd, hmod, he30, hb0, hb, h0C, hCcard, hmiss, hθ, htailC, hμ, hμ0,
      hPs, hempty, hpack, hii, hiii, hiiiC, -⟩ :=
    pairExcess_rows hP h30 (by norm_num) hy hu huv hbud htail (by norm_num) (by linarith)
      (by linarith) (by linarith) has hgt
  have he0 : (0 : ℝ) < e := by exact_mod_cast heodd.pos
  -- The nonzero labels of positive mass.
  set L := Finset.univ.filter (fun r : ZMod e => r ≠ 0 ∧ 0 < μ r) with hL
  have hmemL {r : ZMod e} : r ∈ L ↔ r ≠ 0 ∧ 0 < μ r := by simp [hL]
  have hsumL : ∑ r, μ r = μ 0 + ∑ r ∈ L, μ r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    congr 1
    refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr ⟨(hmemL.mp hr).1,
      Finset.mem_univ _⟩) fun r hr hrL => ?_).symm
    have hr0 := (Finset.mem_erase.mp hr).1
    have : ¬ 0 < μ r := fun h => hrL (hmemL.mpr ⟨hr0, h⟩)
    linarith [hμ0 r]
  have hLb (c : ZMod e) (hc : c ∈ C) : b - c ∉ L := fun h => by
    have := (hmemL.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  have hL0 : (0 : ZMod e) ∉ L := fun h => (hmemL.mp h).1 rfl
  -- The rows over `L`, at the tail height `9/20` and with the zero tail through `s`.
  have hiiL (k : ℕ) (w : Fin k → ZMod e) (hk : 2 ≤ k) (_ : k ≤ 7) (hw : ∀ i, w i ∈ L)
      (hwC : b - ∑ i, w i ∈ C) : ∑ i, μ (w i) ≤ k * s - 11 / 20 := by
    have := hii k w (by omega) (fun i => hmemL.mp (hw i)) hwC
    linarith
  have hiiiL (hz : 2 * u - Y ≤ s) (k : ℕ) (w : Fin k → ZMod e) (hk : 1 ≤ k) (_ : k ≤ 7)
      (hw : ∀ i, w i ∈ L) (hwb : ∑ i, w i = b) : μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) := by
    have := hiii k w hk (fun i => hmemL.mp (hw i)) hwb
    rw [max_eq_left (show 2 * u - Y - s ≤ 0 by linarith), add_zero] at this
    exact this
  have hPL : P s * e = μ 0 + ∑ r ∈ L, μ r := hPs.trans hsumL
  -- The orders that do not divide `30`.
  have he : e = 7 ∨ e = 9 ∨ 11 ≤ e := by
    have hodd := heodd
    by_contra! h
    obtain ⟨h7, h9, h11⟩ := h
    obtain ⟨k, rfl⟩ := hodd
    have : k ≤ 4 := by omega
    interval_cases k <;> simp_all
  rcases he with rfl | rfl | he11
  · -- Order seven: beyond the zero gate the slots are equal (`equalSlotSeven_le`).
    by_cases hz : s < 2 * u - Y
    · have huv' : u = v := le_antisymm huv (not_lt.mp fun h => (not_le.mpr hz) (hzero h))
      obtain ⟨-, A, hA0, hCA, hA⟩ := hmod huv'
      have := equalSlotSeven_le hP rfl hlo hhi hb0 hb hA0 hCA hA hmiss hθ htailC hμ hμ0 hPs
        hempty hpack hii hiiiC
      linarith
    replace hz : 2 * u - Y ≤ s := not_lt.mp hz
    -- Otherwise a unit carries the target to `6`.
    obtain ⟨u₇, u₇', huu, hub⟩ := units_seven b hb0
    obtain ⟨hC', hQ', h0Q', hii', hiii'⟩ := rows_unit (μ := μ) (s := s) huu hmiss hLb hL0 hiiL
      (hiiiL hz)
    rw [hub] at hC' hQ' hii' hiii'
    have hcancel (x : ZMod 7) : u₇' * (u₇ * x) = x := by
      rw [← mul_assoc, mul_comm u₇' u₇, huu, one_mul]
    have hinj : Function.Injective (fun x : ZMod 7 => u₇ * x) := fun x x' h => by
      rw [← hcancel x, ← hcancel x']
      exact congrArg (u₇' * ·) h
    have hcert := Certificates.T3Pairs.order7_bound (C := C.image (u₇ * ·))
      (Q := L.image (u₇ * ·)) (μ := fun x => μ (u₇' * x)) hlo hhi
      (Finset.mem_image.mpr ⟨0, h0C, mul_zero u₇⟩)
      (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard) hC' hQ' h0Q'
      (fun _ => hμ0 _)
      (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [mul_zero]
          linarith [hpack 0]
        · linarith [hpack (u₇' * x)]) hii' hiii'
    rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hcert
    simp only [hcancel] at hcert
    have : P s ≤ (3 * s - 1 / 2) / 7 := by
      rw [← hPL] at hcert
      have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
      rw [h7] at hcert
      linarith
    linarith
  · -- Order nine: equal slots have order `3 mod 4`, so the zero gate holds.
    by_cases hz : s < 2 * u - Y
    · have huv' : u = v := le_antisymm huv (not_lt.mp fun h => (not_le.mpr hz) (hzero h))
      exact absurd (hmod huv').1 (by norm_num)
    replace hz : 2 * u - Y ≤ s := not_lt.mp hz
    -- The target is a nonzero multiple of `3`, carried to `3` by a unit.
    obtain ⟨x, hx⟩ : ∃ x : ZMod 9, b = 3 * x := by
      obtain ⟨n, hn, hbn⟩ := (h30.and hb).exists
      obtain ⟨m, rfl⟩ : 3 ∣ n := (by norm_num : 3 ∣ 30).trans hn
      exact ⟨m, by rw [← hbn]; push_cast; ring⟩
    obtain ⟨u₉, u₉', huu, hub⟩ := units_nine x (hx ▸ hb0)
    rw [← hx] at hub
    obtain ⟨hC', hQ', h0Q', hii', hiii'⟩ := rows_unit (μ := μ) (s := s) huu hmiss hLb hL0 hiiL
      (hiiiL hz)
    rw [hub] at hC' hQ' hii' hiii'
    have hcancel (x : ZMod 9) : u₉' * (u₉ * x) = x := by
      rw [← mul_assoc, mul_comm u₉' u₉, huu, one_mul]
    have hinj : Function.Injective (fun x : ZMod 9 => u₉ * x) := fun x x' h => by
      rw [← hcancel x, ← hcancel x']
      exact congrArg (u₉' * ·) h
    have hcert := Certificates.T3Pairs.order9_bound (C := C.image (u₉ * ·))
      (Q := L.image (u₉ * ·)) (μ := fun x => μ (u₉' * x)) hlo hhi
      (Finset.mem_image.mpr ⟨0, h0C, mul_zero u₉⟩)
      (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard) hC' hQ' h0Q'
      (fun _ => hμ0 _)
      (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [mul_zero]
          linarith [hpack 0]
        · linarith [hpack (u₉' * x)]) hii' hiii'
    rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hcert
    simp only [hcancel] at hcert
    have : P s ≤ (3 * s - 1 / 2) / 7 := by
      rw [← hPL] at hcert
      have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
      rw [h9] at hcert
      linarith
    linarith
  · -- Orders from eleven: the rank costs of the sorted label minima.
    have hlabels (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 - 11 / 20) := by
      have hH : Tendsto (fun n : ℕ => ((9 / 20 : ℝ) * n + θ n) / n) U (𝓝 (9 / 20)) := by
        have hone : Tendsto (fun n : ℕ => ((9 / 20 : ℝ) * n) / n) U (𝓝 (9 / 20)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
          have : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
          field_simp
        simpa [add_div] using hone.add hθ
      rw [show (1 : ℝ) - 11 / 20 = 9 / 20 by norm_num]
      exact T1.labelTail_of_scaled_threshold hP.le_atTop hH
        (htailC.mono fun _ h z hz hcut => h z (hz ▸ hr) hcut)
    obtain ⟨m, z, hm, hcount, hcost⟩ := T1.saturated_rank_profile_of_tail (D := 30) (c := s)
      (ℓ := 11 / 20) hP h30 ha0 has (by linarith) (by linarith) (by norm_num) hb C h0C hCcard
      hmiss hlabels
    have hodd : e % 2 = 1 := Nat.odd_iff.mp heodd
    have hbound := Certificates.T3PairRanks.pairCap_rank_bound he11 hodd he30 hm hlo hhi le_rfl
      hcost
    have : (e : ℝ) * P s ≤ e * ((3 * s - 1 / 2) / 7) := by nlinarith
    have := le_of_mul_le_mul_left this he0
    linarith

/-- **The moving half-pair bound for row 14**: `MovingPairCap` at class 30 on `[2/5, 11/24]` with
`R(s) = (3s - 1/2)/7`. The gate `2u ≤ s + 2Y` on equal slots is not needed. -/
theorem movingPairCap_thirty :
    MovingPairCap 30 (2 / 5) (11 / 24) (fun s => (3 * s - 1 / 2) / 7) :=
  fun _ _ _ _ _ _ _ _ _ hP h30 hlo hhi hR hy hu huv _ hbud htail hzero _ =>
    pairCap_le hP h30 hlo hhi hR hy hu huv hbud htail hzero

/-- **The half-pair bound of row 18**. On multiples of 210 with
`s ∈ [2/5, 5/12]` and `P(s) > s/4`, every actual period of scale `Y` and cutoffs `0 ≤ u ≤ v` with
`2(u + v) ≤ 1 + Y` and `u + v - 3Y/2 ≤ s` have `Z_Y(u) + Z_Y(v) ≤ Y/2`. No spacing between `u`
and `v` is assumed, and equal slots are allowed. -/
theorem quarterPairCap_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} {Y s u v : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 5 / 12) (hR : s / 4 < P s) (hy : IsActualPeriod U S y Y)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) (htail : u + v - 3 * Y / 2 ≤ s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  classical
  by_contra! hgt
  have ha0 : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun n => by positivity)
  have has : a ≤ s := by
    by_contra! h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h.le
    linarith
  obtain ⟨e, heZ, b, C, θ, μ, heodd, -, he210, hb0, hb, h0C, hCcard, hmiss, hθ, htailC, hμ, hμ0,
      hPs, hempty, hpack, hii, -, hiiiC, -⟩ :=
    pairExcess_rows (c₀ := s) hP h210 (by norm_num) hy hu huv hbud htail (by linarith)
      (by linarith) (by linarith) (by linarith) has hgt
  have he0 : (0 : ℝ) < e := by exact_mod_cast heodd.pos
  -- The nonzero labels of positive mass.
  set L := Finset.univ.filter (fun r : ZMod e => r ≠ 0 ∧ 0 < μ r) with hL
  have hmemL {r : ZMod e} : r ∈ L ↔ r ≠ 0 ∧ 0 < μ r := by simp [hL]
  have hsumL : ∑ r, μ r = μ 0 + ∑ r ∈ L, μ r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    congr 1
    refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr ⟨(hmemL.mp hr).1,
      Finset.mem_univ _⟩) fun r hr hrL => ?_).symm
    have hr0 := (Finset.mem_erase.mp hr).1
    have : ¬ 0 < μ r := fun h => hrL (hmemL.mpr ⟨hr0, h⟩)
    linarith [hμ0 r]
  have hLb (c : ZMod e) (hc : c ∈ C) : b - c ∉ L := fun h => by
    have := (hmemL.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  have hL0 : (0 : ZMod e) ∉ L := fun h => (hmemL.mp h).1 rfl
  -- The rows over `L`: tails from `s ≤ 9/20`, and the zero label's tail from `s`.
  have hiiL (k : ℕ) (w : Fin k → ZMod e) (hk : 2 ≤ k) (_ : k ≤ 7) (hw : ∀ i, w i ∈ L)
      (hwC : b - ∑ i, w i ∈ C) : ∑ i, μ (w i) ≤ k * s - 11 / 20 := by
    have := hii k w (by omega) (fun i => hmemL.mp (hw i)) hwC
    linarith
  have hiiiL (k : ℕ) (w : Fin k → ZMod e) (hk : 1 ≤ k) (_ : k ≤ 7) (hw : ∀ i, w i ∈ L)
      (hwb : ∑ i, w i = b) : μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) := by
    have := hiiiC k w hk (fun i => hmemL.mp (hw i)) hwb
    rw [sub_self, max_self, add_zero] at this
    exact this
  have hPL : P s * e = μ 0 + ∑ r ∈ L, μ r := hPs.trans hsumL
  -- The odd orders that do not divide `210`.
  have he : e = 9 ∨ 11 ≤ e := by
    have hodd := heodd
    by_contra! h
    obtain ⟨h9, h11⟩ := h
    obtain ⟨k, rfl⟩ := hodd
    have : k ≤ 4 := by omega
    interval_cases k <;> simp_all
  rcases he with rfl | he11
  · -- Order nine: the target is a nonzero multiple of `3`, carried to `3` by a unit.
    obtain ⟨x, hx⟩ : ∃ x : ZMod 9, b = 3 * x := by
      obtain ⟨n, hn, hbn⟩ := (h210.and hb).exists
      obtain ⟨m, rfl⟩ : 3 ∣ n := (by norm_num : 3 ∣ 210).trans hn
      exact ⟨m, by rw [← hbn]; push_cast; ring⟩
    obtain ⟨u₉, u₉', huu, hub⟩ := units_nine x (hx ▸ hb0)
    rw [← hx] at hub
    obtain ⟨hC', hQ', h0Q', hii', hiii'⟩ := rows_unit (μ := μ) (s := s) huu hmiss hLb hL0 hiiL
      hiiiL
    rw [hub] at hC' hQ' hii' hiii'
    have hcancel (x : ZMod 9) : u₉' * (u₉ * x) = x := by
      rw [← mul_assoc, mul_comm u₉' u₉, huu, one_mul]
    have hinj : Function.Injective (fun x : ZMod 9 => u₉ * x) := fun x x' h => by
      rw [← hcancel x, ← hcancel x']
      exact congrArg (u₉' * ·) h
    have hcert := Certificates.T3Pairs.order9_quarter_bound (C := C.image (u₉ * ·))
      (Q := L.image (u₉ * ·)) (μ := fun x => μ (u₉' * x)) hlo (by linarith)
      (Finset.mem_image.mpr ⟨0, h0C, mul_zero u₉⟩)
      (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard) hC' hQ' h0Q'
      (fun _ => hμ0 _)
      (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [mul_zero]
          linarith [hpack 0]
        · linarith [hpack (u₉' * x)]) hii' hiii'
    rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hcert
    simp only [hcancel] at hcert
    have : P s ≤ s / 4 := by
      rw [← hPL] at hcert
      have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
      rw [h9] at hcert
      linarith
    linarith
  · -- Orders from eleven: the rank costs of the sorted label minima, with budget `1 - s`.
    have hlabels (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 - (1 - s)) := by
      have hH : Tendsto (fun n : ℕ => (s * n + θ n) / n) U (𝓝 s) := by
        have hone : Tendsto (fun n : ℕ => (s * n) / n) U (𝓝 s) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
          have : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
          field_simp
        simpa [add_div] using hone.add hθ
      rw [sub_sub_cancel]
      exact T1.labelTail_of_scaled_threshold hP.le_atTop hH
        (htailC.mono fun _ h z hz hcut => h z (hz ▸ hr) hcut)
    obtain ⟨m, z, hm, hcount, hcost⟩ := T1.saturated_rank_profile_of_tail (D := 210) (c := s)
      (ℓ := 1 - s) hP h210 ha0 has (by linarith) (by linarith) (by linarith) hb C h0C hCcard
      hmiss hlabels
    have hodd : e % 2 = 1 := Nat.odd_iff.mp heodd
    have hbound := Certificates.T3QuarterRanks.quarter_rank_bound he11 hodd he210 hm hlo hhi
      le_rfl hcost
    have : (e : ℝ) * P s ≤ e * (s / 4) := by nlinarith
    have := le_of_mul_le_mul_left this he0
    linarith

/-- **The half-pair bound of row 18 through `4/9`**. On multiples
of 210 with `s ∈ [2/5, 4/9]` and `P(s) > s/4`, every actual period of scale `Y` and cutoffs
`0 ≤ u ≤ v` with `2(u + v) ≤ 1 + Y` and `u + v - 3Y/2 ≤ s` have `Z_Y(u) + Z_Y(v) ≤ Y/2`. No
spacing between `u` and `v` is assumed, and equal slots are allowed. -/
theorem quarterPairCap_upper {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} {Y s u v : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 4 / 9) (hR : s / 4 < P s) (hy : IsActualPeriod U S y Y)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) (htail : u + v - 3 * Y / 2 ≤ s) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  classical
  by_contra! hgt
  have ha0 : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun n => by positivity)
  have has : a ≤ s := by
    by_contra! h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h.le
    linarith
  obtain ⟨e, heZ, b, C, θ, μ, heodd, -, he210, hb0, hb, h0C, hCcard, hmiss, hθ, htailC, hμ, hμ0,
      hPs, hempty, hpack, hii, -, hiiiC, -⟩ :=
    pairExcess_rows (c₀ := s) hP h210 (by norm_num) hy hu huv hbud htail (by linarith)
      (by linarith) (by linarith) (by linarith) has hgt
  have he0 : (0 : ℝ) < e := by exact_mod_cast heodd.pos
  -- The nonzero labels of positive mass.
  set L := Finset.univ.filter (fun r : ZMod e => r ≠ 0 ∧ 0 < μ r) with hL
  have hmemL {r : ZMod e} : r ∈ L ↔ r ≠ 0 ∧ 0 < μ r := by simp [hL]
  have hsumL : ∑ r, μ r = μ 0 + ∑ r ∈ L, μ r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    congr 1
    refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr ⟨(hmemL.mp hr).1,
      Finset.mem_univ _⟩) fun r hr hrL => ?_).symm
    have hr0 := (Finset.mem_erase.mp hr).1
    have : ¬ 0 < μ r := fun h => hrL (hmemL.mpr ⟨hr0, h⟩)
    linarith [hμ0 r]
  have hLb (c : ZMod e) (hc : c ∈ C) : b - c ∉ L := fun h => by
    have := (hmemL.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  have hL0 : (0 : ZMod e) ∉ L := fun h => (hmemL.mp h).1 rfl
  -- The rows over `L`: tails from `s`, and the zero label's tail from `s`.
  have hiiL (k : ℕ) (w : Fin k → ZMod e) (hk : 1 ≤ k) (hw : ∀ i, w i ∈ L)
      (hwC : b - ∑ i, w i ∈ C) : ∑ i, μ (w i) ≤ k * s - 1 + s :=
    hii k w hk (fun i => hmemL.mp (hw i)) hwC
  have hiiiL (k : ℕ) (w : Fin k → ZMod e) (hk : 1 ≤ k) (hw : ∀ i, w i ∈ L)
      (hwb : ∑ i, w i = b) : μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) := by
    have := hiiiC k w hk (fun i => hmemL.mp (hw i)) hwb
    rw [sub_self, max_self, add_zero] at this
    exact this
  have hpackL (r : ZMod e) : μ r ≤ s := by linarith [hpack r]
  have hPL : P s * e = μ 0 + ∑ r ∈ L, μ r := hPs.trans hsumL
  -- A bound `e s/4` on the label masses contradicts the excess.
  suffices hbound : (μ 0 + ∑ r ∈ L, μ r) / e ≤ s / 4 by
    rw [← hPL, mul_div_cancel_right₀ _ he0.ne'] at hbound
    linarith
  -- The odd orders that do not divide `210`.
  have he : e = 9 ∨ e = 11 ∨ e = 13 ∨ 15 ≤ e := by
    have hodd := heodd
    by_contra! h
    obtain ⟨h9, h11, h13, h15⟩ := h
    obtain ⟨k, rfl⟩ := hodd
    have : k ≤ 6 := by omega
    interval_cases k <;> simp_all
  rcases he with rfl | rfl | rfl | he15
  · -- Order nine: the target is a nonzero multiple of `3`, carried to `3` by a unit.
    obtain ⟨x, hx⟩ : ∃ x : ZMod 9, b = 3 * x := by
      obtain ⟨n, hn, hbn⟩ := (h210.and hb).exists
      obtain ⟨m, rfl⟩ : 3 ∣ n := (by norm_num : 3 ∣ 210).trans hn
      exact ⟨m, by rw [← hbn]; push_cast; ring⟩
    obtain ⟨u₉, u₉', huu, hub⟩ := units_nine x (hx ▸ hb0)
    rw [← hx] at hub
    -- Tails from `s ≤ 9/20` give the rows at the tail height `9/20`.
    obtain ⟨hC', hQ', h0Q', hii', hiii'⟩ := rows_unit (μ := μ) (s := s) huu hmiss hLb hL0
      (fun k w hk _ hw hwC => by linarith [hiiL k w (by omega) hw hwC])
      (fun k w hk _ hw hwb => hiiiL k w hk hw hwb)
    rw [hub] at hC' hQ' hii' hiii'
    have hcancel (x : ZMod 9) : u₉' * (u₉ * x) = x := by
      rw [← mul_assoc, mul_comm u₉' u₉, huu, one_mul]
    have hinj : Function.Injective (fun x : ZMod 9 => u₉ * x) := fun x x' h => by
      rw [← hcancel x, ← hcancel x']
      exact congrArg (u₉' * ·) h
    have hcert := Certificates.T3Pairs.order9_quarter_bound (C := C.image (u₉ * ·))
      (Q := L.image (u₉ * ·)) (μ := fun x => μ (u₉' * x)) hlo (by linarith)
      (Finset.mem_image.mpr ⟨0, h0C, mul_zero u₉⟩)
      (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard) hC' hQ' h0Q'
      (fun _ => hμ0 _) (fun x _ => hpackL _) hii' hiii'
    rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hcert
    simp only [hcancel] at hcert
    have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
    rw [h9]
    exact hcert
  · -- Order eleven: a unit carries the target to `10`, and the receiver certificate applies.
    exact receiver_le (fun h0 hc hC hQ h0Q hμ hP hii hiii =>
      Certificates.T3Receivers.order11_bound (by linarith) hhi h0 hc hC hQ h0Q hμ hP hii hiii)
      (units_eleven b hb0) h0C hCcard hmiss hLb hL0 hμ0 hpackL hiiL hiiiL
  · -- Order thirteen: a unit carries the target to `12`, and the receiver certificate applies.
    exact receiver_le (fun h0 hc hC hQ h0Q hμ hP hii hiii =>
      Certificates.T3Receivers.order13_bound (by linarith) hhi h0 hc hC hQ h0Q hμ hP hii hiii)
      (units_thirteen b hb0) h0C hCcard hmiss hLb hL0 hμ0 hpackL hiiL hiiiL
  · -- Orders from fifteen: the rank costs of the sorted label minima, with budget `1 - s`.
    have hlabels (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 - (1 - s)) := by
      have hH : Tendsto (fun n : ℕ => (s * n + θ n) / n) U (𝓝 s) := by
        have hone : Tendsto (fun n : ℕ => (s * n) / n) U (𝓝 s) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
          have : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
          field_simp
        simpa [add_div] using hone.add hθ
      rw [sub_sub_cancel]
      exact T1.labelTail_of_scaled_threshold hP.le_atTop hH
        (htailC.mono fun _ h z hz hcut => h z (hz ▸ hr) hcut)
    obtain ⟨m, z, hm, hcount, hcost⟩ := T1.saturated_rank_profile_of_tail (D := 210) (c := s)
      (ℓ := 1 - s) hP h210 ha0 has (by linarith) (by linarith) (by linarith) hb C h0C hCcard
      hmiss hlabels
    have hodd : e % 2 = 1 := Nat.odd_iff.mp heodd
    have hrank := Certificates.T3UpperRanks.upper_rank_bound he15 hodd he210 hm hlo hhi
      le_rfl hcost
    rw [← hPL, mul_div_cancel_right₀ _ he0.ne']
    have : (e : ℝ) * P s ≤ e * (s / 4) := by nlinarith
    exact le_of_mul_le_mul_left this he0

end Erdos361.T3
