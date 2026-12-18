module

public import Erdos361.UpperBound.Rows.Row3.Brackets
public import Erdos361.Certificates.Row3Central.Cover
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 3: the central grid on the bracket `(1, 1, 16)`

On `91/1650 ≤ a ≤ c/5`, `late_bracket` leaves the donor of step `1` and Lev parameter `1` with
`U₁₆ ≤ 1 ≤ L₁₇`. A member `z` of `S_n` with `n - z - j x_n - k y_n` inside the Lev interval of
arity `h` would put `n` in `S_n`, so each Lev exclusion forbids an interval of scales, and so
does each chain of overlapping exclusions. Cut the prefix through `c` into bins of
width `1/4000`. A bin is empty when a multiple of it lies in a forbidden component or when it
lies in the gap above the donor, and two bins are never both occupied when a sum of multiples of
them lies in a component. The certificate `Erdos361.Certificates.Row3Central` covers the scales
by 50 leaves: seven leave no donor top, and in the other 43 the remaining bins form at most `218`
groups of pairwise incompatible bins, so `P(c) ≤ 218/4000 < μ`. With the earlier pieces this
proves range D, `ScaledPrefixBound 60060 c μ (1099/20000) (327/5000)`, in `Row3.Late`. -/

@[expose] public section

open Filter Topology
open Erdos361.Certificates.Row3Central (Leaf Link Range LinksHold InComp RangeHolds Incompatible
  CoverHolds EmptyHolds central_cover)

namespace Erdos361.Row3

open Shared

/-- Eventually no member of `S n` lies in `[u n, v n]`. -/
def Excluded (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (u v : ℝ) : Prop :=
  ∀ᶠ n : ℕ in U, ∀ z ∈ S n, u * n ≤ z → (z : ℝ) ≤ v * n → False

theorem excluded_join {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {u s v : ℝ}
    (h₁ : Excluded U S u s) (h₂ : Excluded U S s v) : Excluded U S u v := by
  filter_upwards [h₁, h₂] with n h₁ h₂ z hz hu hv
  rcases le_total (z : ℝ) (s * n) with h | h
  · exact h₁ z hz hu h
  · exact h₂ z hz h hv

theorem excluded_of_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {u v : ℝ} (h : v < u) : Excluded U S u v := by
  filter_upwards [hU (eventually_gt_atTop 0)] with n hn z _ hu hv
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

theorem excluded_mono {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {u v u' v' : ℝ}
    (h : Excluded U S u v) (hu : u ≤ u') (hv : v' ≤ v) : Excluded U S u' v' := by
  filter_upwards [h] with n h z hz hu' hv'
  exact h z hz ((mul_le_mul_of_nonneg_right hu n.cast_nonneg).trans hu')
    (hv'.trans (mul_le_mul_of_nonneg_right hv n.cast_nonneg))

/-- **A Lev exclusion.** If `n - z - j x_n - k y_n` lies strictly inside the limiting Lev
interval `[L_h, U_h]` of the donor for every `z ∈ [α n, β n]`, no member of `S_n` lies there. -/
theorem excluded_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (hP : StandingProfile U S P a) (D : LateBracket U S P a b Γ) (h j k : ℕ)
    (hh : 2 ≤ h) {α β : ℝ}
    (hα : 1 - (h * a + (h - 2) * (b - a) + 2 * P (67 / 220 - 4 * a)) - j * a - k * b < α)
    (hβ : β < 1 - (h * a + 2 * (b - a) - 2 * P (67 / 220 - 4 * a)) - j * a - k * b) :
    Excluded U S α β := by
  obtain ⟨hL, hU⟩ := D.ends h
  have h₁ := ((tendsto_const_nhds (x := 1 - β)).sub (hP.scale.const_mul (j : ℝ))).sub
    (D.top.const_mul (k : ℝ)) |>.sub hL
  have h₂ := hU.sub (((tendsto_const_nhds (x := 1 - α)).sub (hP.scale.const_mul (j : ℝ))).sub
    (D.top.const_mul (k : ℝ)))
  filter_upwards [h₁.eventually (lt_mem_nhds (show (0 : ℝ) < _ by linarith)),
    h₂.eventually (lt_mem_nhds (show (0 : ℝ) < _ by linarith)), D.lev h hh, D.mem, hP.omits,
    hP.le_atTop (eventually_gt_atTop 0)] with n h₁ h₂ hlev hmem homit hn z hz hαz hzβ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set X := leastPositive (S n)
  set Y := lateDonorTop (S n) a n
  -- Clear the denominators.
  have e₁ : ((h * X + Γ n : ℕ) : ℝ) < n - β * n - j * X - k * Y := by
    have hc : (1 - β - j * ((X : ℝ) / n) - k * ((Y : ℝ) / n) - ((h * X + Γ n : ℕ) : ℝ) / n) * n =
        n - β * n - j * X - k * Y - ((h * X + Γ n : ℕ) : ℝ) := by
      field_simp
    nlinarith [mul_pos h₁ hn']
  have e₂ : (n : ℝ) - α * n - j * X - k * Y < ((h * Y : ℕ) : ℝ) - Γ n := by
    have hc : (((h * Y : ℕ) : ℝ) / n - (Γ n : ℝ) / n - (1 - α - j * ((X : ℝ) / n) -
        k * ((Y : ℝ) / n))) * n = ((h * Y : ℕ) : ℝ) - Γ n - (n - α * n - j * X - k * Y) := by
      field_simp
    nlinarith [mul_pos h₂ hn']
  -- The complement `w = n - z - j x_n - k y_n` lies in the Lev interval.
  have hW : z + j * X + k * Y + (h * X + Γ n) < n := by
    have : ((z + j * X + k * Y + (h * X + Γ n) : ℕ) : ℝ) < n := by push_cast at e₁ ⊢; linarith
    exact_mod_cast this
  set w := n - (z + j * X + k * Y)
  have hw : (w : ℝ) = n - z - j * X - k * Y := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlo : h * X + Γ n ≤ w := by omega
  have hhi : w + Γ n ≤ h * Y := by
    have : ((w + Γ n : ℕ) : ℝ) < ((h * Y : ℕ) : ℝ) := by push_cast at e₂ ⊢; linarith
    exact_mod_cast this.le
  have hsum : z + j * X + k * Y + w ∈ S n := by
    refine add_mem (add_mem (add_mem hz ?_) ?_) (hlev w hlo hhi)
    · rw [← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ hmem.1 j
    · rw [← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ hmem.2 k
  exact homit (by rwa [show z + j * X + k * Y + w = n by omega] at hsum)

/-- The scales of a covered leaf bound the donor top `b` by `bm` and `bp`. -/
theorem leaf_top {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (D : LateBracket U S P a b Γ) {L : Leaf} (hl : (L.l.val : ℝ) ≤ a)
    (hr : a ≤ L.r.val) (hC : CoverHolds L) : (L.bm.val : ℝ) ≤ b ∧ b ≤ L.bp.val := by
  have := D.excess
  have := D.low
  have := D.high
  have := D.u16
  have := D.l17
  refine ⟨?_, ?_⟩
  · rcases hC.1 with h | h
    · have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h'
      linarith
    · have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h'
      linarith
  · rcases hC.2.1 with h | h
    · have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h'
      linarith
    · have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h'
      linarith

/-- **A chain.** A checked chain of Lev exclusions forbids `[prev, G/4000]`. -/
theorem links_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (hP : StandingProfile U S P a) (D : LateBracket U S P a b Γ) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hbm : (L.bm.val : ℝ) ≤ b)
    (hbp : b ≤ L.bp.val) (G : ℕ) :
    ∀ (links : List Link) (prev : ℚ), LinksHold L G prev links →
      Excluded U S prev ((G : ℝ) / 4000) := by
  intro links
  induction links with
  | nil =>
    intro prev h
    have h' := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at h'
    exact excluded_of_lt hP.le_atTop h'
  | cons x rest ih =>
    intro prev h
    obtain ⟨hh, hlo, hhi, hrest⟩ := h
    have hlo' := (Rat.cast_lt (K := ℝ)).mpr hlo
    have hhi' := (Rat.cast_lt (K := ℝ)).mpr hhi
    push_cast at hlo' hhi'
    have hp := D.excess
    have hcast : ((x.h - 2 : ℕ) : ℝ) = x.h - 2 := by rw [Nat.cast_sub hh]; norm_num
    have hh0 : (0 : ℝ) ≤ ((x.h - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e₁ := mul_le_mul_of_nonneg_left hbm hh0
    have e₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) x.j)
    have e₃ := mul_le_mul_of_nonneg_left hbm (Nat.cast_nonneg (α := ℝ) x.k)
    have e₄ := mul_le_mul_of_nonneg_left hr hh0
    have e₅ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) x.j)
    have e₆ := mul_le_mul_of_nonneg_left hbp (Nat.cast_nonneg (α := ℝ) x.k)
    refine excluded_join (excluded_lev hP D x.h x.j x.k hh ?_ ?_) (ih _ hrest)
    · rw [hcast] at e₁ hlo'
      nlinarith
    · rw [hcast] at e₄ hhi'
      nlinarith

/-- **A component.** A checked component forbids `[low/4000, high/4000]`. -/
theorem inComp_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (hP : StandingProfile U S P a) (D : LateBracket U S P a b Γ) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hbm : (L.bm.val : ℝ) ≤ b)
    (hbp : b ≤ L.bp.val) {low high : ℕ} (h : InComp L low high) :
    Excluded U S ((low : ℝ) / 4000) ((high : ℝ) / 4000) := by
  obtain ⟨C, -, hg, hG, hlinks⟩ := h
  refine excluded_mono (links_excluded hP D hl hr hbm hbp C.G C.links _ hlinks) ?_ ?_
  · push_cast
    gcongr
  · gcongr

/-- The bin `⌊4000 z / n⌋` of `z` bounds `4000 z`. -/
theorem bin_bounds {n : ℕ} (hn : 0 < n) (z : ℕ) :
    ((z * 4000 / n : ℕ) : ℝ) * n ≤ 4000 * z ∧ 4000 * (z : ℝ) < ((z * 4000 / n : ℕ) + 1) * n := by
  have h₁ := Nat.div_mul_le_self (z * 4000) n
  have h₂ := Nat.lt_mul_div_succ (z * 4000) hn
  constructor
  · have : (((z * 4000 / n) * n : ℕ) : ℝ) ≤ ((z * 4000 : ℕ) : ℝ) := by exact_mod_cast h₁
    push_cast at this
    linarith
  · have : ((z * 4000 : ℕ) : ℝ) < ((n * (z * 4000 / n + 1) : ℕ) : ℝ) := by exact_mod_cast h₂
    push_cast at this
    linarith

/-- **A removed range.** Eventually no member of the prefix lies in a bin of a checked range. -/
theorem range_empty {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (hP : StandingProfile U S P a) (D : LateBracket U S P a b Γ) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hbm : (L.bm.val : ℝ) ≤ b)
    (hbp : b ≤ L.bp.val) {R : Range} (hR : RangeHolds L R) :
    ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → R.lo ≤ z * 4000 / n → z * 4000 / n ≤ R.hi → False := by
  rcases hR with ⟨-, hlo, hhi⟩ | hR
  · -- The gap above the donor.
    have hlo' := (Rat.cast_lt (K := ℝ)).mpr hlo
    have hhi' := (Rat.cast_lt (K := ℝ)).mpr hhi
    push_cast at hlo' hhi'
    filter_upwards [D.top.eventually (gt_mem_nhds (show b < (R.lo : ℝ) / 4000 by linarith)),
      D.gap, hP.le_atTop (eventually_gt_atTop 0)] with n hy hgap hn z hz hz1 hzlo hzhi
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨hb₁, hb₂⟩ := bin_bounds hn z
    have hlo'' : (R.lo : ℝ) ≤ (z * 4000 / n : ℕ) := by exact_mod_cast hzlo
    have hhi'' : ((z * 4000 / n : ℕ) : ℝ) ≤ R.hi := by exact_mod_cast hzhi
    rw [div_lt_div_iff₀ hn' (by norm_num)] at hy
    have hzE : z ≤ ⌊(67 / 220 - 4 * a) * n⌋₊ := by
      refine Nat.le_floor ?_
      nlinarith
    have := hgap z hz hz1 hzE
    have : ((lateDonorTop (S n) a n : ℕ) : ℝ) ≥ z := by exact_mod_cast this
    nlinarith
  · -- A multiple inside a component.
    filter_upwards [inComp_excluded hP D hl hr hbm hbp hR, hP.le_atTop (eventually_gt_atTop 0)]
      with n hex hn z hz _ hzlo hzhi
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨hb₁, hb₂⟩ := bin_bounds hn z
    have hlo'' : (R.lo : ℝ) ≤ (z * 4000 / n : ℕ) := by exact_mod_cast hzlo
    have hhi'' : ((z * 4000 / n : ℕ) : ℝ) ≤ R.hi := by exact_mod_cast hzhi
    have hu : (0 : ℝ) ≤ R.u := Nat.cast_nonneg _
    refine hex (R.u * z) (by rw [← smul_eq_mul]; exact AddSubmonoid.nsmul_mem _ hz _) ?_ ?_
    · push_cast
      have := mul_le_mul_of_nonneg_left (hlo''.trans' le_rfl) hu
      nlinarith [mul_le_mul_of_nonneg_right hlo'' hn'.le]
    · push_cast
      nlinarith [mul_le_mul_of_nonneg_right hhi'' hn'.le]

/-- **An incompatible pair.** Eventually no two members of the prefix lie in the bins `e` and
`i`. -/
theorem pair_empty {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (hP : StandingProfile U S P a) (D : LateBracket U S P a b Γ) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hbm : (L.bm.val : ℝ) ≤ b)
    (hbp : b ≤ L.bp.val) {e i : ℕ} (h : Incompatible L e i) :
    ∀ᶠ n : ℕ in U, ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ * 4000 / n = e → z₂ * 4000 / n = i → False := by
  obtain ⟨u, v, hC⟩ := h
  filter_upwards [inComp_excluded hP D hl hr hbm hbp hC, hP.le_atTop (eventually_gt_atTop 0)]
    with n hex hn z₁ hz₁ z₂ hz₂ he hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h₁, h₂⟩ := bin_bounds hn z₁
  obtain ⟨h₃, h₄⟩ := bin_bounds hn z₂
  rw [he] at h₁ h₂
  rw [hi] at h₃ h₄
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  refine hex (u * z₁ + v * z₂) (add_mem (by rw [← smul_eq_mul]; exact AddSubmonoid.nsmul_mem _ hz₁ _)
    (by rw [← smul_eq_mul]; exact AddSubmonoid.nsmul_mem _ hz₂ _)) ?_ ?_
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left h₃ hv]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left h₂.le hu, mul_le_mul_of_nonneg_left h₄.le hv]

theorem eventually_forall_mem {ι : Type*} {F : Filter ℕ} (l : List ι) {p : ι → ℕ → Prop}
    (h : ∀ i ∈ l, ∀ᶠ n in F, p i n) : ∀ᶠ n in F, ∀ i ∈ l, p i n := by
  induction l with
  | nil => exact Eventually.of_forall fun _ _ hi => by simp at hi
  | cons i rest ih =>
    filter_upwards [h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
      with n h₁ h₂ j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h₁
    · exact h₂ j hj

/-- Naturals in `[A, A + w]` number at most `w + 1`. -/
theorem card_le_window {F : Finset ℕ} {A w : ℝ} (hw : 0 ≤ w)
    (hF : ∀ z ∈ F, A ≤ z ∧ (z : ℝ) ≤ A + w) : (F.card : ℝ) ≤ w + 1 := by
  have := mul_card_le_of_modEq (F := F) (A := ⌈A⌉) (B := ⌊A + w⌋) (e := 1)
    (fun z hz => ⟨Int.ceil_le.mpr (by exact_mod_cast (hF z hz).1),
      Int.le_floor.mpr (by exact_mod_cast (hF z hz).2)⟩)
    fun z _ z' _ => Nat.modEq_one
  have h₁ : ((((1 : ℕ) : ℤ) * F.card : ℤ) : ℝ) ≤ ((max 0 (⌊A + w⌋ - ⌈A⌉ + ((1 : ℕ) : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast this
  push_cast at h₁
  rw [one_mul] at h₁
  refine h₁.trans (max_le ?_ ?_)
  · linarith
  · linarith [Int.le_ceil A, Int.floor_le (A + w)]

/-- **A covered leaf.** The bins left by a checked leaf bound `P(c)` by `218/4000 < μ`. -/
theorem cover_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (hP : StandingProfile U S P a) (D : LateBracket U S P a b Γ) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hC : CoverHolds L)
    (hH : 3 / 55 < P (67 / 220)) : False := by
  classical
  obtain ⟨hbm, hbp⟩ := leaf_top D hl hr hC
  obtain ⟨-, -, himin, hR, hG, hcov, hcount⟩ := hC
  have hl' := hP.le_atTop
  -- Every member lies above `imin / 4000`.
  have himin' := (Rat.cast_lt (K := ℝ)).mpr himin
  push_cast at himin'
  have hx := hP.scale.eventually (lt_mem_nhds (show (L.imin : ℝ) / 4000 < a by linarith))
  -- The removed ranges and the incompatible pairs, eventually.
  have hranges := eventually_forall_mem L.ranges fun R hR' => range_empty hP D hl hr hbm hbp (hR R hR')
  have hpairs : ∀ G ∈ L.groups, ∀ᶠ n : ℕ in U, ∀ x ∈ G, ∀ y ∈ G, x.bin = y.bin ∨
      ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ * 4000 / n = x.bin → z₂ * 4000 / n = y.bin → False := by
    intro G hG'
    refine eventually_forall_mem G fun x hx => eventually_forall_mem G fun y hy => ?_
    rcases hG G hG' x hx y hy with h | h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact (pair_empty hP D hl hr hbm hbp h).mono fun _ h => Or.inr h
    · exact (pair_empty hP D hl hr hbm hbp h).mono fun _ h => Or.inr fun z₁ hz₁ z₂ hz₂ h₁ h₂ =>
        h z₂ hz₂ z₁ hz₁ h₂ h₁
  have hgroups := eventually_forall_mem L.groups hpairs
  -- The prefix count.
  let M (n : ℕ) := (Finset.Icc 1 ⌊(67 / 220 : ℝ) * n⌋₊).filter (· ∈ S n)
  have hbound : ∀ᶠ n : ℕ in U, ((M n).card : ℝ) ≤ L.groups.length * ((n : ℝ) / 4000 + 1) := by
    filter_upwards [hx, hranges, hgroups, hl' (eventually_gt_atTop 0)] with n hxn hran hgr hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    -- Each member lies in a bin of a group.
    have hin : ∀ z ∈ M n, ∃ G ∈ L.groups, ∃ x ∈ G, x.bin = z * 4000 / n := by
      intro z hz
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hzc⟩ := Finset.mem_Icc.mp hzI
      have hxz : leastPositive (S n) ≤ z := Nat.sInf_le ⟨hz1, hzS⟩
      obtain ⟨hb₁, hb₂⟩ := bin_bounds hn z
      have hlo : L.imin ≤ z * 4000 / n := by
        rw [Nat.le_div_iff_mul_le hn]
        have : (L.imin : ℝ) * n < 4000 * z := by
          rw [div_lt_div_iff₀ (by norm_num) hn'] at hxn
          have : (leastPositive (S n) : ℝ) ≤ z := by exact_mod_cast hxz
          nlinarith
        have : ((L.imin * n : ℕ) : ℝ) ≤ ((z * 4000 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hhi : z * 4000 / n ≤ 1218 := by
        rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hn]
        have hzc' : (z : ℝ) ≤ 67 / 220 * n :=
          (Nat.cast_le.mpr hzc).trans (Nat.floor_le (by positivity))
        have : ((z * 4000 : ℕ) : ℝ) < ((Nat.succ 1218 * n : ℕ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast this
      rcases hcov _ hlo hhi with ⟨R, hR', hRlo, hRhi⟩ | h
      · exact (hran R hR' z hzS hz1 hRlo hRhi).elim
      · obtain ⟨G, hG', x, hx', hxi⟩ := h
        exact ⟨G, hG', x, hx', hxi⟩
    -- Each group holds at most `n/4000 + 1` members.
    have hper : ∀ G ∈ L.groups, (((M n).filter fun z => ∃ x ∈ G, x.bin = z * 4000 / n).card : ℝ)
        ≤ (n : ℝ) / 4000 + 1 := by
      intro G hG'
      set F := (M n).filter fun z => ∃ x ∈ G, x.bin = z * 4000 / n
      rcases F.eq_empty_or_nonempty with hF | ⟨z₀, hz₀⟩
      · rw [hF, Finset.card_empty, Nat.cast_zero]
        positivity
      have hmemF (z : ℕ) (hz : z ∈ F) : z ∈ S n ∧ ∃ x ∈ G, x.bin = z * 4000 / n :=
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2, (Finset.mem_filter.mp hz).2⟩
      obtain ⟨hz₀S, y, hy, hyz⟩ := hmemF z₀ hz₀
      refine card_le_window (A := ((z₀ * 4000 / n : ℕ) : ℝ) * n / 4000) (by positivity) ?_
      intro z hz
      obtain ⟨hzS, x, hx', hxz⟩ := hmemF z hz
      have hsame : z * 4000 / n = z₀ * 4000 / n := by
        rcases hgr G hG' x hx' y hy with h | h
        · rw [← hxz, ← hyz, h]
        · exact (h z hzS z₀ hz₀S hxz.symm hyz.symm).elim
      obtain ⟨hb₁, hb₂⟩ := bin_bounds hn z
      rw [hsame] at hb₁ hb₂
      constructor <;> nlinarith
    -- Sum over the groups.
    have hsub : M n ⊆ L.groups.toFinset.biUnion
        fun G => (M n).filter fun z => ∃ x ∈ G, x.bin = z * 4000 / n := by
      intro z hz
      obtain ⟨G, hG', x, hx', hxz⟩ := hin z hz
      exact Finset.mem_biUnion.mpr ⟨G, List.mem_toFinset.mpr hG',
        Finset.mem_filter.mpr ⟨hz, x, hx', hxz⟩⟩
    have h₁ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h₂ : ((M n).card : ℝ) ≤ ∑ G ∈ L.groups.toFinset,
        (((M n).filter fun z => ∃ x ∈ G, x.bin = z * 4000 / n).card : ℝ) := by
      exact_mod_cast h₁
    have h₃ : ∑ G ∈ L.groups.toFinset,
        (((M n).filter fun z => ∃ x ∈ G, x.bin = z * 4000 / n).card : ℝ) ≤
        ∑ _G ∈ L.groups.toFinset, ((n : ℝ) / 4000 + 1) :=
      Finset.sum_le_sum fun G hG' => hper G (List.mem_toFinset.mp hG')
    rw [Finset.sum_const, nsmul_eq_mul] at h₃
    have h₄ : (L.groups.toFinset.card : ℝ) ≤ L.groups.length := by
      exact_mod_cast List.toFinset_card_le L.groups
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 4000 + 1 by positivity]
  -- In the limit, `P(c) ≤ |groups|/4000 < μ`.
  have hlim := hP.tendsto (67 / 220)
  have hcount' : (L.groups.length : ℝ) * 55 < 12000 := by exact_mod_cast (by omega : L.groups.length * 55 < 12000)
  have hle : P (67 / 220) ≤ L.groups.length / 4000 + 0 :=
    le_of_tendsto_of_tendsto hlim
      (tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat
        (L.groups.length : ℝ)).mono_left hl')) (by
      filter_upwards [hbound, hl' (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      show (semigroupPrefixCard (S n) ⌊(67 / 220 : ℝ) * n⌋₊ : ℝ) / n ≤ _
      rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
      have : semigroupPrefixCard (S n) ⌊(67 / 220 : ℝ) * n⌋₊ = (M n).card := rfl
      rw [this]
      nlinarith)
  linarith

/-- **An empty leaf.** No donor top fits the scales of a checked empty leaf. -/
theorem empty_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {Γ : ℕ → ℕ} (D : LateBracket U S P a b Γ) {L : Leaf} (hl : (L.l.val : ℝ) ≤ a)
    (hr : a ≤ L.r.val) (hE : EmptyHolds L.l.val L.r.val) : False := by
  have := D.excess
  have := D.low
  have := D.high
  have := D.u16
  have := D.l17
  rcases hE with h | h | h | h
  all_goals
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    linarith

/-- **The central grid**. On `1099/20000 ≤ a ≤ c/5`, `P(c) ≤ μ`. -/
theorem late_low {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 1099 / 20000 ≤ a)
    (ha' : a ≤ 67 / 1100) : P (67 / 220) ≤ 3 / 55 := by
  by_contra! hH
  obtain ⟨ha₀, b, Γ, D⟩ := late_bracket hP h60060 ha ha' hH
  obtain ⟨L, hl, hr, hE | hC⟩ := central_cover a ha₀ ha'
  · exact empty_false D hl hr hE
  · exact cover_false hP D hl hr hC hH

end Erdos361.Row3
