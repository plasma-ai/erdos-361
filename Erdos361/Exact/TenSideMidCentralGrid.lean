module

public import Erdos361.Exact.TenSideMidCentralLev
import Erdos361.UpperBound.Rows.Row3.Central
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The central grid at equality

The weak donor mass bound suffices for the top interval and for
each strict exclusion in a covered leaf. The bracket places the
scale strictly between the empty leaves on the two ends.
-/

@[expose] public section

open Filter Topology
open Erdos361.Certificates.Row3Central

namespace Erdos361.Reciprocal

open Row3 Shared Certificates

/-- A reflected Lev interval excludes every member in a closed
subinterval of its interior, after translating by the two extremes. -/
private theorem central_excluded_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (D : TenCentralBracket U S P a b y) (h j k : ℕ) (hh : 2 ≤ h) {α β : ℝ}
    (hα : 1 - (h * a + (h - 2) * (b - a) + 2 * P (67 / 220 - 4 * a)) - j * a - k * b < α)
    (hβ : β < 1 - (h * a + 2 * (b - a) - 2 * P (67 / 220 - 4 * a)) - j * a - k * b) :
    Excluded U S α β := by
  obtain ⟨lo, hlo, hlo'⟩ := exists_between
    (show h * a + 2 * (b - a) - 2 * P (67 / 220 - 4 * a) < 1 - β - j * a - k * b by linarith)
  obtain ⟨hi, hhi, hhi'⟩ := exists_between
    (show 1 - α - j * a - k * b < h * a + (h - 2) * (b - a) + 2 * P (67 / 220 - 4 * a) by linarith)
  have ht := (hP.scale.const_mul (j : ℝ)).add (D.top.const_mul (k : ℝ))
  have hl := ht.eventually (gt_mem_nhds (show j * a + k * b < 1 - β - lo by linarith))
  have hu := ht.eventually (lt_mem_nhds (show 1 - α - hi < j * a + k * b by linarith))
  filter_upwards [hl, hu, D.lev h hh lo hi hlo hhi', D.mem, hP.omits,
    hP.le_atTop (eventually_gt_atTop 0)] with n h₁ h₂ hlev hmem homit hn z hz hαz hzβ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let m := z + j * leastPositive (S n) + k * y n
  change j * ((leastPositive (S n) : ℝ) / n) + k * ((y n : ℝ) / n) < 1 - β - lo at h₁
  change 1 - α - hi < j * ((leastPositive (S n) : ℝ) / n) + k * ((y n : ℝ) / n) at h₂
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ hn'] at h₁
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, lt_div_iff₀ hn'] at h₂
  have hmn : (m : ℝ) + lo * n ≤ n := by
    dsimp [m]
    push_cast
    linarith
  have ha := le_of_tendsto_of_tendsto tendsto_const_nhds hP.scale
    (Eventually.of_forall fun _ => by positivity : ∀ᶠ n in U, (0 : ℝ) ≤ (leastPositive (S n) : ℝ) / n)
  have hlo₀ : 0 ≤ lo := by linarith [D.low, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) ha]
  have hmn' : m ≤ n := by
    exact_mod_cast (show (m : ℝ) ≤ n by linarith [mul_nonneg hlo₀ hn'.le])
  have hmem' : n - m ∈ S n := by
    apply hlev
    · rw [Nat.cast_sub hmn']
      linarith
    · rw [Nat.cast_sub hmn']
      dsimp [m]
      push_cast
      linarith
  have hsum : m ∈ S n := by
    refine add_mem (add_mem hz ?_) ?_
    · rw [← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ hmem.1 j
    · rw [← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ hmem.2 k
  have hbad := (S n).add_mem hsum hmem'
  exact homit (by rwa [Nat.add_sub_cancel' hmn'] at hbad)

/-- The scales of a covered leaf bound the donor top `b` by `bm` and `bp`. -/
private theorem central_leaf_top {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y : ℕ → ℕ} (D : TenCentralBracket U S P a b y) {L : Leaf} (hl : (L.l.val : ℝ) ≤ a)
    (hr : a ≤ L.r.val) (hC : CoverHolds L) : (L.bm.val : ℝ) ≤ b ∧ b ≤ L.bp.val := by
  have := D.mass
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
private theorem central_links_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (D : TenCentralBracket U S P a b y) {L : Leaf}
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
    have hp := D.mass
    have hcast : ((x.h - 2 : ℕ) : ℝ) = x.h - 2 := by rw [Nat.cast_sub hh]; norm_num
    have hh0 : (0 : ℝ) ≤ ((x.h - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e₁ := mul_le_mul_of_nonneg_left hbm hh0
    have e₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) x.j)
    have e₃ := mul_le_mul_of_nonneg_left hbm (Nat.cast_nonneg (α := ℝ) x.k)
    have e₄ := mul_le_mul_of_nonneg_left hr hh0
    have e₅ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) x.j)
    have e₆ := mul_le_mul_of_nonneg_left hbp (Nat.cast_nonneg (α := ℝ) x.k)
    refine excluded_join (central_excluded_lev hP D x.h x.j x.k hh ?_ ?_) (ih _ hrest)
    · rw [hcast] at e₁ hlo'
      nlinarith
    · rw [hcast] at e₄ hhi'
      nlinarith

/-- **A component.** A checked component forbids `[low/4000, high/4000]`. -/
private theorem central_inComp_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (D : TenCentralBracket U S P a b y) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hbm : (L.bm.val : ℝ) ≤ b)
    (hbp : b ≤ L.bp.val) {low high : ℕ} (h : InComp L low high) :
    Excluded U S ((low : ℝ) / 4000) ((high : ℝ) / 4000) := by
  obtain ⟨C, -, hg, hG, hlinks⟩ := h
  refine excluded_mono (central_links_excluded hP D hl hr hbm hbp C.G C.links _ hlinks) ?_ ?_
  · push_cast
    gcongr
  · gcongr

/-- **A removed range.** Eventually no member of the prefix lies in a bin of a checked range. -/
private theorem central_range_empty {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (D : TenCentralBracket U S P a b y) {L : Leaf}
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
    have : ((y n : ℕ) : ℝ) ≥ z := by exact_mod_cast this
    nlinarith
  · -- A multiple inside a component.
    filter_upwards [central_inComp_excluded hP D hl hr hbm hbp hR, hP.le_atTop (eventually_gt_atTop 0)]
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
private theorem central_pair_empty {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (D : TenCentralBracket U S P a b y) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hbm : (L.bm.val : ℝ) ≤ b)
    (hbp : b ≤ L.bp.val) {e i : ℕ} (h : Incompatible L e i) :
    ∀ᶠ n : ℕ in U, ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ * 4000 / n = e → z₂ * 4000 / n = i → False := by
  obtain ⟨u, v, hC⟩ := h
  filter_upwards [central_inComp_excluded hP D hl hr hbm hbp hC, hP.le_atTop (eventually_gt_atTop 0)]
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

/-- **A covered leaf.** The bins left by a checked leaf bound `P(c)` by `218/4000 < μ`. -/
private theorem ten_side_mid_central_cover_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (D : TenCentralBracket U S P a b y) {L : Leaf}
    (hl : (L.l.val : ℝ) ≤ a) (hr : a ≤ L.r.val) (hC : CoverHolds L)
    (hH : P (67 / 220) = 3 / 55) : False := by
  classical
  obtain ⟨hbm, hbp⟩ := central_leaf_top D hl hr hC
  obtain ⟨-, -, himin, hR, hG, hcov, hcount⟩ := hC
  have hl' := hP.le_atTop
  -- Every member lies above `imin / 4000`.
  have himin' := (Rat.cast_lt (K := ℝ)).mpr himin
  push_cast at himin'
  have hx := hP.scale.eventually (lt_mem_nhds (show (L.imin : ℝ) / 4000 < a by linarith))
  -- The removed ranges and the incompatible pairs, eventually.
  have hranges := eventually_forall_mem L.ranges fun R hR' => central_range_empty hP D hl hr hbm hbp (hR R hR')
  have hpairs : ∀ G ∈ L.groups, ∀ᶠ n : ℕ in U, ∀ x ∈ G, ∀ y ∈ G, x.bin = y.bin ∨
      ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ * 4000 / n = x.bin → z₂ * 4000 / n = y.bin → False := by
    intro G hG'
    refine eventually_forall_mem G fun x hx => eventually_forall_mem G fun y hy => ?_
    rcases hG G hG' x hx y hy with h | h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact (central_pair_empty hP D hl hr hbm hbp h).mono fun _ h => Or.inr h
    · exact (central_pair_empty hP D hl hr hbm hbp h).mono fun _ h => Or.inr fun z₁ hz₁ z₂ hz₂ h₁ h₂ =>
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

/-- Only the five initial and two final leaves are empty. The
surviving bracket is strictly inside the remaining interval. -/
private theorem central_nonempty_cover {a : ℝ} (ha : 42 / 715 ≤ a) (hb : a ≤ 2 / 33) :
    ∃ L : Leaf, (L.l.val : ℝ) ≤ a ∧ a ≤ L.r.val ∧ CoverHolds L := by
  have hlow : (((⟨91, 1649⟩ : NQ).val : ℚ) : ℝ) = 91 / 1650 := by rw [val_frac]; norm_num
  have hhigh : (((⟨67, 1099⟩ : NQ).val : ℚ) : ℝ) = 67 / 1100 := by rw [val_frac]; norm_num
  obtain ⟨L, hL, hl, hr⟩ := chainOK_sound leaves _ _ chain_ok a (by rw [hlow]; linarith)
    (by rw [hhigh]; linarith)
  have hcheck : leaves.all (fun L => !L.empty || NQ.le L.r ⟨24797, 422399⟩ ||
      NQ.le ⟨4269, 70399⟩ L.l) = true := by decide +kernel
  have hempty := List.all_eq_true.mp hcheck L hL
  have hne : L.empty = false := by
    cases he : L.empty
    · rfl
    simp only [he, Bool.not_true, Bool.false_or, Bool.or_eq_true, NQ.le_iff] at hempty
    rcases hempty with h | h
    · have h' := (Rat.cast_le (K := ℝ)).mpr h
      rw [val_frac 24797 422399] at h'
      norm_num at h'
      linarith
    · have h' := (Rat.cast_le (K := ℝ)).mpr h
      rw [val_frac 4269 70399] at h'
      norm_num at h'
      linarith
  have hok := leaves_ok L hL
  rw [leafOK, hne, Bool.cond_false] at hok
  exact ⟨L, hl, hr, coverOK_sound hok⟩

/-- Every donor with the surviving bracket fits a covered leaf.
Its bin count is strictly smaller than the switch value. -/
theorem ten_side_mid_central_grid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b : ℝ} {y : ℕ → ℕ} (D : TenSideMidSwitch U S P a)
    (H : TenCentralBracket U S P a b y) : False := by
  have ha : 42 / 715 ≤ a := by linarith only [H.l17, H.u16, H.mass]
  have hb : a ≤ 2 / 33 := by linarith only [H.low, H.high, H.mass]
  obtain ⟨L, hl, hr, hC⟩ := central_nonempty_cover ha hb
  exact ten_side_mid_central_cover_false D.hP H hl hr hC D.hm

end Erdos361.Reciprocal
