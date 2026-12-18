module

public import Erdos361.UpperBound.Rows.Row0Ranges.Assembly
import Erdos361.Certificates.Row0SevenRank.Cover
import Erdos361.UpperBound.Anchors.A11.Floor
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.HallMixedRanks
import Erdos361.UpperBound.Rows.Row0Ranges.Quotients
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 0 for minima from `19/240` to `1/12`

Let `s = 7/30`
and split the prefix mass `P s = m₀ + p` into the last window `m₀` of width `a` and the short
prefix `p = P (s - a)`, whose members lie in `[x, (s - a) n]`, of width `w = s - 2a < a`.

The fourfold of the full prefix has a quotient of order at least `64` (A11), where the reflected
double gives at most `33 e / 130` labels, so `m₀ ≤ 33 a / 130`. Seven short slots fit the budget
`7 (s - a) ≤ 1 + a`. In their actual stabilizer quotient of order `e` with `k` labels, Kneser
gives `7 k ≤ e + 5`. A growing order gives `p ≤ a/7`. At a fixed order `c`, `k / c ≤ 3/17` and
the host count gives `p ≤ 3 w / 17`, except at order `16` with three labels, the target `8` and
an odd label `u` (`Certificates.Row0SevenRank.sevenRank_exception`). There an integer `z ≡ 2u`
whose candidate pairs in the class `u` are more than half occupied is a member, and `z₀ ≡ 2u` just
above `n/4` and `n - 3 z₀ ≡ 2u` cannot both be members. So the class `u` is at most half occupied
above `n/4 - t n`, and `p ≤ (2w + 1/8 - a)/16`. Each bound leaves `P s ≤ 1/30`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0Ranges

open Shared

/-! ## The order-sixteen exception -/

/-- **Pairs from a dense class.** Let the members `X ⊆ [z - T, T]` of `S` in the class `u` modulo
`16` fill more than half of that class, with `z ≡ 2u`. Then `z ∈ S`: the reflection `h ↦ z - h`
preserves the class in `[z - T, T]`, so it carries some member to a member. -/
theorem mem_of_dense_class {S : AddSubmonoid ℕ} {X : Finset ℕ} {z T : ℕ} {u : ZMod 16}
    (hXS : ∀ h ∈ X, h ∈ S) (hX : X ⊆ Finset.Icc (z - T) T) (hz : (z : ZMod 16) = 2 * u)
    (hTz : T ≤ z) (hXu : ∀ h ∈ X, (h : ZMod 16) = u)
    (hdense : ((Finset.Icc (z - T) T).filter (fun h : ℕ => (h : ZMod 16) = u)).card <
      2 * X.card) :
    z ∈ S := by
  set H := (Finset.Icc (z - T) T).filter (fun h : ℕ => (h : ZMod 16) = u)
  have hI (h : ℕ) (hh : h ∈ X) : z - T ≤ h ∧ h ≤ T := Finset.mem_Icc.mp (hX hh)
  have hXH : X ⊆ H := fun h hh => Finset.mem_filter.mpr ⟨hX hh, hXu h hh⟩
  have hRH : X.image (fun h => z - h) ⊆ H := by
    intro r hr
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h₁, h₂⟩ := hI h hh
    have hcast : ((z - h : ℕ) : ZMod 16) = u := by
      rw [Nat.cast_sub (by omega), hz, hXu h hh]
      ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcast⟩
  have hcard : (X.image (fun h => z - h)).card = X.card := by
    refine Finset.card_image_of_injOn fun h hh h' hh' heq => ?_
    have := hI h hh
    have := hI h' hh'
    have heq : z - h = z - h' := heq
    omega
  have hmeet : ¬ Disjoint X (X.image (fun h => z - h)) := by
    intro hdisj
    have := Finset.card_le_card (Finset.union_subset hXH hRH)
    rw [Finset.card_union_of_disjoint hdisj, hcard] at this
    omega
  obtain ⟨r, hrX, hrR⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hrR
  have hS := S.add_mem (hXS _ hrX) (hXS h hh)
  rwa [Nat.sub_add_cancel (by have := hI h hh; omega)] at hS

/-- **The vacancy bound at one omitted `z`.** If `z ≡ 2u` is not a member and
`x + T ≤ z ≤ 2T`, then the members `X ⊆ [x, T]` in the class `u` number at most
`((z - 2x)/16 + 3)/2`. -/
theorem card_class_le_of_not_mem {S : AddSubmonoid ℕ} {X : Finset ℕ} {z T x : ℕ} {u : ZMod 16}
    (hXS : ∀ h ∈ X, h ∈ S) (hX : X ⊆ Finset.Icc x T) (hz : (z : ZMod 16) = 2 * u)
    (hxz : x + T ≤ z) (hz2 : z ≤ 2 * T) (hzS : z ∉ S) :
    (2 * (X.filter (fun h : ℕ => (h : ZMod 16) = u)).card : ℝ) ≤ ((z : ℝ) - 2 * x) / 16 + 3 := by
  set F := X.filter (fun h : ℕ => (h : ZMod 16) = u)
  set L := (Finset.Icc x (z - T - 1)).filter (fun h : ℕ => (h : ZMod 16) = u)
  set H := (Finset.Icc (z - T) T).filter (fun h : ℕ => (h : ZMod 16) = u)
  set M := F.filter (fun h => z - T ≤ h)
  have hsplit : F ⊆ L ∪ M := by
    intro h hh
    have hF := Finset.mem_filter.mp hh
    have hI := Finset.mem_Icc.mp (hX hF.1)
    rcases lt_or_ge h (z - T) with hlt | hge
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hF.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, hge⟩)
  have hF := (Finset.card_le_card hsplit).trans (Finset.card_union_le L M)
  have hM : 2 * M.card ≤ H.card := by
    by_contra h
    refine hzS (mem_of_dense_class (X := M) (T := T) (u := u)
      (fun h hh => hXS h (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1) ?_ hz (by omega)
      (fun h hh => (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2)
      (by change H.card < 2 * M.card; omega))
    intro h hh
    have hM := Finset.mem_filter.mp hh
    exact Finset.mem_Icc.mpr ⟨hM.2, (Finset.mem_Icc.mp (hX (Finset.mem_filter.mp hM.1).1)).2⟩
  have hL := card_filter_class_le (X := Finset.Icc x (z - T - 1)) subset_rfl u
  have hH := card_filter_class_le (X := Finset.Icc (z - T) T) subset_rfl u
  have hL' : (((z - T - 1 - x) / 16 : ℕ) : ℝ) ≤ ((z : ℝ) - T - x) / 16 := by
    refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    have h1 : z - T - 1 - x ≤ z - (T + x) := by omega
    have h2 : ((z - (T + x) : ℕ) : ℝ) = z - T - x := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    exact (Nat.cast_le.mpr h1).trans h2.le
  have hH' : (((T - (z - T)) / 16 : ℕ) : ℝ) ≤ (2 * (T : ℝ) - z) / 16 := by
    refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right (le_of_eq ?_) (by norm_num))
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have hF' : (F.card : ℝ) ≤ L.card + M.card := by exact_mod_cast hF
  have hM' : 2 * (M.card : ℝ) ≤ H.card := by exact_mod_cast hM
  have hL'' : (L.card : ℝ) ≤ (((z - T - 1 - x) / 16 : ℕ) : ℝ) + 1 := by exact_mod_cast hL
  have hH'' : (H.card : ℝ) ≤ (((T - (z - T)) / 16 : ℕ) : ℝ) + 1 := by exact_mod_cast hH
  linarith

/-- **The order-sixteen vacancy bound**. Let `n ∉ S` with `n ≡ 8` modulo
`16` and `u` odd. The integer `z₀ ≡ 2u` just above `n/4` and `n - 3 z₀ ≡ 2u` cannot both be
members, so if `x + T + 48 ≤ n/4 ≤ 2T - 16`, the members `X ⊆ [x, T]` in the class `u` number at
most `((n/4 - 2x)/16 + 4)/2`. -/
theorem card_class_le_sixteen {S : AddSubmonoid ℕ} {X : Finset ℕ} {n T x : ℕ} {u : ZMod 16}
    (hXS : ∀ h ∈ X, h ∈ S) (hX : X ⊆ Finset.Icc x T) (hnS : n ∉ S) (h4 : 4 ∣ n)
    (h16 : (n : ZMod 16) = 8) (hu : ZMod.val u % 2 = 1) (hxT : x + T + 48 ≤ n / 4)
    (hT : n / 4 + 16 ≤ 2 * T) :
    (2 * (X.filter (fun h : ℕ => (h : ZMod 16) = u)).card : ℝ) ≤
      ((n : ℝ) / 4 - 2 * x) / 16 + 4 := by
  have hn8 : n % 16 = 8 := by
    have := (ZMod.natCast_eq_natCast_iff' n 8 16).mp (by rw [h16]; rfl)
    omega
  have hu16 : ZMod.val u < 16 := ZMod.val_lt u
  have hcls (z : ℕ) (hz : z % 16 = 2 * ZMod.val u % 16) : (z : ZMod 16) = 2 * u := by
    rw [(ZMod.natCast_eq_natCast_iff' z (2 * ZMod.val u) 16).mpr hz, Nat.cast_mul,
      ZMod.natCast_zmod_val]
    rfl
  set z₀ := n / 4 + (2 * ZMod.val u + 16 - n / 4 % 16) % 16 with hz₀
  have hz₀c : (z₀ : ZMod 16) = 2 * u := hcls _ (by omega)
  have hz₄c : ((n - 3 * z₀ : ℕ) : ZMod 16) = 2 * u := hcls _ (by omega)
  have hn4 : ((n / 4 : ℕ) : ℝ) = n / 4 := by
    rw [Nat.cast_div h4 (by norm_num)]
    norm_num
  by_cases h₀ : z₀ ∈ S
  · have h₄ : n - 3 * z₀ ∉ S := by
      intro h₄
      apply hnS
      have := S.add_mem (S.add_mem (S.add_mem h₀ h₀) h₀) h₄
      rwa [show z₀ + z₀ + z₀ + (n - 3 * z₀) = n by omega] at this
    have h := card_class_le_of_not_mem hXS hX hz₄c (by omega) (by omega) h₄
    have hz : ((n - 3 * z₀ : ℕ) : ℝ) ≤ n / 4 := by
      rw [← hn4]
      exact_mod_cast (by omega)
    linarith
  · have h := card_class_le_of_not_mem hXS hX hz₀c (by omega) (by omega) h₀
    have hz : (z₀ : ℝ) ≤ n / 4 + 16 := by
      rw [← hn4]
      exact_mod_cast (by omega)
    linarith

/-! ## The range -/

/-- Four copies of a set are its double of the double. -/
private theorem four_nsmul_eq {G : Type} [AddCommGroup G] [DecidableEq G] (C : Finset G) :
    (4 : ℕ) • C = (C + C) + (C + C) := by
  change (2 + 2 : ℕ) • C = _
  rw [add_nsmul, two_nsmul]

/-- Every multiple of a set containing zero contains zero. -/
private theorem zero_mem_nsmul {G : Type} [AddCommGroup G] [DecidableEq G] {C : Finset G}
    (hC : (0 : G) ∈ C) (k : ℕ) : (0 : G) ∈ k • C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨0, ih, 0, hC, zero_add 0⟩

/-- **Row 0 on `[19/240, 1/12]`**. On multiples of `60060`, a
submonoid omitting `n` whose least positive member has scale in `[19/240, 1/12]` has at most
`(1/30 + o(1)) n` positive members through `7n/30`. -/
theorem sevenRank_scaled : Range (19 / 240) (1 / 12) := by
  classical
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hexcess => ?_
  have hU := hP.le_atTop
  have ha : 0 < a := by linarith
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hx
  have hY : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  set E : ℕ → ℕ := fun n => ⌊(7 / 30 : ℝ) * n⌋₊ with hEdef
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hEle (n : ℕ) : (E n : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
  -- The last window `m₀ = Z_a(s)` and the short prefix `p = P (s - a) = Z_a(s - a)`.
  have hm₀ := projectedPrefixLimit U S P x a hP.toIsProfile hY E (7 / 30) hE
  have hzero : P (7 / 30 - a - a) = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
  have hsplit : P (7 / 30) = windowMass P a (7 / 30) + P (7 / 30 - a) := by
    unfold windowMass
    ring
  -- The fourfold of the full prefix in its actual stabilizer quotient.
  have hq₄ (n : ℕ) (hxS : x n ∈ S n) (hx0 : 0 < x n) (hnS : n ∉ S n)
      (hb : 4 * E n + 0 * E n + 1 ≤ n + x n) := word_quotient hxS hx0 hnS (by norm_num) hb
  choose! e he using hq₄
  have hgood₄ : ∀ᶠ n in U, x n ∈ S n ∧ 0 < x n ∧ n ∉ S n ∧ 4 * E n + 0 * E n + 1 ≤ n + x n ∧
      60060 ∣ n := by
    filter_upwards [hY.mem, hS, hP.omits, hU (eventually_ge_atTop 15)] with n hxn hSn hnS hn15
    refine ⟨hxn, hSn.2, hnS, ?_, hSn.1⟩
    have h15 : (15 : ℝ) ≤ n := by exact_mod_cast hn15
    have : ((4 * E n + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith [hEle n]
    have : 4 * E n + 1 ≤ n := by exact_mod_cast this
    omega
  -- A11: the order is eventually at least `64`.
  have h64 : ∀ᶠ n in U, 64 ≤ e n := by
    refine A11.fourFull_order_floor_eventually A11.fourFullWidthBound_row0 hP
      (hS.mono fun _ h => h.1) (by linarith) (by linarith) hY (by linarith) hexcess ?_
    filter_upwards [hgood₄] with n ⟨hxn, hx0, hnS, hb, _⟩
    obtain ⟨he0, hex, hap, hmiss, -⟩ := he n hxn hx0 hnS hb
    rw [zero_nsmul, add_zero, four_nsmul_eq] at hap hmiss
    exact ⟨he0, hex, hmiss, hap⟩
  -- The reflected double caps the last window at `33 a / 130`.
  have hm₀le : windowMass P a (7 / 30) ≤ 33 / 130 * a := by
    refine le_of_tendsto_of_tendsto hm₀ (hY.tendsto.const_mul (33 / 130)) ?_
    filter_upwards [hgood₄, h64, hU (eventually_gt_atTop 0)] with n ⟨hxn, hx0, hnS, hb, h60⟩
      h64n hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    obtain ⟨he0, -, hap, hmiss, -, hc₀, -⟩ := he n hxn hx0 hnS hb
    have : NeZero (e n) := ⟨he0.ne'⟩
    have hrefl := (Row0.mixed_ranks (even_iff_two_dvd.mpr (dvd_trans (by norm_num) h60))
      (zero_mem_rowResidues _ _ _) subset_rfl hap hmiss).2.2.2.1
    have h130 : 130 * (rowResidues (S n) (e n) (E n)).card ≤ 33 * e n := by omega
    have hk : 130 * (rowResidues (S n) (x n) (E n)).card * e n ≤ 33 * x n * e n :=
      calc 130 * (rowResidues (S n) (x n) (E n)).card * e n
          = 130 * ((rowResidues (S n) (x n) (E n)).card * e n) := by ring
        _ ≤ 130 * ((rowResidues (S n) (e n) (E n)).card * x n) :=
          Nat.mul_le_mul_left _ (hc₀ (by norm_num))
        _ = 130 * (rowResidues (S n) (e n) (E n)).card * x n := by ring
        _ ≤ 33 * e n * x n := Nat.mul_le_mul_right _ h130
        _ = 33 * x n * e n := by ring
    have hk' : ((130 * (rowResidues (S n) (x n) (E n)).card : ℕ) : ℝ) ≤ ((33 * x n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_mul_le_mul_right hk he0)
    push_cast at hk'
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn']
    linarith
  -- Seven short slots, trimmed to the budget `7 (s - a) ≤ 1 + a`.
  have hτ : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.mono (hU (eventually_gt_atTop 0)) fun n (hn : 0 < n) =>
      (div_self (Nat.cast_pos.mpr hn).ne').symm)
  obtain ⟨T, -, hTlim, hTbud, hTmono, hTcard⟩ := inwardTrim U S P x a (fun n => n) 1 7
    (fun _ => 7 / 30 - a) hP.toIsProfile hY hτ (by linarith) (fun _ => by linarith)
    (by rw [Fin.sum_const, nsmul_eq_mul]; push_cast; linarith)
  have hTeq (i : Fin 7) (n : ℕ) : T i n = T 0 n := le_antisymm (hTmono _ _ le_rfl n)
    (hTmono _ _ le_rfl n)
  have hp_lim : Tendsto (fun n => ((rowResidues (S n) (x n) (T 0 n)).card : ℝ) / n) U
      (𝓝 (windowMass P a (7 / 30 - a))) := hTcard 0
  have hpP : windowMass P a (7 / 30 - a) = P (7 / 30 - a) := by
    unfold windowMass
    rw [hzero, sub_zero]
  rw [hpP] at hp_lim
  -- The actual stabilizer quotient of the seven short slots.
  have hq₇ (n : ℕ) (hxS : x n ∈ S n) (hx0 : 0 < x n) (hnS : n ∉ S n)
      (hb : 7 * T 0 n + 0 * T 0 n + 1 ≤ n + x n) := word_quotient hxS hx0 hnS (by norm_num) hb
  choose! f hf using hq₇
  have hgood : ∀ᶠ n in U, x n ∈ S n ∧ 0 < x n ∧ n ∉ S n ∧ 7 * T 0 n + 0 * T 0 n + 1 ≤ n + x n ∧
      60060 ∣ n := by
    filter_upwards [hY.mem, hS, hP.omits, hTbud] with n hxn hSn hnS hb
    rw [Finset.sum_congr rfl fun i _ => hTeq i n, Fin.sum_const, smul_eq_mul] at hb
    have hb' : 7 * T 0 n + 1 ≤ n + x n := hb
    exact ⟨hxn, hSn.2, hnS, by omega, hSn.1⟩
  -- The bound on `P s` from a bound on the short prefix.
  have hclose (q : ℝ) (hq : P (7 / 30 - a) ≤ q) (hqa : 33 / 130 * a + q ≤ 1 / 30) : False := by
    linarith
  by_cases hbdd : ∃ M : ℕ, ∀ᶠ n in U, f n ≤ M
  · -- A fixed order `c` with `r` labels.
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨c, -, hc⟩ := boundedEventuallyConst U f M hM
    have hranks : ∀ᶠ n in U, 0 < c ∧ 7 * (rowResidues (S n) c (T 0 n)).card ≤ c + 5 ∧
        (n : ZMod c) ∉ 7 • rowResidues (S n) c (T 0 n) := by
      filter_upwards [hgood, hc] with n ⟨hxn, hx0, hnS, hb, _⟩ hcn
      obtain ⟨he0, -, -, hmiss, hrank, -⟩ := hf n hxn hx0 hnS hb
      rw [hcn] at he0 hmiss hrank
      rw [zero_nsmul, add_zero] at hmiss
      exact ⟨he0, by omega, hmiss⟩
    obtain ⟨r, -, hr⟩ := boundedEventuallyConst U (fun n => (rowResidues (S n) c (T 0 n)).card) c
      (hranks.mono fun n h => by omega)
    obtain ⟨n₀, ⟨hc0, hrank₀, hmiss₀⟩, hr₀, hxn₀, hx0₀, hnS₀, hb₀, h60₀⟩ :=
      (hranks.and (hr.and hgood)).exists
    have : NeZero c := ⟨hc0.ne'⟩
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
    -- A divisor of `60060` leaves no omitted target.
    have hdvd : ¬ c ∣ 60060 := fun hd => hmiss₀ (by
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hd h60₀)]
      exact zero_mem_nsmul (zero_mem_rowResidues _ _ _) 7)
    have hspan : Tendsto (fun n => ((T 0 n - x n : ℕ) : ℝ) / n) U (𝓝 (7 / 30 - a - a)) := by
      have hlim := ((hTlim 0).sub hY.tendsto).max (tendsto_const_nhds (x := (0 : ℝ)))
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ 7 / 30 - a - a)] at hlim
      refine hlim.congr fun n => ?_
      rw [natCast_sub_eq_max, ← max_div_div_right (Nat.cast_nonneg n), zero_div, sub_div]
    -- The members through `T` lie in `[x, T]` with labels in the short row.
    have hsub (n : ℕ) : Anchors.prefixMembers (S n) (T 0 n) ⊆ Finset.Icc (x n) (T 0 n) := by
      intro z hz
      obtain ⟨⟨hz1, hzT⟩, hzS⟩ := Anchors.mem_prefixMembers.mp hz
      exact Finset.mem_Icc.mpr ⟨Nat.sInf_le ⟨hz1, hzS⟩, hzT⟩
    have hlabels (n : ℕ) : ∀ z ∈ Anchors.prefixMembers (S n) (T 0 n),
        (z : ZMod c) ∈ rowResidues (S n) c (T 0 n) := fun z hz =>
      natCast_mem_rowResidues (Anchors.mem_prefixMembers.mp hz).2
        (Anchors.mem_prefixMembers.mp hz).1.2
    by_cases h17 : 17 * r ≤ 3 * c
    · -- The host count: `p ≤ r w / c ≤ 3 w / 17`.
      have hp_le : P (7 / 30 - a) ≤ r / c * (7 / 30 - a - a) := by
        have hlim : Tendsto (fun n => (r : ℝ) * (((T 0 n - x n : ℕ) : ℝ) / n / c + 1 / n)) U
            (𝓝 (r / c * (7 / 30 - a - a))) := by
          have := ((hspan.div_const (c : ℝ)).add
            ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hU)).const_mul (r : ℝ)
          rw [add_zero] at this
          convert this using 2
          ring
        refine le_of_tendsto_of_tendsto (profileAlongCutoffs U S P hP.toIsProfile _ _ (hTlim 0))
          hlim ?_
        filter_upwards [hr, hU (eventually_gt_atTop 0)] with n hrn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hcount := card_le_card_labels_mul (hsub n) (hlabels n) (zero_mem_rowResidues _ _ _)
        rw [Anchors.card_prefixMembers, hrn] at hcount
        have hdiv : (((T 0 n - x n) / c : ℕ) : ℝ) ≤ ((T 0 n - x n : ℕ) : ℝ) / c :=
          Nat.cast_div_le
        have hreal : (semigroupPrefixCard (S n) (T 0 n) : ℝ) ≤
            r * (((T 0 n - x n : ℕ) : ℝ) / c + 1) := by
          calc (semigroupPrefixCard (S n) (T 0 n) : ℝ)
              ≤ ((r * ((T 0 n - x n) / c + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
            _ ≤ _ := by
              push_cast
              exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        rw [div_le_iff₀ hn']
        calc (semigroupPrefixCard (S n) (T 0 n) : ℝ) ≤ r * (((T 0 n - x n : ℕ) : ℝ) / c + 1) :=
              hreal
          _ = r * (((T 0 n - x n : ℕ) : ℝ) / n / c + 1 / n) * n := by
            field_simp
      have h17' : (17 * r : ℝ) ≤ 3 * c := by exact_mod_cast h17
      have hrc : (r : ℝ) / c ≤ 3 / 17 := by
        rw [div_le_iff₀ hc']
        linarith
      exact hclose _ (hp_le.trans (mul_le_mul_of_nonneg_right hrc (by linarith)))
        (by linarith)
    -- The exception: order `16`, three labels, the target `8` and an odd label.
    have hm₀' : ((60060 * (n₀ / 60060) : ℕ) : ZMod c) ∉ 7 • rowResidues (S n₀) c (T 0 n₀) := by
      rwa [Nat.mul_div_cancel' h60₀]
    obtain ⟨rfl, hr3, -, -⟩ := Certificates.Row0SevenRank.sevenRank_exception hdvd
      (zero_mem_rowResidues _ _ _) hrank₀ hm₀' (by rw [hr₀]; omega)
    rw [hr₀] at hr3
    subst hr3
    have hev₁ : ∀ᶠ n in U, (x n : ℝ) / n + (T 0 n : ℝ) / n < 6 / 25 :=
      (hY.tendsto.add (hTlim 0)).eventually (gt_mem_nhds (by linarith))
    have hev₂ : ∀ᶠ n in U, 7 / 50 < (T 0 n : ℝ) / n :=
      (hTlim 0).eventually (lt_mem_nhds (by linarith))
    have hp_le : P (7 / 30 - a) ≤ (7 / 30 - a - a) / 8 + 1 / 128 - a / 16 := by
      have hlim : Tendsto (fun n => ((T 0 n - x n : ℕ) : ℝ) / n / 8 + 1 / 128 -
          (x n : ℝ) / n / 16 + 4 / (n : ℝ)) U
          (𝓝 ((7 / 30 - a - a) / 8 + 1 / 128 - a / 16)) := by
        have := (((hspan.div_const 8).add_const (1 / 128)).sub (hY.tendsto.div_const 16)).add
          ((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).mono_left hU)
        rwa [add_zero] at this
      refine le_of_tendsto_of_tendsto (profileAlongCutoffs U S P hP.toIsProfile _ _ (hTlim 0))
        hlim ?_
      filter_upwards [hranks, hr, hgood, hev₁, hev₂, hU (eventually_ge_atTop 4800)] with n
        ⟨_, hrank, hmiss⟩ hrn ⟨_, _, hnS, _, h60⟩ h₁ h₂ hn4800
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hm : ((60060 * (n / 60060) : ℕ) : ZMod 16) ∉ 7 • rowResidues (S n) 16 (T 0 n) := by
        rwa [Nat.mul_div_cancel' h60]
      obtain ⟨-, -, h16, u, huA, hu⟩ := Certificates.Row0SevenRank.sevenRank_exception hdvd
        (zero_mem_rowResidues _ _ _) hrank hm (by rw [hrn]; omega)
      rw [Nat.mul_div_cancel' h60] at h16
      have h4 : 4 ∣ n := dvd_trans (by norm_num) h60
      have hn4 : ((n / 4 : ℕ) : ℝ) = n / 4 := by
        rw [Nat.cast_div h4 (by norm_num)]
        norm_num
      have hn4800' : (4800 : ℝ) ≤ n := by exact_mod_cast hn4800
      have h₁' : (x n : ℝ) + T 0 n < 6 / 25 * n := by
        rw [← add_div, div_lt_iff₀ hn'] at h₁
        linarith
      have h₂' : 7 / 50 * (n : ℝ) < T 0 n := by rwa [lt_div_iff₀ hn'] at h₂
      have hxT : x n + T 0 n + 48 ≤ n / 4 := by
        have : ((x n + T 0 n + 48 : ℕ) : ℝ) < ((n / 4 : ℕ) : ℝ) := by
          rw [hn4]
          push_cast
          linarith
        exact_mod_cast this.le
      have hT : n / 4 + 16 ≤ 2 * T 0 n := by
        have : ((n / 4 + 16 : ℕ) : ℝ) < ((2 * T 0 n : ℕ) : ℝ) := by
          push_cast
          rw [hn4]
          linarith
        exact_mod_cast this.le
      have hXS : ∀ h ∈ Anchors.prefixMembers (S n) (T 0 n), h ∈ S n :=
        fun h hh => (Anchors.mem_prefixMembers.mp hh).2
      have hvac := card_class_le_sixteen hXS (hsub n) hnS h4 h16 hu hxT hT
      have hcount := card_le_of_labels (hsub n) (hlabels n) huA
      rw [Anchors.card_prefixMembers, hrn] at hcount
      have hcount' : (semigroupPrefixCard (S n) (T 0 n) : ℝ) ≤
          2 * ((((T 0 n - x n) / 16 : ℕ) : ℝ) + 1) +
            ((Anchors.prefixMembers (S n) (T 0 n)).filter
              (fun h : ℕ => (h : ZMod 16) = u)).card := by
        have : semigroupPrefixCard (S n) (T 0 n) ≤ 2 * ((T 0 n - x n) / 16 + 1) +
            ((Anchors.prefixMembers (S n) (T 0 n)).filter
              (fun h : ℕ => (h : ZMod 16) = u)).card := by omega
        exact_mod_cast this
      have hdiv : (((T 0 n - x n) / 16 : ℕ) : ℝ) ≤ ((T 0 n - x n : ℕ) : ℝ) / 16 :=
        Nat.cast_div_le
      have hrhs : (((T 0 n - x n : ℕ) : ℝ) / n / 8 + 1 / 128 - (x n : ℝ) / n / 16 + 4 / n) * n =
          ((T 0 n - x n : ℕ) : ℝ) / 8 + n / 128 - x n / 16 + 4 := by
        field_simp
      rw [div_le_iff₀ hn', hrhs]
      linarith
    exact hclose _ hp_le (by linarith)
  -- A growing order: `p ≤ a / 7`.
  push Not at hbdd
  have hgrow (M : ℕ) : ∀ᶠ n in U, M < f n := hbdd M
  have hp7 : P (7 / 30 - a) ≤ a / 7 := by
    have hM (M : ℕ) (hM0 : 0 < M) : P (7 / 30 - a) ≤ a * ((1 + 5 / M) / 7) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
      refine le_of_tendsto_of_tendsto hp_lim (hY.tendsto.mul_const ((1 + 5 / (M : ℝ)) / 7)) ?_
      filter_upwards [hgood, hgrow M, hU (eventually_gt_atTop 0)] with n
        ⟨hxn, hx0, hnS, hb, _⟩ hMn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      obtain ⟨-, -, -, -, hrank, hc₀, -⟩ := hf n hxn hx0 hnS hb
      have h₀ : ((rowResidues (S n) (x n) (T 0 n)).card : ℝ) * f n ≤
          (rowResidues (S n) (f n) (T 0 n)).card * x n := by exact_mod_cast hc₀ (by norm_num)
      have hrank' : 7 * ((rowResidues (S n) (f n) (T 0 n)).card : ℝ) ≤ f n + 5 := by
        have : ((7 * (rowResidues (S n) (f n) (T 0 n)).card : ℕ) : ℝ) ≤ ((f n + 5 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        push_cast at this
        linarith
      have heM : (M : ℝ) < f n := by exact_mod_cast hMn
      have hx' : (0 : ℝ) ≤ x n := Nat.cast_nonneg _
      have hfM : (f n : ℝ) + 5 ≤ (1 + 5 / M) * f n := by
        have : 5 / (M : ℝ) * M ≤ 5 / M * f n := mul_le_mul_of_nonneg_left heM.le (by positivity)
        rw [div_mul_cancel₀ _ hM'.ne'] at this
        linarith
      have hen : (0 : ℝ) < f n := by linarith
      have h₁ := mul_le_mul_of_nonneg_right hrank' hx'
      have h₂ := mul_le_mul_of_nonneg_right hfM hx'
      have hkey : 7 * ((rowResidues (S n) (x n) (T 0 n)).card : ℝ) * f n ≤
          (1 + 5 / M) * x n * f n := by
        linarith
      have hfin : 7 * ((rowResidues (S n) (x n) (T 0 n)).card : ℝ) ≤ (1 + 5 / M) * x n :=
        le_of_mul_le_mul_right hkey hen
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn']
      linarith
    refine ge_of_tendsto (f := fun M : ℕ => a * ((1 + 5 / (M : ℝ)) / 7)) ?_
      ((eventually_gt_atTop 0).mono fun M hM0 => hM M hM0)
    convert (((tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).const_add 1).div_const 7).const_mul
      a using 2
    ring
  exact hclose _ hp7 (by linarith)

end Erdos361.Row0Ranges
