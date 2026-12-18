module

public import Erdos361.Exact.ElevenExtendWord
import Erdos361.UpperBound.General.JoinStrips
import all Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reversed pairs at the order-eleven extension

Split the k windows into blocks of lengths m + e, k - 2m - e and m.
The first block costs at most its length times the largest mass.
Reverse the other two blocks, using two copies of each middle pair
and four of each final pair in a word with the top window. If two
middle pairs exceed the budget, set e = 1 to shift that block.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

private theorem tiny_block (h : ElevenScale P a s a) (hlo : k * a ≤ s)
    {b l d : ℕ} (hb : b + l ≤ k)
    (hw : s + d * (2 * s - (2 * (b : ℝ) + l - 1) * a) ≤ 1 + a) :
    2 * (d : ℝ) * (∑ i ∈ Finset.range l, elevenZ P s a (b + i)) ≤
      l * (a - elevenZ P s a 0) := by
  have hp (i : ℕ) (hi : i ∈ Finset.range l) :
      (d : ℝ) * (elevenZ P s a (b + i) + elevenZ P s a (b + (l - 1 - i))) ≤
        a - elevenZ P s a 0 := by
    have := Finset.mem_range.mp hi
    have hw' : s + (d * (s - ((b + i : ℕ) : ℝ) * a) +
        d * (s - ((b + (l - 1 - i) : ℕ) : ℝ) * a)) ≤ 1 + a := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_one]
      linarith only [hw]
    have hword := h.word (List.replicate d (b + i) ++ List.replicate d (b + (l - 1 - i)))
      (by simpa only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        nsmul_eq_mul] using hw') (by
        intro x hx
        have hxk : x ≤ k := by
          rcases List.mem_append.mp hx with hx | hx <;> rw [List.eq_of_mem_replicate hx] <;> omega
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxk) h.pos.le).trans hlo)
    rw [List.map_append, List.map_replicate, List.map_replicate, List.sum_append,
      List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul] at hword
    linarith only [hword]
  have hsum := Finset.sum_le_sum hp
  have hrev := Finset.sum_range_reflect (fun i => elevenZ P s a (b + i)) l
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  linarith only [hsum]

private theorem tiny_blocks (h : ElevenScale P a s a) (hlo : k * a ≤ s)
    (hhi : s ≤ k * a + a) {e m : ℕ} (hm : 2 * m + e ≤ k)
    (hw : 5 * s ≤ 1 + (2 * (k : ℝ) + 2 * e - 1) * a)
    (hf : 9 * s ≤ 1 + (8 * (k : ℝ) - 4 * m - 3) * a) :
    8 * (s - 1 / 4) ≤ 8 * ((m : ℝ) + e) * elevenZ P s a 0 +
      (2 * (k : ℝ) - 3 * m - 2 * e) * (a - elevenZ P s a 0) := by
  have hfirst : (∑ i ∈ Finset.range (m + e), elevenZ P s a i) ≤
      ((m : ℝ) + e) * elevenZ P s a 0 := by
    have hle := Finset.sum_le_sum (s := Finset.range (m + e))
      (fun i _ => h.dec (Nat.zero_le i))
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add] at hle
  have hmid := tiny_block h hlo (b := m + e) (l := k - (2 * m + e)) (d := 2)
    (by omega) (by
      rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      norm_num
      linarith only [hw])
  rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hmid
  have hlast := tiny_block h hlo (b := k - m) (l := m) (d := 4)
    (by omega) (by rw [Nat.cast_sub (by omega)]; norm_num; linarith only [hf])
  have hsum := h.total k hhi
  rw [show k = (m + e + (k - (2 * m + e))) + m by omega,
    Finset.sum_range_add, Finset.sum_range_add,
    show m + e + (k - (2 * m + e)) = k - m by omega] at hsum
  norm_num at hmid hlast
  linarith only [hfirst, hmid, hlast, hsum]

private theorem tiny_shift (h : ElevenScale P a s a) (hk : 7 ≤ k)
    (hlo : k * a ≤ s) (hhi : s ≤ k * a + a) (hu : s ≤ 4 / 13)
    {e : ℕ} (he : e ≤ 1) (hw : 5 * s ≤ 1 + (2 * (k : ℝ) + 2 * e - 1) * a)
    (hmass : (2 * (k : ℝ) + e) * a < 11 * (s - 1 / 4)) : False := by
  let m := (2 * k + 10 - 10 * e) / 11
  have hm : 2 * m + e ≤ k := by unfold m; omega
  have hf : 9 * s ≤ 1 + (8 * (k : ℝ) - 4 * m - 3) * a := by
    by_cases hx : k = 7 ∧ e = 0
    · obtain ⟨rfl, rfl⟩ := hx
      norm_num [m] at hw hmass ⊢
      linarith only [hw, hmass]
    have hc : 16 * (m : ℝ) + 35 ≤ 9 * k := by
      exact_mod_cast (show 16 * m + 35 ≤ 9 * k by unfold m; omega)
    linarith only [mul_le_mul_of_nonneg_right hc h.pos.le, hhi, hu]
  have h₀ := tiny_blocks h hlo hhi (m := 0) (by omega) hw
    (by rw [Nat.cast_zero]; linarith only [hf, mul_nonneg (Nat.cast_nonneg m) h.pos.le])
  rw [Nat.cast_zero] at h₀
  have hq : 11 * elevenZ P s a 0 < 3 * a := by
    have hpos : 0 < (k : ℝ) - 5 * e := sub_pos.mpr (by
      exact_mod_cast (show 5 * e < k by omega))
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [h₀, hmass]
  have hc : 2 * (k : ℝ) ≤ 11 * m + 10 * e := by
    exact_mod_cast (show 2 * k ≤ 11 * m + 10 * e by unfold m; omega)
  have h₁ := tiny_blocks h hlo hhi hm hw hf
  linarith only [h₁, hmass, mul_le_mul_of_nonneg_left hq.le (sub_nonneg.mpr hc)]

private theorem tiny_positive (h : ElevenScale P a s a) (hl : 11 / 36 < s)
    (hu : s ≤ 4 / 13) (hb : 7 * a ≤ s) : False := by
  let k := ⌊s / a⌋₊
  have hk : 7 ≤ k := Nat.le_floor ((le_div_iff₀ h.pos).mpr (by norm_num; exact hb))
  have hlo : (k : ℝ) * a ≤ s :=
    (le_div_iff₀ h.pos).mp (Nat.floor_le (div_nonneg (by linarith) h.pos.le))
  have hhi : s ≤ (k : ℝ) * a + a := by
    have hle : s < (k + 1 : ℝ) * a := (div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one _)
    linarith only [hle]
  rcases le_or_gt (5 * s) (1 + (2 * (k : ℝ) - 1) * a) with hw | hw
  · exact tiny_shift h hk hlo hhi hu (e := 0) (by decide)
      (by simpa using hw) (by rw [Nat.cast_zero]; linarith only [hl, hlo])
  have hk' : 7 * a ≤ (k : ℝ) * a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h.pos.le
  exact tiny_shift h hk hlo hhi hu (e := 1) le_rfl
    (by rw [Nat.cast_one]; linarith only [hu, hk', hhi])
    (by rw [Nat.cast_one]; linarith only [hl, hk', hw])

/-- A full terminal interval is incompatible with seven or more
whole windows of the minimum scale. At zero scale use six equal
windows of period 3/56 instead. -/
theorem eleven_extend_tiny {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {t : ℝ}
    (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 11 / 36 ≤ t) (ht : t < s) (hu : s ≤ 4 / 13)
    (htail : P s - P t = s - t) (hm : P s = s - 1 / 4)
    (ha : 0 ≤ a) (hb : 7 * a ≤ s) : False := by
  have h420 := hS.mono fun _ hn => hn.1
  have hx := hS.mono fun _ hn => hn.2
  rcases ha.eq_or_lt with he | ha
  · subst a
    obtain ⟨y, hy⟩ := T7.exists_period_of_zero hP hx (r := 3 / 56) (by norm_num)
    have h := eleven_scale hP h420 (by linarith) ht (by linarith) htail hm hy
    have hsum := h.total 6 (by norm_num; linarith)
    have hword := h.word [1, 2, 3, 4, 5] (by norm_num; linarith)
      (by norm_num [List.forall_mem_cons]; split_ands <;> linarith)
    norm_num [Finset.sum_range_succ] at hsum hword
    linarith
  have hy : IsActualPeriod U S (fun n => leastPositive (S n)) a :=
    ⟨hx.mono (fun _ hn => leastPositive_mem_of_pos hn), hP.scale, ha⟩
  exact tiny_positive (eleven_scale hP h420 (by linarith) ht (by linarith) htail hm hy)
    (hl.trans_lt ht) hu hb

end Erdos361.Reciprocal
