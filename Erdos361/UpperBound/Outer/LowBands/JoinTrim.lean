module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Erdos361.UpperBound.SemigroupReduction
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The trim at the join

At the join `c = (k+3)B` of band `k`, with `B = 1/((k+1)(k+2))` and `t = ⌊(k+1)/2⌋`, let every
positive member of `S` be at least `(c - tB) n`, and let every positive integer below `t` divide
`n ∉ S`. Then the members through `c n` number at most `n B + 2`.

Suppose there are `N > n B + 2` of them, from `lo` to `hi`, with difference step `d`. Their
span is at most `t B n < t (N - 2)`, so `d < t` divides `n`, and Lev's parameter `κ` is below
`t`. With `α = hi + lo + d(N-2)` and `β = hi + lo - d(N-2)`, take the least multiple `h` of
`e = d / gcd(d, lo)` with `h α ≥ 2n`. Then `h ≥ k + 1 ≥ 2(κ+1)`, and the reciprocal gap below
`h` is at most `e B < d (N-2)/n`, so also `h β < 2n`. Lev's interval in `h` copies then holds
`n`, which lies in the class of `h lo` modulo `d`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- A sum of `h` members of a subset of `S` is in `S`. -/
private theorem mem_of_mem_nsmul {S : AddSubmonoid ℕ} {A : Finset ℕ} (hA : ∀ y ∈ A, y ∈ S)
    {h z : ℕ} (hz : z ∈ h • A) : z ∈ S := by
  classical
  induction h generalizing z with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hz
    exact hz ▸ S.zero_mem
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at hz
    obtain ⟨v, hv, w, hw, rfl⟩ := hz
    exact S.add_mem (ih hv) (hA w hw)

/-- Lev's endpoint is at most `κ + 1` times the excess of the length over `N - 2`. -/
private theorem levEndpoint_le {L m κ : ℕ} (hκ : 1 ≤ κ) (hlo : κ * m + 1 ≤ L)
    (hhi : L ≤ (κ + 1) * m) :
    κ * (2 * L - 2 - (κ + 1) * m) ≤ (κ + 1) * (L - m) := by
  have hκm : m ≤ κ * m := Nat.le_mul_of_pos_left m hκ
  have h2 : (κ + 1) * m ≤ 2 * (κ * m) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hm : (κ + 1) * m ≤ 2 * L - 2 := by omega
  have hLm : m ≤ L := by omega
  zify [hm, hLm, (by omega : 2 ≤ 2 * L)]
  have hκ' : (1 : ℤ) ≤ κ := by exact_mod_cast hκ
  have hhi' : (L : ℤ) ≤ (κ + 1) * m := by exact_mod_cast hhi
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ') (sub_nonneg.mpr hhi')]

/-- **Reciprocal gap.** Let `α > 0` and `β` satisfy `α ≤ 2 c n` and `β + 2 e n B < α`, at the
join `c = (k+3)B` with `(k+1)(k+2)B = 1` and `1 ≤ e ≤ k`. The least multiple `h` of `e` with
`h α ≥ 2n` is at least `k + 1` and has `h β < 2n`: either the previous multiple is at least
`k + 1`, and the gap `e/(h(h-e))` is at most `eB`, or `h ≤ k + e`, and
`(k + e)(k + 3 - e) ≤ (k + 1)(k + 2)`. -/
private theorem exists_gapArity {k e n α β : ℕ} {B c : ℝ} (he : 1 ≤ e) (hek : e ≤ k)
    (hB : 0 < B) (hBk : ((k : ℝ) + 1) * ((k : ℝ) + 2) * B = 1) (hc : c = ((k : ℝ) + 3) * B)
    (hn : 0 < n) (hα : 0 < α) (hαc : (α : ℝ) ≤ 2 * c * n)
    (hgap : (β : ℝ) + 2 * (e * n * B) < α) :
    ∃ h, e ∣ h ∧ k + 1 ≤ h ∧ 2 * n ≤ h * α ∧ h * β < 2 * n := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hexists : ∃ j, 2 * n ≤ e * j * α := ⟨2 * n, by
    have : 1 ≤ e * α := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    calc 2 * n = 2 * n * 1 := (Nat.mul_one _).symm
      _ ≤ 2 * n * (e * α) := Nat.mul_le_mul_left _ this
      _ = e * (2 * n) * α := by ring⟩
  obtain ⟨hj, hjmin⟩ := (Nat.find_eq_iff hexists).mp rfl
  set j := Nat.find hexists
  have hj0 : 1 ≤ j := by
    by_contra! h0
    rw [Nat.lt_one_iff.mp h0, Nat.mul_zero, Nat.zero_mul] at hj
    omega
  have hjR : (2 * n : ℝ) ≤ (e * j : ℕ) * α := by exact_mod_cast hj
  have hhk : k + 1 ≤ e * j := by
    have h₁ : (2 * n : ℝ) * 1 ≤ 2 * n * ((e * j : ℕ) * c) := by
      have := hjR.trans (mul_le_mul_of_nonneg_left hαc (Nat.cast_nonneg _))
      linarith
    have hhc : 1 ≤ ((e * j : ℕ) : ℝ) * c := le_of_mul_le_mul_left h₁ (by positivity)
    have hck : (k : ℝ) * c = 1 - 2 * B := by rw [hc]; linear_combination hBk
    by_contra! hlt
    have : ((e * j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    linarith [mul_le_mul_of_nonneg_right this hc0]
  refine ⟨e * j, Dvd.intro j rfl, hhk, hj, ?_⟩
  have hβ : (β : ℝ) < α - 2 * (e * n * B) := by linarith
  have hh0 : (0 : ℝ) < ((e * j : ℕ) : ℝ) := by exact_mod_cast (show 0 < e * j by omega)
  have hsplit : e * j = e * (j - 1) + e := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj0]
  suffices ((e * j : ℕ) : ℝ) * β < 2 * n by exact_mod_cast this
  rcases Nat.lt_or_ge (e * (j - 1)) (k + 1) with hsmall | hlarge
  · have hhe : ((e * j : ℕ) : ℝ) ≤ k + e := by
      have : e * j ≤ k + e := by omega
      exact_mod_cast this
    have hekR : (e : ℝ) ≤ k := by exact_mod_cast hek
    have hquad : ((k : ℝ) + e) * ((k : ℝ) + 3 - e) * B ≤ 1 := by
      rw [← hBk]
      apply mul_le_mul_of_nonneg_right _ hB.le
      have hint : (0 : ℝ) ≤ ((e : ℝ) - 1) * ((e : ℝ) - 2) := by
        rcases Nat.lt_or_ge e 2 with h1 | h2
        · rw [show e = 1 by omega]
          norm_num
        · have : (2 : ℝ) ≤ e := by exact_mod_cast h2
          exact mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hβc : (β : ℝ) < 2 * n * (((k : ℝ) + 3 - e) * B) := by
      have e₁ : 2 * n * (((k : ℝ) + 3 - e) * B) = 2 * c * n - 2 * (e * n * B) := by
        rw [hc]
        ring
      linarith
    have hpos : (0 : ℝ) ≤ 2 * n * (((k : ℝ) + 3 - e) * B) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) hB.le)
    calc ((e * j : ℕ) : ℝ) * β < ((e * j : ℕ) : ℝ) * (2 * n * (((k : ℝ) + 3 - e) * B)) :=
          mul_lt_mul_of_pos_left hβc hh0
      _ ≤ (k + e) * (2 * n * (((k : ℝ) + 3 - e) * B)) := mul_le_mul_of_nonneg_right hhe hpos
      _ = 2 * n * (((k : ℝ) + e) * ((k : ℝ) + 3 - e) * B) := by ring
      _ ≤ 2 * n * 1 := mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = 2 * n := mul_one _
  · have hprev : e * (j - 1) * α < 2 * n := Nat.lt_of_not_le (hjmin (j - 1) (by omega))
    have hprevR : ((e * (j - 1) : ℕ) : ℝ) * α < 2 * n := by exact_mod_cast hprev
    have hh'R : (k : ℝ) + 1 ≤ ((e * (j - 1) : ℕ) : ℝ) := by exact_mod_cast hlarge
    have hhR : ((e * j : ℕ) : ℝ) = ((e * (j - 1) : ℕ) : ℝ) + e := by exact_mod_cast hsplit
    set h' : ℝ := ((e * (j - 1) : ℕ) : ℝ)
    set h : ℝ := ((e * j : ℕ) : ℝ)
    have hh'0 : 0 < h' := by linarith
    have hprod : 1 ≤ h * h' * B := by
      rw [← hBk, hhR]
      apply mul_le_mul_of_nonneg_right _ hB.le
      nlinarith
    have h₁ : h' * (h * β) < h' * (h * α) - h' * h * (2 * (e * n * B)) := by
      have := mul_lt_mul_of_pos_left hβ (mul_pos hh'0 hh0)
      linarith
    have h₂ : h' * (h * α) < h * (2 * n) := by
      have := mul_lt_mul_of_pos_left hprevR hh0
      linarith
    have h₃ : 2 * (e * n) ≤ h' * h * (2 * (e * n * B)) := by
      have := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 * (e * n) by positivity)
      linarith
    have key : h' * (h * β) < h' * (2 * n) := by
      have : h * (2 * n) - 2 * (e * n) = h' * (2 * n) := by rw [hhR]; ring
      linarith
    exact lt_of_mul_lt_mul_left key hh'0.le

/-- **Join trim.** At the join of band `k`, if every positive member of `S` is at least
`(c - tB) n` with `t = ⌊(k+1)/2⌋`, and every positive integer below `t` divides `n ∉ S`, then
the members through `c n` number at most `n B + 2`. -/
theorem semigroupPrefixCard_le_joinTrim {k n : ℕ} {S : AddSubmonoid ℕ} (hk : 1 ≤ k)
    (hn : n ∉ S) (hdiv : ∀ i, 0 < i → i < (k + 1) / 2 → i ∣ n)
    (hmin : ∀ y ∈ S, 0 < y →
      (bandJoin k - (((k + 1) / 2 : ℕ) : ℝ) * bandBaseline k) * n ≤ y) :
    (semigroupPrefixCard S ⌊bandJoin k * n⌋₊ : ℝ) ≤ n * bandBaseline k + 2 := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hB : 0 < bandBaseline k := by unfold bandBaseline; positivity
  have hBk : ((k : ℝ) + 1) * ((k : ℝ) + 2) * bandBaseline k = 1 := by
    unfold bandBaseline
    field_simp
  have hc0 : 0 ≤ bandJoin k := by unfold bandJoin; positivity
  let A := (Finset.Icc 1 ⌊bandJoin k * n⌋₊).filter (· ∈ S)
  change (A.card : ℝ) ≤ n * bandBaseline k + 2
  by_contra! hbig
  have hER : (⌊bandJoin k * n⌋₊ : ℝ) ≤ bandJoin k * n := Nat.floor_le (by positivity)
  have hN3 : 3 ≤ A.card := by
    have : (2 : ℝ) < A.card := by linarith [mul_pos hnR hB]
    have : 2 < A.card := by exact_mod_cast this
    omega
  have hmR : (n : ℝ) * bandBaseline k < (A.card - 2 : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hloA : A.min' hAne ∈ A := A.min'_mem hAne
  have hhiA : A.max' hAne ∈ A := A.max'_mem hAne
  have hsub : A ⊆ Finset.Icc (A.min' hAne) (A.max' hAne) := fun y hy =>
    Finset.mem_Icc.mpr ⟨A.min'_le y hy, A.le_max' y hy⟩
  have hlohi : A.min' hAne ≤ A.max' hAne := A.min'_le _ hhiA
  obtain ⟨hlo1, -⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hloA).1
  obtain ⟨-, hhiE⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hhiA).1
  have hloS : A.min' hAne ∈ S := (Finset.mem_filter.mp hloA).2
  obtain ⟨hd, hdL, hNL, hκ1, hκlo, hκhi, hrep, -⟩ := Shared.levBlock hloA hhiA hsub hN3 rfl rfl
  generalize A.min' hAne = lo at *
  generalize A.max' hAne = hi at *
  generalize differenceStep A lo = d at *
  generalize (hi - lo) / d = L at *
  generalize hκdef : levParameter L A.card = κ at *
  generalize hmdef : A.card - 2 = m at *
  -- The span is at most `t B n < t m`, so the step and Lev's parameter are below `t`.
  set t := (k + 1) / 2 with ht
  have hloR : bandJoin k * n - t * bandBaseline k * n ≤ lo := by
    have := hmin lo hloS (by omega)
    linarith [show (bandJoin k - t * bandBaseline k) * n =
      bandJoin k * n - t * bandBaseline k * n by ring]
  have hhiR : (hi : ℝ) ≤ bandJoin k * n :=
    (by exact_mod_cast hhiE : (hi : ℝ) ≤ ⌊bandJoin k * n⌋₊).trans hER
  have hspan : ((hi - lo : ℕ) : ℝ) < t * m := by
    rw [Nat.cast_sub hlohi]
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have := mul_lt_mul_of_pos_left hmR ht0
    linarith [show (t : ℝ) * bandBaseline k * n = t * (n * bandBaseline k) by ring]
  have hLspan : L ≤ hi - lo := by rw [← hdL]; exact Nat.le_mul_of_pos_left _ hd
  have hdm : d * m < t * m := by
    have h₁ : d * m ≤ hi - lo := by rw [← hdL]; exact Nat.mul_le_mul_left _ (by omega)
    have : ((d * m : ℕ) : ℝ) < t * m :=
      (by exact_mod_cast h₁ : ((d * m : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ)).trans_lt hspan
    exact_mod_cast this
  have hκm : κ * m < t * m := by
    have : ((κ * m : ℕ) : ℝ) < t * m :=
      (by exact_mod_cast (show κ * m ≤ hi - lo by omega) :
        ((κ * m : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ)).trans_lt hspan
    exact_mod_cast this
  have hdt : d < t := Nat.lt_of_mul_lt_mul_right hdm
  have hκt : κ < t := Nat.lt_of_mul_lt_mul_right hκm
  have hdn : d ∣ n := hdiv d hd hdt
  -- The arities in the class of `n` are the multiples of `e = d / gcd(d, lo)`.
  have hg : 0 < Nat.gcd d lo := Nat.gcd_pos_of_pos_left _ hd
  have he : 0 < d / Nat.gcd d lo := Nat.div_pos (Nat.gcd_le_left _ hd) hg
  have hed : d / Nat.gcd d lo ≤ d := Nat.div_le_self d _
  have hdel : d ∣ d / Nat.gcd d lo * lo := by
    obtain ⟨d', hd'⟩ := Nat.gcd_dvd_left d lo
    obtain ⟨l', hl'⟩ := Nat.gcd_dvd_right d lo
    generalize Nat.gcd d lo = g at *
    refine ⟨l', ?_⟩
    conv_lhs => rw [hl']
    rw [show d / g = d' by rw [hd']; exact Nat.mul_div_cancel_left d' hg, hd']
    ring
  generalize d / Nat.gcd d lo = e at *
  -- The arity from the reciprocal gap.
  have hdmL : d * m + d ≤ hi - lo := by
    rw [← hdL, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hαc : ((hi + lo + d * m : ℕ) : ℝ) ≤ 2 * bandJoin k * n := by
    have : hi + lo + d * m ≤ 2 * hi := by omega
    have : ((hi + lo + d * m : ℕ) : ℝ) ≤ 2 * hi := by exact_mod_cast this
    linarith
  have hgap :
      ((hi + lo - d * m : ℕ) : ℝ) + 2 * (e * n * bandBaseline k) < (hi + lo + d * m : ℕ) := by
    have hdmR : (e : ℝ) * n * bandBaseline k < d * m := by
      calc (e : ℝ) * n * bandBaseline k = e * (n * bandBaseline k) := by ring
        _ < e * m := mul_lt_mul_of_pos_left hmR (by exact_mod_cast he)
        _ ≤ d * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hed) (Nat.cast_nonneg m)
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  obtain ⟨h, ⟨j, rfl⟩, hhk, hup, hdown⟩ := exists_gapArity (k := k) he
    (by omega) hB hBk rfl hn0 (by omega) hαc hgap
  have hκh : 2 * κ + 2 ≤ e * j := by omega
  -- Lev's endpoint is covered by the half-excess of `h` copies.
  have hmL : m ≤ L := (Nat.le_mul_of_pos_left m hκ1).trans (by omega)
  have hγ : 2 * (d * levEndpoint L A.card) ≤ e * j * (hi - lo - d * m) := by
    have hγeq : levEndpoint L A.card = κ * (2 * L - 2 - (κ + 1) * m) := by
      unfold levEndpoint
      rw [hκdef, hmdef]
    have h₂ : d * (L - m) + d * m = d * L := by rw [← Nat.mul_add, Nat.sub_add_cancel hmL]
    rw [hγeq, show hi - lo - d * m = d * (L - m) by omega]
    calc 2 * (d * (κ * (2 * L - 2 - (κ + 1) * m))) ≤ 2 * (d * ((κ + 1) * (L - m))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (levEndpoint_le hκ1 hκlo hκhi))
      _ = (2 * κ + 2) * (d * (L - m)) := by ring
      _ ≤ e * j * (d * (L - m)) := Nat.mul_le_mul_right _ hκh
  -- Lev's interval in `h` copies holds `n`, in the class of `h lo` modulo `d`.
  have hcls : ((n : ℕ) : ZMod d) = ((e * j : ℕ) : ZMod d) * (lo : ZMod d) := by
    have hdh : d ∣ e * j * lo := by
      rw [Nat.mul_right_comm]
      exact Dvd.dvd.mul_right hdel j
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdn, ← Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdh]
  have hlow : e * j * lo + d * levEndpoint L A.card ≤ n := by
    have hsplit : e * j * (hi + lo - d * m) = e * j * (hi - lo - d * m) + 2 * (e * j * lo) := by
      rw [show hi + lo - d * m = (hi - lo - d * m) + 2 * lo by omega]
      ring
    omega
  have hhigh : n + d * levEndpoint L A.card ≤ e * j * hi := by
    have hsum : e * j * (hi + lo + d * m) + e * j * (hi - lo - d * m) = 2 * (e * j * hi) := by
      rw [← Nat.mul_add, show hi + lo + d * m + (hi - lo - d * m) = 2 * hi by omega]
      ring
    omega
  exact hn (mem_of_mem_nsmul (fun y hy => (Finset.mem_filter.mp hy).2)
    (hrep (e * j) (by omega) n hcls hlow hhigh))

end Erdos361
