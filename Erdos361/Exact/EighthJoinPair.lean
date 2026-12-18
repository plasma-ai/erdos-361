module

public import Erdos361.Exact.EighthJoinPairRank
import Erdos361.Exact.EighthJoinPairOrders
import Erdos361.UpperBound.Rows.T7.DenseZero
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The pair cap at equality on multiples of 4620 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- Rounding down preserves every small-order row. The rational
certificate has enough slack to lose 1/10000 in the total mass. -/
private theorem eighth_join_orders_real (e : ℕ) (he : e ∈ ({9, 11, 13} : Finset ℕ))
    (C Q : Finset (ZMod e)) (μ : ZMod e → ℝ) (h0C : (0 : ZMod e) ∈ C) (hC : 2 * C.card + 1 = e)
    (hCb : Disjoint C (C.image (fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c)))
    (hQb : Disjoint Q (C.image (fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c)))
    (hQ0 : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ 23 / 60 - 1 / 24)
    (hd11 : e = 11 → μ 0 ≤ 4 / 15) (hd13 : e = 13 → μ 0 ≤ 19 / 60)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - ∑ i, w i ∈ C →
      ∑ i, μ (w i) ≤ k * (23 / 60) - 1 + 11 / 24)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) →
      μ 0 + ∑ i, μ (w i) ≤ 23 / 60 + max 0 ((k : ℝ) * (23 / 60) - 1) + max 0 (11 / 24 - 23 / 60))
    (hiv : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) → (∃ i, w i ∈ C) →
      ∑ i, μ (w i) ≤ k * (23 / 60) - 1 + max 0 (11 / 24 - 23 / 60) +
        max 0 (1 - ((k : ℝ) - 1) * (23 / 60) - 1 / 24)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e < 1 / 12 := by
  have he1 : (1 : ℝ) ≤ e := by
    have : 1 ≤ e := by simp only [Finset.mem_insert, Finset.mem_singleton] at he; omega
    exact_mod_cast this
  set ε' : ℝ := 1 / (10000 * (Q.card + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hround (r : ZMod e) : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ μ r ∧ μ r < q + ε' := by
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show μ r - ε' < μ r by linarith)
    refine ⟨max q 0, le_max_right _ _, ?_, ?_⟩
    · rw [Rat.cast_max, Rat.cast_zero]
      exact max_le h₂.le (hμ r)
    · rw [Rat.cast_max]
      linarith [le_max_left (q : ℝ) ((0 : ℚ) : ℝ)]
  choose q hq0 hqle hqlt using hround
  have hsum {k : ℕ} (w : Fin k → ZMod e) : ∑ i, (q (w i) : ℝ) ≤ ∑ i, μ (w i) :=
    Finset.sum_le_sum fun i _ => hqle (w i)
  have hcert := eighth_join_pair_orders e he C Q q h0C hC hCb hQb hQ0 hq0
    ⟨fun r hr => (Rat.cast_le (K := ℝ)).mp (by push_cast; exact (hqle r).trans (hP r hr)),
      fun h => (Rat.cast_le (K := ℝ)).mp (by push_cast; exact (hqle 0).trans (hd11 h)),
      fun h => (Rat.cast_le (K := ℝ)).mp (by push_cast; exact (hqle 0).trans (hd13 h)),
      fun k w hk hk8 hw hwC => (Rat.cast_le (K := ℝ)).mp (by
        push_cast
        exact (hsum w).trans (hii k w hk hk8 hw hwC)),
      fun k w hk hk8 hw hwb => (Rat.cast_le (K := ℝ)).mp (by
        push_cast
        exact (add_le_add (hqle 0) (hsum w)).trans (hiii k w hk hk8 hw hwb)),
      fun k w hk hk8 hw hwb hwC => (Rat.cast_le (K := ℝ)).mp (by
        push_cast
        exact (hsum w).trans (hiv k w hk hk8 hw hwb hwC))⟩
  have hcertR : ((q 0 : ℝ) + ∑ r ∈ Q, (q r : ℝ)) / e ≤ 83 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).mpr hcert
    push_cast at this
    exact this
  have herr : μ 0 + ∑ r ∈ Q, μ r ≤ (q 0 : ℝ) + ∑ r ∈ Q, (q r : ℝ) + (Q.card + 1) * ε' := by
    have h₁ : ∑ r ∈ Q, μ r ≤ ∑ r ∈ Q, ((q r : ℝ) + ε') :=
      Finset.sum_le_sum fun r _ => (hqlt r).le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h₁
    linarith [hqlt 0]
  have hcost : (Q.card + 1) * ε' = 1 / 10000 := by
    rw [hε']
    field_simp
  have he0 : (0 : ℝ) < e := by linarith
  rw [hcost] at herr
  rw [div_le_iff₀ he0] at hcertR
  rw [div_lt_iff₀ he0]
  linarith only [herr, hcertR, he1]

/-- A violation produces an odd quotient with a half-set of full tails.
The small orders and the higher ranks both force a strict loss of mass. -/
theorem eighth_join_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (ha : 1 / 24 ≤ a)
    (hf : EighthJoinFree U S) : LongThirdCap U S P := by
  classical
  intro y Y hy u v hu hv hbud
  by_contra! hgt
  have hP := D.hP
  have hH := D.hm
  have h420 : ∀ᶠ n in U, 420 ∣ n := D.hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  -- Saturation and tails.
  obtain ⟨e, b, C, θ, heodd, -, hb0, h0C, hCcard, hbC, hθ, hb, htail⟩ :=
    pairSaturation U S P a y Y u v (windowMass P Y u + windowMass P Y v - Y / 2) hP
      (h420.mono fun n h => (by norm_num : 2 ∣ 420).trans h) hy hu hv hbud (by ring)
      (by linarith)
  have hbCC (c₁ c₂ : ZMod e) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) : c₁ + c₂ ≠ b := fun h =>
    hbC (Finset.mem_add.mpr ⟨c₁, h₁, c₂, h₂, h⟩)
  have he1 : 1 ≤ e := heodd.pos
  have : NeZero e := ⟨heodd.pos.ne'⟩
  -- The scale lies in `[1/24, min(Y, 23/60)]`.
  have hYa : a ≤ Y := by
    refine le_of_eventually_le_div hP.scale hy.tendsto ?_
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hyS hyn
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    have : leastPositive (S n) ≤ y n := Nat.sInf_le ⟨hy0, hyS⟩
    exact_mod_cast this
  have has : a ≤ 23 / 60 := by
    by_contra h
    push Not at h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (23 / 60) h.le
    linarith
  have hnodvd : ¬ e ∣ 4620 := by
    intro h
    obtain ⟨n, hn, hbn⟩ := (D.hS.and hb).exists
    apply hb0
    rw [← hbn, ZMod.natCast_eq_zero_iff]
    exact h.trans hn.1
  have he105 : ¬ e ∣ 105 := fun h => hnodvd (h.trans (by decide))
  have htail' : ∀ᶠ n in (U : Filter ℕ), ∀ z : ℕ, (z : ZMod e) ∈ C →
      (11 / 24 : ℝ) * n + θ n ≤ z → z ∈ S n := by
    filter_upwards [htail] with n ht z hz hzh
    exact ht z hz ((add_le_add_left (mul_le_mul_of_nonneg_right
      (show 1 / 2 - Y ≤ 11 / 24 by linarith) (Nat.cast_nonneg (α := ℝ) n)) _).trans hzh)
  rcases lt_or_ge e 17 with h17 | h17
  swap
  · refine eighth_join_pair_rank D ha heodd h17 he105 hb h0C hCcard hbC ?_
    intro c hc
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail'] with n hn z hz hbound
    exact hn z (by rw [hz]; exact hc) hbound.le
  -- The label masses and their rows.
  obtain ⟨μ, lam, hprofile⟩ := exists_labelProfile U (S := S) (s := 23 / 60) (by norm_num) e
  have hμ0 := labelMass_nonneg hprofile
  have hμ := hprofile.mass
  obtain ⟨hempty, hpack, hii, hiii, hiv⟩ := pairCapRows U S P a (23 / 60) (11 / 24) e b C θ μ
    hP he1 (by norm_num) (by linarith) (by linarith) has h0C hθ hb htail' hμ
  have hPs : P (23 / 60) * e = ∑ r, μ r := by
    rw [sum_labelMass hP.toIsProfile hprofile, mul_comm]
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
  have hfinal : (μ 0 + ∑ r ∈ L, μ r) / e < 1 / 12 := by
    have hsmall : ∀ e' < 17, e' % 2 = 1 → ¬ e' ∣ 105 → e' = 9 ∨ e' = 11 ∨ e' = 13 := by decide
    have he3 : e ∈ ({9, 11, 13} : Finset ℕ) := by
      have := hsmall e h17 (Nat.odd_iff.mp heodd) he105
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit e he3 b hb0 fun he9 => by
      obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
      obtain ⟨m, rfl⟩ : 3 ∣ n := (by norm_num : 3 ∣ 420).trans hn
      exact ⟨m, by rw [← hbn]; push_cast; ring⟩
    have hu'u : u' * u = 1 := by rw [mul_comm]; exact huu
    have hcancel (x : ZMod e) : u' * (u * x) = x := by rw [← mul_assoc, hu'u, one_mul]
    have hinj : Function.Injective (fun x : ZMod e => u * x) := fun x x' h => by
      rw [← hcancel x, ← hcancel x']
      exact congrArg (u' * ·) h
    have hu'b : u' * (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) = b := by
      rw [← hub, hcancel]
    -- The image word `w'` has preimage `u' w'`.
    have hpre {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ∈ L.image (fun x => u * x))
        (i : Fin k) : u' * w i ∈ L := by
      obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp (hw i)
      rw [← hpw, hcancel]
      exact hp
    have hsumw {k : ℕ} (w : Fin k → ZMod e)
        (hwb : ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e))) :
        ∑ i, u' * w i = b := by
      rw [← Finset.mul_sum, hwb, hu'b]
    have hdense (h13 : e = 13) : μ 0 ≤ 19 / 60 := by
      have hno : ¬ LabelTail U S e 0 (2 / 15) := by rw [h13]; exact hf.2.2
      exact (T7.labelMass_zero_le hP he1 (by norm_num) has hprofile hno).trans
        (max_le (by norm_num) (by linarith))
    have hcert := eighth_join_orders_real e he3 (C.image (fun x => u * x))
      (L.image (fun x => u * x)) (fun x => μ (u' * x))
      (Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩)
      (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard)
      (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
        obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hy'
        apply hbCC c₁ c₂ hc₁ hc₂
        have := congrArg (u' * ·) hxy
        simp only [mul_sub, hu'b, hcancel] at this
        rw [← this]
        ring)
      (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy'
        apply hLb c hc
        have := congrArg (u' * ·) hxy
        simp only [mul_sub, hu'b, hcancel] at this
        rw [this]
        exact hp)
      (fun h0 => by
        obtain ⟨p, hp, hp0⟩ := Finset.mem_image.mp h0
        have := congrArg (u' * ·) hp0
        simp only [hcancel, mul_zero] at this
        exact (hmemL.mp hp).1 this)
      (fun x => hμ0 _)
      (fun x _ => by linarith [hpack (u' * x)])
      (fun h11 => (hnodvd (by rw [h11]; decide)).elim)
      (fun h13 => by rw [mul_zero]; exact hdense h13)
      (fun k w hk _ hw hwC => by
        have hC' : b - ∑ i, u' * w i ∈ C := by
          obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hwC
          have := congrArg (u' * ·) hcw
          simp only [mul_sub, hu'b, hcancel, Finset.mul_sum] at this
          rw [← this]
          exact hc
        exact hii k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) hC')
      (fun k w hk _ hw hwb => by
        have := hiii k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) (hsumw w hwb)
        rw [mul_zero]
        exact this)
      (fun k w hk _ hw hwb hwC => by
        obtain ⟨i, hi⟩ := hwC
        have hiC : u' * w i ∈ C := by
          obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hi
          rw [← hcw, hcancel]
          exact hc
        have := hiv k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) (hsumw w hwb)
          ⟨i, hiC⟩
        have hm₂ : max 0 (1 - ((k : ℝ) - 1) * (23 / 60) - a) ≤
            max 0 (1 - ((k : ℝ) - 1) * (23 / 60) - 1 / 24) :=
          max_le_max le_rfl (by linarith)
        linarith)
    rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hcert
    simp only [hcancel] at hcert
    exact hcert
  have hPeq : P (23 / 60) = (μ 0 + ∑ r ∈ L, μ r) / e := by
    rw [← hsumL, ← hPs]
    field_simp
  linarith

end Erdos361.Reciprocal
