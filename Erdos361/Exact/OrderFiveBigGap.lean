module

public import Erdos361.Exact.OrderFiveRank
import all Erdos361.Exact.OrderFiveRank
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Rows.Row10.RankProfile
import Erdos361.Certificates.Ranks.LargeRow10
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# A saturated pair whose tail starts above the order-five cutoff

The zero class loses at least the minimum scale. This costs strictly
more than three times the gap between the cutoff and the tail.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row10

private theorem order_five_gap_strict {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} {b : ZMod 5} (hP : StandingProfile U S P a)
    (hl : 9 / 22 ≤ c) (ha : 2 / 25 < a) (hg : a < 1 / 2 - c) (hb' : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 5) = b) (htail : LabelTail U S 5 0 (1 / 2 - a)) :
    P c < (2 * c - 1 / 4) / 5 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc₀ : 0 ≤ c := by linarith
  have hac : a ≤ c := by linarith
  have hC : 0 ≤ 1 / 2 - a := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hc₀ 5
  let D := max 0 (1 / 2 - a - c)
  have hD : 0 ≤ D := le_max_left _ _
  have hDa : 3 * D < a := by dsimp [D]; rw [max_def]; split <;> linarith
  let w := c - μ 0
  have hw : a ≤ w := by
    have h := labelMass_le_width (by decide : 0 < 5) hP hc₀ hL 0
    rw [max_eq_right (sub_nonneg.mpr hac)] at h
    dsimp [w]; linarith
  let t := -b
  let M (i : ZMod 5) := μ (t * i)
  have h4 : t * 4 = b := by fin_cases b <;> rfl
  have hM4 : M 4 = 0 := by
    have h₀ := labelMass_zero_of_complementTail hP hc₀ (by linarith) (by linarith) hb hL htail
    simpa [M, h4] using h₀
  have htotal := sum_labelMass hP.toIsProfile hL
  have hmAll : (∑ i : ZMod 5, M i) = ∑ i : ZMod 5, μ i :=
    Equiv.sum_comp (Equiv.mulLeft₀ t (neg_ne_zero.mpr hb')) μ
  change (∑ i : Fin 5, M i) = _ at hmAll
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one] at hmAll
  change M 0 + (M 1 + (M 2 + (M 3 + M 4))) = _ at hmAll
  rw [hM4] at hmAll
  have hM0 : M 0 = μ 0 := by simp [M]
  have hrepeat (k : ℕ) (r : ZMod 5) (hk : 1 ≤ k) (hμ : 0 < M r) (hkr : k • r = 4) :
      μ 0 + k * M r ≤ c + max 0 ((k : ℝ) * c - 1) + D := by
    have hksum : (∑ _ : Fin k, t * r) = b := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [nsmul_eq_mul] at hkr
      calc (k : ZMod 5) * (t * r) = t * ((k : ZMod 5) * r) := by ring
           _ = b := by rw [hkr, h4]
    have hcost : LabelCost U S 5 (b - ∑ _ : Fin k, t * r) 0 := by
      rw [hksum, sub_self]
      exact labelCost_zero 5
    have h := labelDeficitRow Shared.sumsetGrowth hP hL hc₀ (by decide) hb hk
      (fun _ : Fin k => t * r) (fun _ => hμ) (by norm_num : (0 : ℝ) < 1) hcost htail
    simpa [nsmul_eq_mul, D, M] using h
  have h2 : 2 * M 2 ≤ w + D := by
    by_cases hp : 0 < M 2
    · have h := hrepeat 2 2 (by decide) hp (by decide)
      norm_num at h
      rw [max_eq_left (by linarith : 2 * c - 1 ≤ 0)] at h
      dsimp [w]; linarith
    · dsimp [w] at hw ⊢; linarith
  have h2tail : M 2 ≤ c - 1 / 4 - a / 2 := by
    by_cases hp : 0 < M 2
    · have hsum : (∑ _ : Fin 2, t * 2) = b := by
        rw [Fin.sum_univ_two]; dsimp [t]; fin_cases b <;> rfl
      have ht : LabelTail U S 5 (b - ∑ _ : Fin 2, t * 2) (1 / 2 - a) := by
        rwa [hsum, sub_self]
      have h := labelTailRow hP hL hc₀ (by decide) hb (fun _ : Fin 2 => t * 2)
        (fun _ => hp) hC ht
      simp only [Fin.sum_univ_two] at h
      change M 2 + M 2 ≤ _ at h
      norm_num at h
      linarith
    · linarith
  by_cases h1 : 0 < M 1
  · by_cases h3 : 0 < M 3
    · let v : Fin 2 → ZMod 5 := ![t * 1, t * 3]
      have hsum : ∑ i, v i = b := by
        simp only [v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp [t]; fin_cases b <;> rfl
      have hcost : LabelCost U S 5 (b - ∑ i, v i) 0 := by
        rw [hsum, sub_self]; exact labelCost_zero 5
      have h := labelDeficitRow Shared.sumsetGrowth hP hL hc₀ (by decide) hb (by decide) v
        (fun i => by fin_cases i; exact h1; exact h3) (by norm_num : (0 : ℝ) < 1) hcost htail
      change μ 0 + (∑ i, μ (v i)) ≤ _ at h
      rw [Fin.sum_univ_two] at h
      change μ 0 + (M 1 + M 3) ≤ c + max 0 ((2 : ℝ) * c + 0 - 1) + D at h
      rw [max_eq_left (by linarith : 2 * c + 0 - 1 ≤ 0)] at h
      norm_num at htotal
      linarith
    · have h := hrepeat 4 1 (by decide) h1 (by decide)
      norm_num at h htotal
      rw [max_eq_right (by linarith : 0 ≤ 4 * c - 1)] at h
      dsimp [w] at hw h2
      linarith
  · by_cases h3 : 0 < M 3
    · have h := hrepeat 3 3 (by decide) h3 (by decide)
      norm_num at h htotal
      rw [max_eq_right (by linarith : 0 ≤ 3 * c - 1)] at h
      dsimp [w] at hw h2
      linarith
    · norm_num at htotal
      dsimp [w] at hw h2
      linarith

/-- For a minimum above two twenty-fifths the saturated pair estimate
is strict even if the conductor height exceeds the cutoff. -/
theorem order_five_big_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 9 / 22 ≤ c) (hu : c ≤ 7 / 16) (hbig : 2 / 25 < a) (hgap : a < 1 / 2 - c)
    (hm : P c = (2 * c - 1 / 4) / 5) : HasConductor U S 5 c := by
  have hn := hS.mono fun _ h => h.1
  exfalso
  apply hm.not_lt
  apply order_five_strict hP hl (hu.trans_lt (by norm_num)) hbig.le (by linarith)
  intro u v hu' _ hv _ hbudget
  by_contra! hfail
  let δ := windowMass P a u + windowMass P a v - a / 2
  have hδ : 0 < δ := sub_pos.mpr hfail
  have hperiod := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨e, b, C, θ, hodd, -, hb0, hC0, hCcard, hmiss, hθ, hb, htail⟩ := pairSaturation
    U S P a _ a u v δ hP (hn.mono fun _ h => (by decide : 2 ∣ 6).trans h) hperiod
    hu' hv hbudget (by dsimp [δ]; ring) hδ
  have he : 0 < e := by omega
  let : NeZero e := ⟨he.ne'⟩
  have hlabels (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 / 2 - a) := by
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail] with n hn'
    exact fun z hz h => hn' z (hz ▸ hr) h.le
  by_cases hf : e = 5
  · subst e
    exact hm.not_lt (order_five_gap_strict hP hl hbig hgap hb0 hb (hlabels 0 hC0))
  have he6 : ¬ e ∣ 6 := by
    intro hdiv
    obtain ⟨n, hn', hb'⟩ := (hn.and hb).exists
    exact hb0 (hb'.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hn')))
  have hodd' : e % 2 = 1 := Nat.odd_iff.mp hodd
  have he7 : 7 ≤ e := by
    by_contra! h
    have h' : e = 1 ∨ e = 3 := by omega
    rcases h' with rfl | rfl <;> exact he6 (by decide)
  obtain ⟨m, z, hm', hrank, hcost⟩ := saturated_rank_profile (c := c) hP hn
    (by linarith) (by linarith) (by linarith) (by linarith) hb C hC0 hCcard hmiss hlabels
  have hcap := Certificates.Ranks.row10_rank_bound he7 hodd' hm' hl
    (by linarith) (by linarith) hcost
  have hbad := mul_le_mul_of_nonneg_left hm.ge (Nat.cast_nonneg e)
  nlinarith only [hrank, hcap, hbig, hbad]

end Erdos361.Reciprocal
