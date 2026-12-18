module

public import Erdos361.Exact.EighthRampData
import Erdos361.Exact.EighthRampCeilingsPrime
import Erdos361.Certificates.Row22PrimeReceiver
import Erdos361.Certificates.T7Ceilings.Sound
import Erdos361.UpperBound.Rows.Row22.Ceilings
import Erdos361.UpperBound.Rows.T7.DenseZero
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The prime receiver at equality above three eighths

Increase only the zero mass by the smaller of the cutoff and tail
margins. The receiver then gives a strict gain at the lower endpoint.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row22 Shared Certificates.Row22Prime Certificates.T7Ceilings

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} {θ : ℕ → ℝ}

/-- A saturated pair of order eleven or thirteen with tail height below
`15/32` precludes equality throughout the closed ramp. -/
theorem eighth_ramp_prime_receiver (D : EighthRampData U S P a s)
    (hH : s ≤ H) (hH' : H < 15 / 32) (he : e = 11 ∨ e = 13) (hb₀ : b ≠ 0)
    (h0C : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e) (hbC : b ∉ C + C)
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0)) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → H * n + θ n ≤ z → z ∈ S n) :
    False := by
  classical
  have hP := D.hP
  have hs₁ := D.hl
  have hs₂ := D.hu
  have ha := D.ha
  have hm := D.hm
  let δ := min (27 / 70 - s) (15 / 32 - H)
  have hδ : 0 ≤ δ := le_min (by linarith) (by linarith)
  have hsδ : s + δ ≤ 27 / 70 := by linarith [show δ ≤ 27 / 70 - s from min_le_left _ _]
  have hHδ : H + δ ≤ 15 / 32 := by linarith [show δ ≤ 15 / 32 - H from min_le_right _ _]
  have he₀ : 0 < e := by rcases he with rfl | rfl <;> norm_num
  let _ : NeZero e := ⟨he₀.ne'⟩
  have hs₀ : 0 < s := by linarith
  have has : a ≤ s := by
    by_contra! h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h.le
    linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) hs₀.le e
  have hμ₀ := labelMass_nonneg hL
  obtain ⟨hempty, hpack, hii, hiii, hiv⟩ := pairCapRows U S P a s H e b C θ μ
    hP he₀ hs₀ (by linarith) (by linarith) has h0C hθ hb htail hL.mass
  let Q := positiveLabels μ
  have hQb (c : ZMod e) (hc : c ∈ C) : b - c ∉ Q := fun h => by
    have := (mem_positiveLabels.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  have hbCC (c₁ c₂ : ZMod e) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) : c₁ + c₂ ≠ b := fun h =>
    hbC (Finset.mem_add.mpr ⟨c₁, h₁, c₂, h₂, h⟩)
  have he9 : e ≠ 9 := by rcases he with rfl | rfl <;> decide
  have he3 : e ∈ ({9, 11, 13} : Finset ℕ) := by
    rcases he with rfl | rfl <;> decide
  obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit e he3 b hb₀ (fun h => (he9 h).elim)
  rw [ite_eq_right he9] at hub
  have hcancel (x : ZMod e) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hinj : Function.Injective (fun x : ZMod e => u * x) := fun x x' h => by
    rw [← hcancel x, ← hcancel x']
    exact congrArg (u' * ·) h
  let C' := C.image (fun x => u * x)
  let Q' := Q.image (fun x => u * x)
  let b' : ZMod e := ((e - 1 : ℕ) : ZMod e)
  have hu'b : u' * b' = b := by change u' * (((e - 1 : ℕ) : ZMod e)) = b; rw [← hub, hcancel]
  have hpre (x : ZMod e) (hx : x ∈ Q') : u' * x ∈ Q := by
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hx
    rw [← hpw, hcancel]
    exact hp
  have hsumw {k : ℕ} (w : Fin k → ZMod e) (hwb : ∑ i, w i = b') : ∑ i, u' * w i = b := by
    rw [← Finset.mul_sum, hwb, hu'b]
  have hC'disj : Disjoint C' (C'.image fun c => b' - c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hz
    apply hbCC c₁ c₂ hc₁ hc₂
    have h := congrArg (u' * ·) hxy
    simp only [mul_sub, hu'b, hcancel] at h
    rw [← h]
    ring
  have hQ'disj : Disjoint Q' (C'.image fun c => b' - c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    apply hQb c hc
    have h := congrArg (u' * ·) hxy
    simp only [mul_sub, hu'b, hcancel] at h
    rwa [h]
  have hQ'₀ : (0 : ZMod e) ∉ Q' := fun h => by
    have hz := hpre 0 h
    rw [mul_zero] at hz
    exact (mem_positiveLabels.mp hz).1 rfl
  let ν (r : ZMod e) := μ (u' * r) + if r = 0 then δ else 0
  have hν₀ : ν 0 = μ 0 + δ := by simp [ν]
  have hν (r : ZMod e) (hr : r ∈ Q') : ν r = μ (u' * r) := by
    have hr₀ : r ≠ 0 := fun h => hQ'₀ (h ▸ hr)
    simp [ν, hr₀]
  have hnonneg (r : ZMod e) : 0 ≤ ν r := by
    unfold ν
    exact add_nonneg (hμ₀ _) (by split <;> linarith)
  have hword {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ∈ Q') :
      ∑ i, ν (w i) = ∑ i, μ (u' * w i) :=
    Finset.sum_congr rfl fun i _ => hν _ (hw i)
  have hrows : PrimeRows e b' C' Q' ν := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r _
      unfold ν
      split <;> linarith [hpack (u' * r)]
    · intro he'
      subst e
      rw [hν₀, ← le_sub_iff_add_le]
      have h := T7.labelMass_zero_le hP (by decide) hs₀.le has hL (eighth_ramp_eleven D)
      exact h.trans (max_le (by linarith) (by linarith))
    · intro he'
      subst e
      rw [hν₀, ← le_sub_iff_add_le]
      have h := eighth_ramp_dense D hL
      unfold ceilingThirteen at h
      exact h.trans (max_le (by linarith) (by linarith))
    · intro k w hk _ hw hwC
      rw [hword w hw]
      obtain ⟨c, hc, hcW⟩ := Finset.mem_image.mp hwC
      have h := congrArg (u' * ·) hcW
      simp only [mul_sub, hu'b, hcancel, Finset.mul_sum] at h
      have hCw : b - ∑ i, u' * w i ∈ C := by rwa [← h]
      have h := hii k (fun i => u' * w i) hk (fun i => mem_positiveLabels.mp (hpre _ (hw i))) hCw
      have hkS := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      linarith
    · intro k w hk _ hw hwb
      rw [hν₀, hword w hw]
      have h := hiii k (fun i => u' * w i) hk (fun i => mem_positiveLabels.mp (hpre _ (hw i))) (hsumw w hwb)
      rw [max_eq_right (sub_nonneg.mpr hH)] at h
      have hkS := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      linarith [max_le_max_left 0 (sub_le_sub_right hkS 1)]
    · intro k w hk _ hw hwb hwC
      rw [hword w hw]
      obtain ⟨i, hi⟩ := hwC
      obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hi
      have hiC : u' * w i ∈ C := by rw [← hcw, hcancel]; exact hc
      have h := hiv k (fun i => u' * w i) hk (fun i => mem_positiveLabels.mp (hpre _ (hw i)))
        (hsumw w hwb) ⟨i, hiC⟩
      rw [max_eq_right (sub_nonneg.mpr hH)] at h
      have hweak := max_le_max_left 0 (show 1 - ((k : ℝ) - 1) * s - a ≤ 1 - ((k : ℝ) - 1) * s by
        linarith)
      have hk₀ : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))
      have hkS := mul_le_mul_of_nonneg_left hs₂ hk₀
      have hcompare := max_le_max_left 0 (sub_le_sub_right hkS 1)
      rcases le_total 0 (1 - ((k : ℝ) - 1) * s) with hp | hp
      · rw [max_eq_right hp] at hweak
        linarith [le_max_left 0 (((k : ℝ) - 1) * (27 / 70) - 1)]
      · rw [max_eq_left hp] at hweak
        rw [max_eq_right (by linarith : 0 ≤ ((k : ℝ) - 1) * s - 1)] at hcompare
        linarith
  have hC'₀ : (0 : ZMod e) ∈ C' := Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩
  have hcard' : 2 * C'.card + 1 = e := by
    dsimp only [C']
    rw [Finset.card_image_of_injective _ hinj]
    exact hcard
  have hcert := primeReceivers_bound e he C' Q' ν hC'₀ hcard' hC'disj hQ'disj hQ'₀ hnonneg hrows
  rw [hν₀, Finset.sum_congr (s₁ := Q') rfl hν] at hcert
  dsimp only [Q'] at hcert
  rw [Finset.sum_image fun x _ y _ h => hinj h] at hcert
  simp only [hcancel] at hcert
  have htotal := sum_eq_positiveLabels hμ₀
  change (∑ r, μ r) = μ 0 + ∑ r ∈ Q, μ r at htotal
  rw [sum_labelMass hP.toIsProfile hL] at htotal
  have hstrict : 1 / 12 < P s ∨ 0 < δ := by
    rcases hs₁.eq_or_lt with hs | hs
    · exact Or.inr (lt_min (by linarith) (by linarith))
    · exact Or.inl (by linarith)
  rcases he with rfl | rfl <;> norm_num at htotal hcert <;> rcases hstrict with h | h <;> linarith

end Erdos361.Reciprocal
