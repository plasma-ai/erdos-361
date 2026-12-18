module

public import Erdos361.Certificates.MovingWidths.Sound
public import Erdos361.Certificates.Row26Widths.Settings
public import Erdos361.UpperBound.Rows.Row26.TripledGate

import Erdos361.Certificates.Row26Widths.RightShifted
import Erdos361.UpperBound.Rows.T5b.Widths
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the moving width comparison at the listed keys

Every listed core key at a tripled order of row 26 has a checked
certificate of `Erdos361.Certificates.Row26Widths` in each of two settings, whose heights are
`tailHeight` with `c = A_s` below `A_s` and `c = 7/250` above it. The shared
`T5b.profile_le_of_core` turns a certificate into `e P(s) ≤ e R13(s)`, which discharges
`CoreWidths` for the small and the shifted minimum scales.
-/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A15 Certificates Certificates.MovingWidths Certificates.Row26Widths
  Certificates.T6TripledWidths

private theorem orders_of_mem {e : ℕ} (he : e ∈ tripledOrders) : orders.contains e = true := by
  have h : ∀ e ∈ tripledOrders, orders.contains e = true := by decide +kernel
  exact h e he

private theorem rate_facts : ∀ e ∈ tripledOrders, ∀ k ∈ [1, 2, 3],
    (133 ≤ 2 * k * (rateNum e - 133) ↔ 1 ≤ (k : ℚ) * (2 * fiberRate e - 2)) ∧
      (shortHeight e k).c0.val = k * (2 - fiberRate e) / 5 ∧
      (shortHeight e k).c1.val = k * (3 * fiberRate e - 1) / 5 := by
  decide +kernel

/-- The settings' tail heights are `tailHeight`. -/
private theorem height_val {wide : ℕ → Affine} {e k : ℕ} (he : e ∈ tripledOrders)
    (hk : k ∈ [1, 2, 3]) {s c : ℝ} (hwide : (wide k).val s = k * (1 + c) / 3) :
    (height wide e k).val s = tailHeight e k s c := by
  obtain ⟨hiff, h0, h1⟩ := rate_facts e he k hk
  unfold height tailHeight
  split_ifs with hn hq hq
  · rw [Affine.val, h0, h1]
    push_cast
    ring
  · exact absurd (hiff.mp hn) hq
  · exact absurd (hiff.mpr hq) hn
  · exact hwide

private theorem small_height {e k : ℕ} (hk : k ∈ [1, 2, 3]) :
    (smallSetting e).height k = height smallWide e k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [Setting.height, smallSetting]

private theorem shifted_height {e k : ℕ} (hk : k ∈ [1, 2, 3]) :
    (shiftedSetting e).height k = height shiftedWide e k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [Setting.height, shiftedSetting]

/-- The heights encoded by the small-minimum setting. -/
theorem smallSetting_height {e k : ℕ} (he : e ∈ tripledOrders) (hk : k ∈ [1, 2, 3]) (s : ℝ) :
    ((smallSetting e).height k).val s = tailHeight e k s ((1 - 3 * s) / 5) := by
  rw [small_height hk]
  refine height_val he hk ?_
  simp only [smallWide, Affine.val, SQ.val_negate, SQ.val_ofNQ,
    NQ.val_ofFrac _ (by norm_num : 0 < 5)]
  push_cast
  ring

/-- Tail heights at the cutoffs of row 26 lie between `k s` and `k (1 + 7/250)/3`. -/
theorem tailHeight_facts {e k : ℕ} (he : e ∈ tripledOrders) (hk : 1 ≤ k) {s c : ℝ}
    (hs₁ : s ≤ 43 / 140) (hc₀ : 0 ≤ c) (hc : c ≤ 7 / 250) :
    k * s ≤ tailHeight e k s c ∧ tailHeight e k s c ≤ k * (257 / 750) := by
  obtain ⟨hf₁, hf₂⟩ := fiberRate_bounds he
  have hf₁' : (1 : ℝ) < fiberRate e := by exact_mod_cast hf₁
  have hf₂' : (fiberRate e : ℝ) < 2 := by exact_mod_cast hf₂
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : 0 ≤ (1 - 3 * s) / 5 := by linarith
  unfold tailHeight
  split_ifs
  · have h₁ : 0 ≤ (2 - (fiberRate e : ℝ)) * ((1 - 3 * s) / 5) := mul_nonneg (by linarith) hA
    have h₂ : (2 - (fiberRate e : ℝ)) * ((1 - 3 * s) / 5) ≤ (1 - 3 * s) / 5 := by nlinarith
    constructor <;> nlinarith
  · constructor <;> nlinarith

/-- A passing certificate at a tripled order whose heights are `tailHeight` bounds the profile
by `R13(s)`. -/
private theorem profile_le_of_cert {st : Setting} {K : CoreCert} {start finish : NQ}
    (hK : coreOK st start finish K = true) (hlen : st.heights.length = 3) (h0 : 0 ∈ K.support)
    (he : st.order ∈ tripledOrders) {s c : ℝ}
    (hheight : ∀ k ∈ [1, 2, 3], (st.height k).val s = tailHeight st.order k s c)
    (hbench : st.bench.val s = st.order * bound s) {w : ℕ} (hw : IsUnit (w : ZMod st.order))
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hleft : (start.val : ℝ) ≤ s) (hright : s ≤ finish.val) (hc₀ : 0 ≤ c)
    (hc : c ≤ 7 / 250) (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s)
    (hb : ∀ᶠ n : ℕ in U, (w : ZMod st.order) * (n : ZMod st.order) = K.target)
    (htail : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet st.order K.support),
      ProfileTail U S (w : ZMod st.order) r (tailHeight st.order k s c)) :
    P s ≤ bound s := by
  have hval (k : ℕ) (hk : 1 ≤ k) (hk₃ : k ≤ 3) : (st.height k).val s = tailHeight st.order k s c :=
    hheight k (by interval_cases k <;> simp)
  have hfacts (k : ℕ) (hk : 1 ≤ k) :=
    tailHeight_facts (k := k) (s := s) he hk (by linarith only [hs₁]) hc₀ hc
  obtain ⟨h₁, h₁'⟩ := hfacts 1 le_rfl
  have h₂' := (hfacts 2 (by norm_num)).2
  have h := T5b.profile_le_of_core hP hK hw hb h0 hleft hright hs
    (fun k hk hk₃ => by
      rw [hval k hk (hlen ▸ hk₃)]
      exact (mul_nonneg (Nat.cast_nonneg k) hs).trans (hfacts k hk).1)
    (by rw [hval 1 le_rfl (by norm_num)]; simpa using h₁)
    (by rw [hval 2 (by norm_num) (by norm_num)]; push_cast at h₂'; linarith only [hs₁, h₂'])
    (by rw [hval 1 le_rfl (by norm_num)]; push_cast at h₁'; linarith only [hs₁, h₁'])
    (fun k hk hk₃ r hr => by
      rw [hval k hk (hlen ▸ hk₃)]
      exact htail k hk (hlen ▸ hk₃) r hr)
    hfloor hzero
  rw [hbench] at h
  have hpos : (0 : ℝ) < st.order := by
    have : 0 < st.order := by
      have hpos : ∀ e ∈ tripledOrders, 0 < e := by decide +kernel
      exact hpos _ he
    exact_mod_cast this
  exact le_of_mul_le_mul_left h hpos

private theorem bench_val (e : ℕ) (s : ℝ) : (bench e).val s = e * bound s := by
  simp only [bench, Affine.val, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac _ (by norm_num : 0 < 26),
    NQ.val_ofFrac _ (by norm_num : 0 < 13)]
  push_cast
  unfold bound
  ring

private theorem start_val : (start.val : ℝ) = 133 / 440 := by
  rw [start, NQ.val_ofFrac _ (by norm_num)]
  push_cast
  norm_num

private theorem finish_val : (finish.val : ℝ) = 7 / 23 := by
  rw [finish, NQ.val_ofFrac _ (by norm_num)]
  push_cast
  norm_num

private theorem rightFinish_val : (rightFinish.val : ℝ) = 11 / 36 := by
  rw [rightFinish, NQ.val_ofFrac _ (by norm_num)]
  push_cast
  norm_num

private theorem coreWidths_small_of_certificates {sLo sHi : ℝ} {bLo bHi : NQ}
    (hlo : (bLo.val : ℝ) = sLo) (hhi : (bHi.val : ℝ) = sHi)
    (hsLo : 133 / 440 ≤ sLo) (hsHi : sHi ≤ 11 / 36)
    (hcert : ∀ key ∈ knownKeys, key.order ∈ tripledOrders → ∃ K : CoreCert,
      coreOK (smallSetting key.order) bLo bHi K = true ∧
      K.target = key.target ∧ K.support = key.support ∧ 0 ∈ K.support) :
    CoreWidths sLo sHi (fun _ => 0) fun s => (1 - 3 * s) / 5 := by
  intro key hkey e w hord he hw U S P a s hP hs₀ hs₁ hloA hac hb htail
  subst hord
  beta_reduce at hloA hac
  obtain ⟨K, hK, htarget, hsupport, h0⟩ := hcert key hkey he
  refine profile_le_of_cert (st := smallSetting key.order) hK rfl h0 he (c := (1 - 3 * s) / 5)
    (fun _ hk => smallSetting_height he hk s) (bench_val _ s) hw hP (by linarith) (hs₁.trans hsHi)
    (by rw [hlo]; exact hs₀) (by rw [hhi]; exact hs₁) (by linarith) (by linarith) ?_ ?_
    (by rw [htarget]; exact hb) (by rw [hsupport]; exact htail)
  · simp only [smallSetting, Affine.val, SQ.val_ofNat]
    push_cast
    linarith
  · simp only [smallSetting, Affine.val, SQ.val_ofNat]
    push_cast
    have := min_le_right a s
    have := le_min hloA (by linarith : (0 : ℝ) ≤ s)
    linarith

/-- The width comparison below `A_s` and left of `7/23`. -/
theorem coreWidths_small :
    CoreWidths (133 / 440) (7 / 23) (fun _ => 0) fun s => (1 - 3 * s) / 5 := by
  refine coreWidths_small_of_certificates start_val finish_val le_rfl (by norm_num)
    fun key hkey he => ?_
  have hcov := List.all_eq_true.mp small_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  exact exists_cert smallCerts_ok hcov

/-- The width comparison below `A_s` and right of `7/23`. -/
theorem coreWidths_small_right :
    CoreWidths (7 / 23) (11 / 36) (fun _ => 0) fun s => (1 - 3 * s) / 5 := by
  refine coreWidths_small_of_certificates finish_val rightFinish_val (by norm_num) le_rfl
    fun key hkey he => ?_
  have hcov := List.all_eq_true.mp small_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨heq, hb⟩, hC⟩, h0⟩ := hpe
  have hK := rightCert_ok hp
  rw [heq] at hK
  exact ⟨rightCert key.order p.2, hK, hb, hC, h0⟩

/-- **The width comparison from `A_s` to `7/250`** (`CoreWidths` at minimum scales in
`[A_s, 7/250]`). -/
theorem coreWidths_shifted :
    CoreWidths (133 / 440) (7 / 23) (fun s => (1 - 3 * s) / 5) fun _ => 7 / 250 := by
  intro key hkey e w hord he hw U S P a s hP hs₀ hs₁ hlo hac hb htail
  subst hord
  beta_reduce at hlo hac
  have hcov := List.all_eq_true.mp shifted_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨K, hK, htarget, hsupport, h0⟩ := exists_cert shiftedCerts_ok hcov
  refine profile_le_of_cert (st := shiftedSetting key.order) hK rfl h0 he (c := 7 / 250)
    (fun k hk => ?_) (bench_val _ s) hw hP (by linarith) (by linarith)
    (by rw [start_val]; exact hs₀) (by rw [finish_val]; exact hs₁) (by norm_num) le_rfl ?_ ?_
    (by rw [htarget]; exact hb) (by rw [hsupport]; exact htail)
  · rw [shifted_height hk]
    refine height_val he hk ?_
    simp only [shiftedWide, Affine.val, SQ.val_ofNat, SQ.val_ofNQ,
      NQ.val_ofFrac _ (by norm_num : 0 < 750)]
    push_cast
    ring
  · simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
      NQ.val_ofFrac _ (by norm_num : 0 < 5)]
    push_cast
    linarith
  · simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
      NQ.val_ofFrac _ (by norm_num : 0 < 5)]
    push_cast
    have := le_min hlo (by linarith : (1 - 3 * s) / 5 ≤ s)
    linarith

/-- The shifted width comparison at cutoffs right of `7/23`. -/
theorem coreWidths_shifted_right :
    CoreWidths (7 / 23) (11 / 36) (fun s => (1 - 3 * s) / 5) fun _ => 7 / 250 := by
  intro key hkey e w hord he hw U S P a s hP hs₀ hs₁ hlo hac hb htail
  subst hord
  beta_reduce at hlo hac
  have hcov := List.all_eq_true.mp shifted_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨heq, htarget⟩, hsupport⟩, h0⟩ := hpe
  have hK := rightShiftedCert_ok hp
  rw [heq] at hK
  refine profile_le_of_cert (st := shiftedSetting key.order) hK rfl h0 he
    (c := 7 / 250) (fun k hk => ?_) (bench_val _ s) hw hP (by linarith) hs₁
    (by rw [finish_val]; exact hs₀) (by rw [rightFinish_val]; exact hs₁) (by norm_num) (by norm_num)
    ?_ ?_ (by
      change ∀ᶠ n : ℕ in U, (w : ZMod key.order) * (n : ZMod key.order) = p.2.target
      rw [htarget]
      exact hb)
    (by
      change ∀ k, 1 ≤ k → k ≤ 3 →
        ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet key.order p.2.support),
          ProfileTail U S (w : ZMod key.order) r (tailHeight key.order k s (7 / 250))
      rw [hsupport]
      exact htail)
  · rw [shifted_height hk]
    refine height_val he hk ?_
    simp only [shiftedWide, Affine.val, SQ.val_ofNat, SQ.val_ofNQ,
      NQ.val_ofFrac _ (by norm_num : 0 < 750)]
    push_cast
    ring
  · simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
      NQ.val_ofFrac _ (by norm_num : 0 < 5)]
    push_cast
    linarith
  · simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
      NQ.val_ofFrac _ (by norm_num : 0 < 5)]
    push_cast
    have := le_min hlo (by linarith : (1 - 3 * s) / 5 ≤ s)
    linarith

end Erdos361.Row26
