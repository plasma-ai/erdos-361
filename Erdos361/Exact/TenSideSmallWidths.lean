module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.UpperBound.Rows.Row26.TripledGate
import Erdos361.Exact.TenSideSmallWidthsCert
import Erdos361.Exact.TenSideSmallWidthsChecks
import all Erdos361.UpperBound.Rows.Row26.Widths
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equality in the moving width comparisons on the order-thirteen ramp

Both pieces have the same alternative. A tight cell has order thirteen
and realizes the entire zero width. The shifted comparisons are strict.
-/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A15 Certificates Certificates.MovingWidths Certificates.Row26Widths
  Certificates.T6TripledWidths Reciprocal

private theorem ten_reaches {st : Setting} {K : CoreCert} {b₀ b₁ : NQ} {order : ℕ}
    (hK : coreOK st b₀ b₁ K = true) (hcheck : tenSideCheck st K order = true)
    (hlen : st.heights.length = 3)
    (h0 : 0 ∈ K.support) (he : st.order ∈ tripledOrders) {s c : ℝ}
    (hheight : ∀ k ∈ [1, 2, 3], (st.height k).val s = tailHeight st.order k s c)
    {w : ℕ} (hw : IsUnit (w : ZMod st.order))
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : TenSideSmallData U S P a s) (hleft : (b₀.val : ℝ) ≤ s) (hright : s ≤ b₁.val)
    (hbench : st.bench.val s = st.order * P s) (hc₀ : 0 ≤ c) (hc : c ≤ 7 / 250)
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s)
    (hb : ∀ᶠ n : ℕ in U, (w : ZMod st.order) * (n : ZMod st.order) = K.target)
    (htail : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet st.order K.support),
      ProfileTail U S (w : ZMod st.order) r (tailHeight st.order k s c)) :
    st.order = order ∧ ∃ μ lam : ZMod st.order → ℝ,
      LabelProfile U S s st.order μ lam ∧ st.zeroCap.val s ≤ μ 0 := by
  have hs : 0 ≤ s := by linarith only [D.hl]
  have hs₁ := D.hu
  have hval (k : ℕ) (hk : 1 ≤ k) (hk₃ : k ≤ 3) : (st.height k).val s = tailHeight st.order k s c :=
    hheight k (by interval_cases k <;> simp)
  have hfacts (k : ℕ) (hk : 1 ≤ k) :=
    tailHeight_facts (k := k) (s := s) he hk (by linarith only [hs₁]) hc₀ hc
  obtain ⟨h₁, h₁'⟩ := hfacts 1 le_rfl
  have h₂' := (hfacts 2 (by norm_num)).2
  obtain ⟨cs, hcs, cell, hcell, q, hq, heq, hzero⟩ :=
    T5b.profile_tight_of_core D.hP hK hw hb h0 hleft hright hs
      (fun k hk hk₃ => by
        rw [hval k hk (hlen ▸ hk₃)]
        exact (mul_nonneg (Nat.cast_nonneg k) hs).trans (hfacts k hk).1)
      (by rw [hval 1 le_rfl (by norm_num)]; simpa using h₁)
      (by rw [hval 2 (by norm_num) (by norm_num)]; push_cast at h₂'; linarith only [hs₁, h₂'])
      (by rw [hval 1 le_rfl (by norm_num)]; push_cast at h₁'; linarith only [hs₁, h₁'])
      (fun k hk hk₃ r hr => by
        rw [hval k hk (hlen ▸ hk₃)]
        exact htail k hk (hlen ▸ hk₃) r hr)
      hfloor hzero hbench.le
  obtain ⟨horder, hz⟩ := tenSideCheck_sound hcheck hcs hcell hq heq
  exact ⟨horder, hzero hz⟩

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- In the small setting equality forces the entire zero residue modulo thirteen. -/
theorem ten_side_widths_small (key : CoreKey) (hkey : key ∈ knownKeys)
    (e w : ℕ) (hord : key.order = e) (he : e ∈ tripledOrders) (hw : IsUnit (w : ZMod e))
    (D : TenSideSmallData U S P a s) (_hac : a ≤ (1 - 3 * s) / 5)
    (hb : ∀ᶠ n : ℕ in U, (w : ZMod e) * n = key.target)
    (htail : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k =>
      key.support.toFinset.image (Nat.cast : ℕ → ZMod e)),
      ProfileTail U S (w : ZMod e) r (tailHeight e k s ((1 - 3 * s) / 5))) :
    e = 13 ∧ ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s := by
  subst hord
  have hcov := List.all_eq_true.mp small_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨e, K⟩, hp, hpe⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨heq, htarget⟩, hsupport⟩, h0⟩ := hpe
  change e = key.order at heq
  subst e
  have hbench : (bench key.order).val s = key.order * P s := by
    rw [bench_val, bound, D.hm]
  have hkl := List.all_eq_true.mp smallCerts_ok (key.order, K) hp
  have hkr := rightCert_ok hp
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp tenSide_small_checks (key.order, K) hp)
  obtain ⟨b₀, b₁, C, hK, hchecked, h₀, h₁, htarget', hsupport'⟩ :
      ∃ (b₀ b₁ : NQ) (C : CoreCert), coreOK (smallSetting key.order) b₀ b₁ C = true ∧
        tenSideCheck (smallSetting key.order) C 13 = true ∧
        (b₀.val : ℝ) ≤ s ∧ s ≤ b₁.val ∧ C.target = K.target ∧ C.support = K.support := by
    rcases le_total s (7 / 23) with hs | hs
    · exact ⟨start, finish, K, hkl, hl,
        by rw [start_val]; exact D.hl, by rw [finish_val]; exact hs, rfl, rfl⟩
    · exact ⟨finish, rightFinish, rightCert key.order K, hkr, hr,
        by rw [finish_val]; exact hs, by rw [rightFinish_val]; exact D.hu.le, rfl, rfl⟩
  have h0' : 0 ∈ C.support := hsupport'.symm ▸ h0
  obtain ⟨horder, μ, lam, hL, hl⟩ := ten_reaches
    (c := (1 - 3 * s) / 5) hK hchecked rfl h0' he
    (fun _ hk => smallSetting_height he hk _) hw D h₀ h₁ hbench
    (by linarith only [D.hu]) (by linarith only [D.hl]) (by
      simp only [smallSetting, Affine.val, SQ.val_ofNat]
      push_cast
      linarith only [D.ha]) (by
      simp only [smallSetting, Affine.val, SQ.val_ofNat]
      push_cast
      linarith [le_min D.ha (by linarith [D.hl] : (0 : ℝ) ≤ s)])
    (by
      change ∀ᶠ n : ℕ in U, (w : ZMod key.order) * (n : ZMod key.order) = C.target
      rw [htarget', htarget]
      exact hb)
    (by
      change ∀ k, 1 ≤ k → k ≤ 3 →
        ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet key.order C.support),
          ProfileTail U S (w : ZMod key.order) r
            (tailHeight key.order k s ((1 - 3 * s) / 5))
      rw [hsupport', hsupport]
      exact htail)
  change key.order = 13 at horder
  refine ⟨horder, ?_⟩
  rw [← horder]
  refine ⟨μ, lam, hL, le_antisymm ?_ ?_⟩
  · have hpos : 0 < (smallSetting key.order).order := by change 0 < key.order; rw [horder]; decide
    exact (labelMass_le_width hpos D.hP (by linarith [D.hl]) hL 0).trans
      (max_le (by linarith [D.hl]) (by linarith [D.ha]))
  · change s ≤ μ 0
    simp [smallSetting, Affine.val, SQ.val_ofNat] at hl
    exact hl

/-- Every shifted cell gives a strict bound throughout the ramp. -/
theorem ten_side_widths_shifted (key : CoreKey) (hkey : key ∈ knownKeys)
    (e w : ℕ) (hord : key.order = e) (he : e ∈ tripledOrders) (hw : IsUnit (w : ZMod e))
    (D : TenSideSmallData U S P a s) (ha : (1 - 3 * s) / 5 ≤ a) (_hac : a ≤ 7 / 250)
    (hb : ∀ᶠ n : ℕ in U, (w : ZMod e) * n = key.target)
    (htail : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k =>
      key.support.toFinset.image (Nat.cast : ℕ → ZMod e)),
      ProfileTail U S (w : ZMod e) r (tailHeight e k s (7 / 250))) :
    False := by
  subst hord
  have hcov := List.all_eq_true.mp shifted_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨e, K⟩, hp, hpe⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨heq, htarget⟩, hsupport⟩, h0⟩ := hpe
  change e = key.order at heq
  subst e
  have hbench : (bench key.order).val s = key.order * P s := by
    rw [bench_val, bound, D.hm]
  have hkl := List.all_eq_true.mp shiftedCerts_ok (key.order, K) hp
  have hkr := rightShiftedCert_ok hp
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp tenSide_shifted_checks (key.order, K) hp)
  obtain ⟨b₀, b₁, C, hK, hchecked, h₀, h₁, htarget', hsupport'⟩ :
      ∃ (b₀ b₁ : NQ) (C : CoreCert), coreOK (shiftedSetting key.order) b₀ b₁ C = true ∧
        tenSideCheck (shiftedSetting key.order) C 0 = true ∧
        (b₀.val : ℝ) ≤ s ∧ s ≤ b₁.val ∧ C.target = K.target ∧ C.support = K.support := by
    rcases le_total s (7 / 23) with hs | hs
    · exact ⟨start, finish, K, hkl, hl,
        by rw [start_val]; exact D.hl, by rw [finish_val]; exact hs, rfl, rfl⟩
    · exact ⟨finish, rightFinish, rightShiftedCert key.order K, hkr, hr,
        by rw [finish_val]; exact hs, by rw [rightFinish_val]; exact D.hu.le, rfl, rfl⟩
  have h0' : 0 ∈ C.support := hsupport'.symm ▸ h0
  obtain ⟨horder, -⟩ := ten_reaches (c := 7 / 250)
    hK hchecked rfl h0' he (fun k hk => by
      rw [shifted_height hk]
      refine height_val he hk ?_
      simp only [shiftedWide, Affine.val, SQ.val_ofNat, SQ.val_ofNQ,
        NQ.val_ofFrac _ (by norm_num : 0 < 750)]
      push_cast
      ring) hw D h₀ h₁ hbench (by norm_num) le_rfl (by
      simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
        NQ.val_ofFrac _ (by norm_num : 0 < 5)]
      push_cast
      linarith) (by
      simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
        NQ.val_ofFrac _ (by norm_num : 0 < 5)]
      push_cast
      linarith [le_min ha (by linarith [D.hl] : (1 - 3 * s) / 5 ≤ s)])
    (by
      change ∀ᶠ n : ℕ in U, (w : ZMod key.order) * (n : ZMod key.order) = C.target
      rw [htarget', htarget]
      exact hb)
    (by
      change ∀ k, 1 ≤ k → k ≤ 3 →
        ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet key.order C.support),
          ProfileTail U S (w : ZMod key.order) r (tailHeight key.order k s (7 / 250))
      rw [hsupport', hsupport]
      exact htail)
  change key.order = 0 at horder
  have hpos : ∀ e ∈ tripledOrders, 0 < e := by decide +kernel
  exact (hpos key.order he).ne' horder

end Erdos361.Row26
