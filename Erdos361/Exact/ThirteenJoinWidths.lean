module

public import Erdos361.UpperBound.Rows.Row26.TripledGate
public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.ThirteenJoinWidthsCert
import Erdos361.Exact.ThirteenJoinWidthsChecks
import all Erdos361.UpperBound.Rows.Row26.Widths
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equality at the right endpoint of the order-thirteen width certificates

The shifted setting has no tight cell. In the small setting, a tight
cell forces order thirteen and full width in the zero label.
-/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A15 Certificates Certificates.MovingWidths Certificates.Row26Widths
  Certificates.T6TripledWidths

private theorem join_reaches {st : Setting} {K : CoreCert}
    (hK : coreOK st finish rightFinish K = true) (hlen : st.heights.length = 3)
    (h0 : 0 ∈ K.support) (he : st.order ∈ tripledOrders) {s c : ℝ}
    (hheight : ∀ k ∈ [1, 2, 3], (st.height k).val s = tailHeight st.order k s c)
    {w : ℕ} (hw : IsUnit (w : ZMod st.order))
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hs₁ : s = 11 / 36)
    (hbench : st.bench.val s = st.order * P s) (hc₀ : 0 ≤ c) (hc : c ≤ 7 / 250)
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s)
    (hb : ∀ᶠ n : ℕ in U, (w : ZMod st.order) * (n : ZMod st.order) = K.target)
    (htail : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet st.order K.support),
      ProfileTail U S (w : ZMod st.order) r (tailHeight st.order k s c)) :
    ∃ cs ∈ K.cases, ∃ c ∈ cs,
      SQ.le (SQ.nsmul c.divisor (st.bench.at rightFinish)) (c.load st rightFinish) = true ∧
      (c.coeff 0 = 0 → SQ.le (c.load st rightFinish)
        (SQ.nsmul c.divisor (st.bench.at rightFinish)) = true →
        ∃ μ lam : ZMod st.order → ℝ, LabelProfile U S s st.order μ lam ∧ st.zeroCap.val s ≤ μ 0) := by
  have hs : 0 ≤ s := by linarith
  have hleft : (finish.val : ℝ) ≤ s := by rw [finish_val]; linarith
  have hright : s ≤ rightFinish.val := by rw [rightFinish_val]; exact hs₁.le
  have hval (k : ℕ) (hk : 1 ≤ k) (hk₃ : k ≤ 3) : (st.height k).val s = tailHeight st.order k s c :=
    hheight k (by interval_cases k <;> simp)
  have hfacts (k : ℕ) (hk : 1 ≤ k) :=
    tailHeight_facts (k := k) (s := s) he hk (by linarith only [hs₁]) hc₀ hc
  obtain ⟨h₁, h₁'⟩ := hfacts 1 le_rfl
  have h₂' := (hfacts 2 (by norm_num)).2
  obtain ⟨μ, lam, hL, cs, hcs, c, hcell, hd, hlo, hgap⟩ :=
    T5b.profile_load_of_core hP hK hw hb h0 hleft hright hs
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
  have hx : (rightFinish.val : ℝ) = s := rightFinish_val.trans hs₁.symm
  refine ⟨cs, hcs, c, hcell, ?_, ?_⟩
  · apply (SQ.le_iff _ _).mpr
    apply (Rat.cast_le (K := ℝ)).mp
    rwa [cast_load, SQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Affine.cast_at, hx, hbench]
  · intro hz heq
    refine ⟨μ, lam, hL, ?_⟩
    have hle := (Rat.cast_le (K := ℝ)).mpr ((SQ.le_iff _ _).mp heq)
    rw [cast_load, SQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Affine.cast_at, hx, hbench] at hle
    rw [hz, Nat.sub_zero] at hgap
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < c.divisor by exact_mod_cast hd)
    linarith only [hgap, hle]

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- In the small setting equality forces the entire zero residue modulo thirteen. -/
theorem thirteen_join_widths_small (key : CoreKey) (hkey : key ∈ knownKeys)
    (e w : ℕ) (hord : key.order = e) (he : e ∈ tripledOrders) (hw : IsUnit (w : ZMod e))
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (_hac : a ≤ (1 - 3 * (11 / 36)) / 5)
    (hm : P (11 / 36) = 1 / 18) (hb : ∀ᶠ n : ℕ in U, (w : ZMod e) * n = key.target)
    (htail : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k =>
      key.support.toFinset.image (Nat.cast : ℕ → ZMod e)),
      ProfileTail U S (w : ZMod e) r (tailHeight e k (11 / 36) ((1 - 3 * (11 / 36)) / 5))) :
    e = 13 ∧ ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (11 / 36) 13 μ lam ∧ μ 0 = 11 / 36 := by
  subst hord
  have hcov := List.all_eq_true.mp small_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨e, K⟩, hp, hpe⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨heq, htarget⟩, hsupport⟩, h0⟩ := hpe
  change e = key.order at heq
  subst e
  have hbench : (bench key.order).val (11 / 36) = key.order * P (11 / 36) := by
    rw [bench_val, hm]
    norm_num [bound]
  obtain ⟨cs, hcs, c, hc, hle, hzero⟩ := join_reaches (s := 11 / 36)
    (c := (1 - 3 * (11 / 36)) / 5) (rightCert_ok hp) rfl h0 he
    (fun _ hk => smallSetting_height he hk _) hw hP rfl hbench
    (by norm_num) (by norm_num) (by
      simp only [smallSetting, Affine.val, SQ.val_ofNat]
      push_cast
      linarith) (by
      simp only [smallSetting, Affine.val, SQ.val_ofNat]
      push_cast
      linarith [le_min ha (by norm_num : (0 : ℝ) ≤ 11 / 36)])
    (by
      change ∀ᶠ n : ℕ in U, (w : ZMod key.order) * (n : ZMod key.order) = K.target
      rw [htarget]
      exact hb)
    (by
      change ∀ k, 1 ≤ k → k ≤ 3 →
        ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet key.order K.support),
          ProfileTail U S (w : ZMod key.order) r
            (tailHeight key.order k (11 / 36) ((1 - 3 * (11 / 36)) / 5))
      rw [hsupport]
      exact htail)
  obtain ⟨heq, hz, hcost⟩ := small_join_check hp cs hcs c hc hle
  obtain ⟨μ, lam, hL, hl⟩ := hzero hz hcost
  refine ⟨heq, ?_⟩
  rw [← heq]
  refine ⟨μ, lam, hL, le_antisymm ?_ ?_⟩
  · have hpos : 0 < (smallSetting key.order).order := by change 0 < key.order; rw [heq]; decide
    exact (labelMass_le_width hpos hP (by norm_num) hL 0).trans
      (max_le (by norm_num) (by linarith))
  · change (11 : ℝ) / 36 ≤ μ 0
    simp [smallSetting, Affine.val, SQ.val_ofNat] at hl
    exact hl

/-- Every shifted cell gives a strict bound at eleven thirty-sixths. -/
theorem thirteen_join_widths_shifted (key : CoreKey) (hkey : key ∈ knownKeys)
    (e w : ℕ) (hord : key.order = e) (he : e ∈ tripledOrders) (hw : IsUnit (w : ZMod e))
    (hP : StandingProfile U S P a) (ha : (1 - 3 * (11 / 36)) / 5 ≤ a) (_hac : a ≤ 7 / 250)
    (hm : P (11 / 36) = 1 / 18) (hb : ∀ᶠ n : ℕ in U, (w : ZMod e) * n = key.target)
    (htail : ∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k =>
      key.support.toFinset.image (Nat.cast : ℕ → ZMod e)),
      ProfileTail U S (w : ZMod e) r (tailHeight e k (11 / 36) (7 / 250))) :
    False := by
  subst hord
  have hcov := List.all_eq_true.mp shifted_covered key hkey
  rw [orders_of_mem he, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨e, K⟩, hp, hpe⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨heq, htarget⟩, hsupport⟩, h0⟩ := hpe
  change e = key.order at heq
  subst e
  have hbench : (bench key.order).val (11 / 36) = key.order * P (11 / 36) := by
    rw [bench_val, hm]
    norm_num [bound]
  obtain ⟨cs, hcs, c, hc, hle, -⟩ := join_reaches (s := 11 / 36) (c := 7 / 250)
    (rightShiftedCert_ok hp) rfl h0 he (fun k hk => by
      rw [shifted_height hk]
      refine height_val he hk ?_
      simp only [shiftedWide, Affine.val, SQ.val_ofNat, SQ.val_ofNQ,
        NQ.val_ofFrac _ (by norm_num : 0 < 750)]
      push_cast
      ring) hw hP rfl hbench (by norm_num) (by norm_num) (by
      simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
        NQ.val_ofFrac _ (by norm_num : 0 < 5)]
      push_cast
      linarith) (by
      simp only [shiftedSetting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
        NQ.val_ofFrac _ (by norm_num : 0 < 5)]
      push_cast
      linarith [le_min ha (by norm_num : (1 - 3 * ((11 : ℝ) / 36)) / 5 ≤ 11 / 36)])
    (by
      change ∀ᶠ n : ℕ in U, (w : ZMod key.order) * (n : ZMod key.order) = K.target
      rw [htarget]
      exact hb)
    (by
      change ∀ k, 1 ≤ k → k ≤ 3 →
        ∀ r ∈ sumFinset (fun _ : Fin k => T5b.coreSet key.order K.support),
          ProfileTail U S (w : ZMod key.order) r (tailHeight key.order k (11 / 36) (7 / 250))
      rw [hsupport]
      exact htail)
  exact Bool.false_ne_true ((shifted_join_check hp cs hcs c hc).symm.trans hle)

end Erdos361.Row26
