module

public import Erdos361.Exact.FifthStableBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Recovering the six finite shapes in the fifth band

A positive limiting gap at each end of the band absorbs the
missing-site counts. At the join the rounding selects the endpoint
where the additional class modulo nine is allowed.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
  {N J : ℕ → ℕ} {A B : ℕ → Finset ℕ} {f : ℕ → ℝ}

private theorem fifth_stable_eleven (H : FifthStableData U S P a s N J A B f)
    (hd : ∀ᶠ n : ℕ in U, ¬ 11 ∣ n) {r : ZMod 11} {μ lam : ZMod 11 → ℝ}
    (hr : ∀ᶠ n : ℕ in U, (n : ZMod 11) + r = 0)
    (hL : LabelProfile U S s 11 μ lam) (h0 : μ 0 = s)
    (he : μ r = s - 1 / 10) (ht : 1 / 10 ≤ lam r) :
    ∀ᶠ n in U, FifthShape (A n) (N n) n (J n) := by
  have hP := H.D.hP
  have hs : 0 ≤ s := by linarith [H.D.hl]
  have h10 : Tendsto (fun n : ℕ => ((n / 10 : ℕ) : ℝ) / n) U (𝓝 (1 / 10)) := by
    simpa using (final_ratio_limit (i := 1) (j := 10) (by decide)).mono_left hP.le_atTop
  let X (n : ℕ) := (Ioc (n / 10) (N n)).filter fun x => 11 ∣ x + n
  have hX : ∀ᶠ n in U, ∀ x ∈ X n, n / 10 ≤ x ∧ x ≤ N n ∧ (x : ZMod 11) = r := by
    filter_upwards [hr] with n hn x hx
    obtain ⟨hi, hx'⟩ := mem_filter.mp hx
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have hz : (n : ZMod 11) + (x : ZMod 11) = 0 := by
      rw [add_comm, ← Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hx']
    exact ⟨hl.le, hu, add_left_cancel (hz.trans hn.symm)⟩
  have hz := final_label_transfer hP rfl hs H.hN H.hf H.hsize H.hA H.hB H.hloss hL h0
  have hx := fifth_label_transfer hP rfl hs H.hN H.hf H.hsize H.hA H.hB H.hloss h10 hL
    (by linarith [H.D.hl]) he ht hX
  have hb := fifth_stable_budget hP.le_atTop hz hx 100000000 1
  have hv := (H.hN.const_mul 5).add hb
  filter_upwards [hd, hP.le_atTop (eventually_gt_atTop 0),
    hv.eventually (gt_mem_nhds (show 5 * s + 0 < 1 by linarith [H.D.hu]))] with n hn hn₀ h
  rw [← mul_div_assoc, ← add_div, div_lt_one (Nat.cast_pos.mpr hn₀)] at h
  have hc : 5 * N n + 100000000 * ((multiplesInInterval (N n) 11 \ A n).card +
      (X n \ A n).card + 1) < n := by exact_mod_cast h
  refine Or.inl (Or.inr (Or.inr (Or.inr ⟨hn, ?_⟩)))
  rw [union_sdiff_distrib]
  have hu := card_union_le (multiplesInInterval (N n) 11 \ A n) (X n \ A n)
  change 100000000 * (((multiplesInInterval (N n) 11 \ A n) ∪ (X n \ A n)).card + 1) ≤ _
  omega

private theorem fifth_stable_thirteen (H : FifthStableData U S P a s N J A B f)
    (hd : ∀ᶠ n : ℕ in U, ¬ 13 ∣ n) {r : ZMod 13} {μ lam : ZMod 13 → ℝ}
    (hr : ∀ᶠ n : ℕ in U, (n : ZMod 13) + r = 0)
    (hL : LabelProfile U S s 13 μ lam) (h0 : μ 0 = s)
    (he : μ r = s - 1 / 12) (ht : 1 / 12 ≤ lam r) :
    ∀ᶠ n in U, FifthShape (A n) (N n) n (J n) := by
  have hP := H.D.hP
  have hs : 0 ≤ s := by linarith [H.D.hl]
  have h12 : Tendsto (fun n : ℕ => ((n / 12 : ℕ) : ℝ) / n) U (𝓝 (1 / 12)) := by
    simpa using (final_ratio_limit (i := 1) (j := 12) (by decide)).mono_left hP.le_atTop
  let X (n : ℕ) := fifthThirteenSites (n / 12) (N n) 1
  have hX : ∀ᶠ n in U, ∀ x ∈ X n, n / 12 ≤ x ∧ x ≤ N n ∧ (x : ZMod 13) = r := by
    filter_upwards [hr, H.D.hd] with n hn h420 x hx
    obtain ⟨hi, hx'⟩ := mem_filter.mp hx
    rw [one_mul] at hi hx'
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    refine ⟨hl.le, hu, ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hx').trans ?_⟩
    have hz : (n : ZMod 13) + ((n / 12 : ℕ) : ZMod 13) = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      omega
    exact add_left_cancel (hz.trans hn.symm)
  have hz := final_label_transfer hP rfl hs H.hN H.hf H.hsize H.hA H.hB H.hloss hL h0
  have hx := fifth_label_transfer hP rfl hs H.hN H.hf H.hsize H.hA H.hB H.hloss h12 hL
    (by linarith [H.D.hl]) he ht hX
  let g (n : ℕ) := 1000000000 * ((multiplesInInterval (N n) 13 \ A n).card +
    (X n \ A n).card + 100)
  have hg : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 0) :=
    fifth_stable_budget hP.le_atTop hz hx 1000000000 100
  have hlo := ((h12.const_mul 2).add hg).eventually_lt H.hN (by linarith [H.D.hl])
  have hhi := (H.hN.add hg).eventually_lt (h12.const_mul 3) (by linarith [H.D.hu])
  filter_upwards [hd, hP.le_atTop (eventually_gt_atTop 0), hlo, hhi] with n hn hn₀ hl hu
  rw [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn₀)] at hl hu
  refine Or.inr (Or.inl ⟨hn, g n, by exact_mod_cast hl.le, by exact_mod_cast hu, ?_, ?_⟩)
  · rw [fifth_thirteen_sites_zero]
    unfold g
    omega
  · unfold g X
    omega

private theorem fifth_stable_tie (H : FifthStableData U S P a s N J A B f)
    (hs : s = 4 / 21) (hd : ∀ᶠ n : ℕ in U, ¬ 9 ∣ n) {r : ZMod 9} {μ lam : ZMod 9 → ℝ}
    (hr : ∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r)
    (hL : LabelProfile U S s 9 μ lam) (h0 : μ 0 = s)
    (he : μ r = s - 1 / 6) (ht : 1 / 6 ≤ lam r) :
    ∀ᶠ n in U, FifthShape (A n) (N n) n (J n) := by
  have hP := H.D.hP
  have h6 : Tendsto (fun n : ℕ => ((n / 6 : ℕ) : ℝ) / n) U (𝓝 (1 / 6)) := by
    simpa using (final_ratio_limit (i := 1) (j := 6) (by decide)).mono_left hP.le_atTop
  let X (n : ℕ) := (Ioc (n / 6) (N n)).filter fun x => x ≡ r.val [MOD 9]
  have hX : ∀ᶠ n in U, ∀ x ∈ X n, n / 6 ≤ x ∧ x ≤ N n ∧ (x : ZMod 9) = r := by
    refine Eventually.of_forall fun n x hx => ?_
    obtain ⟨hi, hx'⟩ := mem_filter.mp hx
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    exact ⟨hl.le, hu, ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hx').trans
      (ZMod.natCast_zmod_val _)⟩
  have hz := final_label_transfer hP rfl (by linarith) H.hN H.hf H.hsize H.hA H.hB H.hloss hL h0
  have hx := fifth_label_transfer hP rfl (by linarith) H.hN H.hf H.hsize H.hA H.hB H.hloss
    h6 hL (by linarith) he ht hX
  filter_upwards [hd, hr, H.hJ hs, hP.le_atTop (eventually_ge_atTop 100000000),
    H.hN.eventually (lt_mem_nhds (show 9 / 50 < s by linarith)),
    eventual_linear_bound one_pos hP.le_atTop hz 100000000 100000000,
    eventual_linear_bound one_pos hP.le_atTop hx 100000000 0] with n hn hr' hj hn₀ hl h₀ h₁
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : 9 * n < 50 * N n := by
    exact_mod_cast (show 9 * (n : ℝ) < 50 * N n by linarith [(lt_div_iff₀ hn').mp hl])
  refine Or.inr (Or.inr ⟨hj, hn, by simpa [Nat.mul_add] using h₀, r.val, ?_, ?_⟩)
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    norm_num [hr']
  · exact fifth_stable_nine r.val_lt hn₀ hN (by simpa using h₁)

/-- The competitive short prefix has one of the six finite shapes. -/
theorem fifth_stable (H : FifthStableData U S P a s N J A B f)
    (hc : FifthProfileShape U S P s) : ∀ᶠ n in U, FifthShape (A n) (N n) n (J n) := by
  have hP := H.D.hP
  have hU := hP.le_atTop
  have h6 : Tendsto (fun n : ℕ => ((n / 6 : ℕ) : ℝ) / n) U (𝓝 (1 / 6)) := by
    simpa using (final_ratio_limit (i := 1) (j := 6) (by decide)).mono_left hU
  have htop : ∀ᶠ n in U, n / 6 ≤ N n := by
    filter_upwards [hU (eventually_gt_atTop 0), h6.eventually_lt H.hN H.D.hl] with n hn h
    rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
    exact Nat.cast_le.mp h.le
  rcases hc with ⟨hm, he⟩ | ⟨_, he⟩ | ⟨_, hd, _, _, hL, h0⟩ |
    ⟨_, hd, _, _, _, hr, hL, h0, he, ht⟩ | ⟨_, hd, _, _, _, hr, hL, h0, he, ht⟩ |
    ⟨hs, _, hd, _, _, _, hr, hL, h0, he, ht⟩
  · have h := final_interval_transfer hP rfl H.hN H.hf H.hsize H.hA H.hB H.hloss
      h6 H.hN (htop.mono fun _ hn => ⟨hn, le_rfl⟩) (by linarith)
    filter_upwards [H.hcut (by linarith [H.D.hm]), fifth_stable_empty H he,
      eventual_linear_bound one_pos hU h 100000000 100000000] with n hj he' hh
    exact Or.inl (Or.inl ⟨hj, by simpa [Nat.mul_add] using hh, he'⟩)
  · have h7 : Tendsto (fun n : ℕ => ((n / 7 : ℕ) : ℝ) / n) U (𝓝 (1 / 7)) := by
      simpa using (final_ratio_limit (i := 1) (j := 7) (by decide)).mono_left hU
    have h := final_interval_transfer hP rfl H.hN H.hf H.hsize H.hA H.hB H.hloss
      h7 h6 (htop.mono fun _ hn => ⟨by omega, hn⟩) (by linarith)
    filter_upwards [eventual_linear_bound one_pos hU h 100000000 100000000] with n hh
    exact Or.inl (Or.inr (Or.inl (by simpa [Nat.mul_add] using hh)))
  · have h := final_label_transfer hP rfl (by linarith [H.D.hl]) H.hN H.hf H.hsize H.hA H.hB
      H.hloss hL h0
    filter_upwards [hd, eventual_linear_bound one_pos hU h 100000000 100000000] with n hn hh
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hn, by simpa [Nat.mul_add] using hh⟩)))
  · exact fifth_stable_eleven H hd hr hL h0 he ht
  · exact fifth_stable_thirteen H hd hr hL h0 he ht
  · exact fifth_stable_tie H hs hd hr hL h0 he ht

end Erdos361.Reciprocal
