module

public import Erdos361.Exact.FourCore
public import Erdos361.Exact.FourCount
public import Erdos361.Exact.CoreProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# From equality in the quarter bound to two exact counts

On either side of two fifths the profile argument needs only give a
lower bound at one quarter. All subsequent estimates are uniform in
the two divisibility classes and the two choices of integer endpoint.
-/

@[expose] public section

open Filter Topology Finset
open scoped Classical

namespace Erdos361.Reciprocal

/-- The profile condition used for a target progression. -/
def FourControl (d : ℕ) (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, d ∣ n ∧ 0 < leastPositive (S n)) →
      (∀ᶠ n in U, ¬ 4 ∣ n) → 0 ≤ a → s / 4 ≤ P s → 1 / 16 ≤ P (1 / 4)

/-- The retained core consists of multiples. Its loss controls
all missing multiples in a competitive prefix. -/
theorem four_stability {d : ℕ} {s : ℝ} {M : ℕ → ℕ} (hd : 6 ∣ d)
    (hl : 1 / 4 < s) (hu : s < 9 / 20) (hc : FourControl d s)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, d ∣ n → ¬ 4 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n / 4 ≤ A.card → FourDense (M n) n A := by
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | d ∣ n ∧ ¬ 4 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n / 4 ≤ A.card ∧ ¬ FourDense (M n) n A}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2.2
  have hM := hlim.mono_left hU
  have hroom : ∀ᶠ n in U, 20 * M n ≤ 9 * n := by
    filter_upwards [hU (eventually_gt_atTop 0), hM.eventually (gt_mem_nhds hu)] with n hn hm
    rw [div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)] at hm
    exact_mod_cast (show 20 * (M n : ℝ) ≤ 9 * n by linarith)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n h hm
    exact ⟨by omega, hA n h, hav n h⟩
  let f (n : ℕ) := ((M n : ℝ) / n) / 4 - 1 / n
  have hf : Tendsto f U (𝓝 (s / 4)) := by
    simpa only [sub_zero] using (hM.div_const 4).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU)
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hU (eventually_gt_atTop 0)] with n h hn
    have ht := hs n h
    have ht' : (M n : ℝ) ≤ 4 * (A n).card + 4 := by
      exact_mod_cast (show M n ≤ 4 * (A n).card + 4 by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold f
    rw [div_right_comm, ← sub_div, div_le_div_iff_of_pos_right hn']
    linarith
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hM (by linarith) hf hsize
  have hh := hc hP ((hG.mono fun _ h => h.1).and hx) (hG.mono fun _ h => h.2.1) ha hm
  have hcore := four_core hP (hG.mono fun _ h => ⟨hd.trans h.1, h.2.1⟩) hh
  have hbig : ∀ᶠ n in U, 200000 ≤ n := hU (eventually_ge_atTop 200000)
  obtain ⟨n, hn, hg, hmn, hb, hdiv, hsmall⟩ := (hbig.and
    (hG.and (hroom.and (hB.and (hcore.and (hloss.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200000)))))))).exists
  have hsub : B n ⊆ multiplesInInterval (M n) 4 := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hA n hg (hb.1 hx))
    have := hdiv x (hb.2 _ hx) (by omega)
    exact mem_image.mpr ⟨x / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hholes := card_le_card (sdiff_subset_sdiff (Subset.refl (multiplesInInterval (M n) 4)) hb.1)
  rw [card_sdiff_of_subset hsub, multiplesInInterval_card _ (by decide : 0 < 4)] at hholes
  rw [div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)] at hsmall
  have hbound : 200000 * (A n).card ≤ n + 200000 * (B n).card := by
    exact_mod_cast (show 200000 * ((A n).card : ℝ) ≤ n + 200000 * (B n).card by linarith)
  apply hbad n hg
  have := hs n hg
  unfold FourDense
  omega

end Erdos361.Reciprocal
