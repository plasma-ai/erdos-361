module

public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.Certificates.LevBranches.R84High
import Erdos361.Certificates.LevBranches.R84Low
import Erdos361.Certificates.T5bSevenfold.Slabs420
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.Removed
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 21 at the R84 scales `39/1000 ≤ a ≤ 33/800`

On `[3/10, 7/23]` the excess `P(s)` telescopes into the windows through `s - i a`, `i < 5`,
and the prefix through `s - 5a`. The doubled gate caps the pairs `(s, s - 3a)` and
`(s - a, s - 2a)` by `a/2` each, the sevenfold gate caps the window through `s - 4a` by `β a`
with `β = 4/25` on `[39/1000, 1/25]` and `β = 37/250` on `[1/25, 33/800]`, and the translated
Lev alternatives of the boxes `r84Low` and `r84High` bound `(1 + β) a + P(s - 5a)` by `R(s)`.
Both sevenfold gates leave order 11 to the caller; it closes on the slab of `s` against `R` at
the slab's left end (`Certificates.T5bSevenfold.Spec.r84Slab`).
-/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset)

namespace Erdos361.Row21

open Shared Certificates Certificates.T5bSevenfold

/-- A cutoff of `[3/10, 7/23]` lies in a slab `[(2208 + j)/7360, (2209 + j)/7360]`, `j < 32`. -/
private theorem exists_slab {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 7 / 23) :
    ∃ j : ℕ, j < 32 ∧ (2208 + j : ℝ) / 7360 ≤ s ∧ s ≤ (2209 + j : ℝ) / 7360 := by
  have hx : 0 ≤ 7360 * s - 2208 := by linarith
  refine ⟨min ⌊7360 * s - 2208⌋₊ 31, by omega, ?_, ?_⟩
  · have h := Nat.floor_le hx
    have hmin : ((min ⌊7360 * s - 2208⌋₊ 31 : ℕ) : ℝ) ≤ ⌊7360 * s - 2208⌋₊ := by
      exact_mod_cast min_le_left _ _
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · rw [le_div_iff₀ (by norm_num)]
    rcases le_total ⌊7360 * s - 2208⌋₊ 31 with h | h
    · rw [min_eq_left h]
      linarith [Nat.lt_floor_add_one (7360 * s - 2208)]
    · rw [min_eq_right h]
      push_cast
      linarith

/-- **Order 11 on the slabs.** If order 11 closes on every slab of a gate on the 420 class, a
two-label support of order 11 whose sevenfold sums omit the target, with pure tails from every
cap at least `s - 4a` and `H`, contradicts an excess `R(s) < P(s)` at a cutoff of
`[3/10, 7/23]`. -/
private theorem eleven_of_slabs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {G : Spec} {slabs : List (List (ℕ × ℕ × List ℕ × List A15Powers.Choice))} {H : ℝ}
    (hG : G.r84SlabsOK slabs = true) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, G.modulus ∣ n) (hlow : (G.low.val : ℝ) ≤ a)
    (hH : 4 * (G.low.val : ℝ) + H ≤ 3 / 10) (hH₀ : 0 ≤ H) {s : ℝ} (hl : 3 / 10 ≤ s)
    (hr : s ≤ 7 / 23) (hex : bound s < P s) {b : ZMod 11} {Q : Finset (ZMod 11)}
    (hj : Q.card = 2) (hQ₀ : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htails : ∀ c : NQ, s - 4 * a ≤ c.val → H ≤ c.val →
      T5b.SevenTails U S { G with cap := c } 11 Q) :
    False := by
  obtain ⟨j, hj32, hlo, hhi⟩ := exists_slab hl hr
  have hok : (G.r84Slab j).exactOK (slabs.getD j []) 11 Q.card = true := by
    rw [hj]
    exact List.all_eq_true.mp hG j (List.mem_range.mpr hj32)
  have hcut : ((G.r84Slab j).cutoff.val : ℝ) = (2209 + j : ℝ) / 7360 := by
    simp [Spec.r84Slab, NQ.val_ofFrac]
  have hbench : ((G.r84Slab j).bench.val : ℝ) = (1104 + j : ℝ) / 20240 := by
    simp [Spec.r84Slab, NQ.val_ofFrac]
  have hcap : ((G.r84Slab j).cap.val : ℝ) = max ((2209 + j : ℝ) / 7360 - 4 * G.low.val) 0 := by
    simp [Spec.r84Slab, NQ.val_tsub, NQ.val_nsmul, NQ.val_ofFrac]
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmax := le_max_left ((2209 + j : ℝ) / 7360 - 4 * G.low.val) 0
  have hc₁ : s - 4 * a ≤ ((G.r84Slab j).cap.val : ℝ) := by rw [hcap]; linarith
  have hc₂ : H ≤ ((G.r84Slab j).cap.val : ℝ) := by rw [hcap]; linarith
  have hcutoff : ((G.r84Slab j).low.val : ℝ) ≤ (G.r84Slab j).cutoff.val := by
    change (G.low.val : ℝ) ≤ _
    rw [hcut]
    linarith
  have hle := T5b.exact_profile_le (G := G.r84Slab j) hP (by norm_num) hQ₀ hmiss hb hclass hok
    (fun _ => htails _ hc₁ hc₂) hlow hcutoff
  rw [hcut, hbench] at hle
  have hmono := profile_monotone hP.toIsProfile hhi
  unfold bound at hex
  linarith

/-- **Row 21 at the R84 scales.** Given the doubled gate from `39/1000`, on multiples of 420
every cutoff of `[3/10, 7/23]` has density at most `R(s)` at the scales `39/1000 ≤ a ≤ 33/800`.
-/
theorem r84 (hdouble : DoubledGate (39 / 1000)) {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 7 / 23) :
    ScaledPrefixBound 420 s (bound s) (39 / 1000) (33 / 800) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hpair := hdouble U S P a s hP hclass ha₀ (by linarith) hl hr hex
  have hd03 := hpair s (s - 3 * a) (by linarith) hr (by linarith) (by linarith) (by linarith)
  have hd12 := hpair (s - a) (s - 2 * a) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have h7 : 3 / 55 < P (7 / 23) := by
    have := profile_monotone hP.toIsProfile hr
    unfold bound at hex
    linarith
  have hD : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => hn.1
  -- The sevenfold gate and the Lev score at the rate of each range.
  obtain ⟨β, h4, hlev⟩ : ∃ β : ℝ, windowMass P a (s - 4 * a) ≤ β * a ∧
      (1 + β) * a + P (s - 5 * a) ≤ bound s := by
    rcases le_total a (1 / 25) with ha | ha
    · refine ⟨4 / 25, T5b.sevenfoldLow420 (t := s - 4 * a) hP hclass ha₀ ha h7 (by linarith)
        (by linarith) (by linarith) fun b Q hj hQ₀ hmiss _ hb htails => ?_, ?_⟩
      · refine eleven_of_slabs low420_slabs hP hD ?_ ?_ (by norm_num) hl hr hex hj hQ₀ hmiss hb
          htails
        all_goals norm_num [low420, NQ.val_ofFrac]
        linarith
      · have h := T5b.levScore (s := s) LevBranches.r84Low_extra LevBranches.r84Low_steps
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]) rfl hP hD
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith) (by simp [LevBranches.r84Low])
          (by norm_num [LevBranches.r84Low, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]; linarith)
          (fun _ => by norm_num [LevBranches.r84Low, LevBranches.Box.top, NQ.val_ofFrac,
            SQ.val_negate, SQ.val_ofNQ]; linarith)
        have htop : LevBranches.r84Low.top s a = s - 5 * a := by
          norm_num [LevBranches.r84Low, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]
          ring
        rw [htop] at h
        norm_num [LevBranches.r84Low, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
        unfold bound
        linarith
    · refine ⟨37 / 250, T5b.sevenfoldHigh420 (t := s - 4 * a) hP hclass ha ha₁ h7 (by linarith)
        (by linarith) (by linarith) fun b Q hj hQ₀ hmiss _ hb htails => ?_, ?_⟩
      · refine eleven_of_slabs high420_slabs hP hD ?_ ?_ (by norm_num) hl hr hex hj hQ₀ hmiss hb
          htails
        all_goals norm_num [high420, NQ.val_ofFrac]
        linarith
      · have h := T5b.levScore (s := s) LevBranches.r84High_extra LevBranches.r84High_steps
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]) rfl hP hD
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by simp [LevBranches.r84High])
          (by norm_num [LevBranches.r84High, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]; linarith)
          (fun _ => by norm_num [LevBranches.r84High, LevBranches.Box.top, NQ.val_ofFrac,
            SQ.val_negate, SQ.val_ofNQ]; linarith)
        have htop : LevBranches.r84High.top s a = s - 5 * a := by
          norm_num [LevBranches.r84High, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]
          ring
        rw [htop] at h
        norm_num [LevBranches.r84High, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
        unfold bound
        linarith
  -- Telescope the five windows.
  have k1 : P (s - a - a) = P (s - 2 * a) := by congr 1; ring
  have k2 : P (s - 2 * a - a) = P (s - 3 * a) := by congr 1; ring
  have k3 : P (s - 3 * a - a) = P (s - 4 * a) := by congr 1; ring
  have k4 : P (s - 4 * a - a) = P (s - 5 * a) := by congr 1; ring
  simp only [windowMass] at hd03 hd12 h4
  linarith

end Erdos361.Row21
