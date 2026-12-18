module

public import Erdos361.Exact.FifthProfileData
import Erdos361.Exact.FifthProfileGcd
import Erdos361.Exact.FifthProfileTwoEight
import Erdos361.Exact.FifthProfileTwoNine
import Erdos361.UpperBound.General.JoinStrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two-label alternatives at four twenty-firsts -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At order eight the target label is four times the unit. The
shifted reflection leaves too few members in the two labels. -/
private theorem fifth_profile_two_not_eight (D : FifthProfileData U S P a s)
    {u : ZMod 8} (hu : IsUnit u)
    (hr : ∀ᶠ n : ℕ in U, 8 ∣ leastPositive (S n) ∧ ¬ 8 ∣ n ∧
      rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊ = {0, u}) : False := by
  classical
  have : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have ht := (D.hP.tendsto (4 / 21)).eventually
    (lt_mem_nhds (show 1 / 43 < P (4 / 21) by linarith [D.hj]))
  obtain ⟨n, ⟨hdx, h8, hrow⟩, hn, hd, hx, hm, hn₀⟩ :=
    (hr.and (D.hP.omits.and (D.hd.and (D.hx.and
      (ht.and (D.hP.le_atTop (eventually_ge_atTop 1000))))))).exists
  let N := ⌊(4 / 21 : ℝ) * n⌋₊
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hN : (N : ℝ) ≤ 4 / 21 * n := Nat.floor_le (by positivity)
  have hN' : 5 * N < n := by
    exact_mod_cast (show (5 : ℝ) * N < n by linarith)
  have htgt : (n : ZMod 8) = 4 * u := by
    have hnu : (n : ZMod 8) ≠ 0 := fun h => h8 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hu₄ : 4 * u ≠ 0 := fun h => (by decide : (4 : ZMod 8) ≠ 0)
      (hu.mul_left_cancel (by rw [mul_comm, h, mul_zero]))
    have key : ∀ v w : ZMod 8, 4 * v ≠ 0 → 4 * w ≠ 0 → 4 * v = 4 * w := by decide
    obtain ⟨m, h⟩ := (by decide : 4 ∣ 420).trans hd
    rw [h, Nat.cast_mul, Nat.cast_ofNat] at hnu ⊢
    exact key _ _ hnu hu₄
  let A := labelMembers (S n) N 8 u
  have hne : A.Nonempty := by
    have h : u ∈ rowResidues (S n) 8 N := by rw [show rowResidues (S n) 8 N = _ from hrow]; simp
    obtain ⟨z, hz, hzu⟩ := Finset.mem_image.mp h
    obtain ⟨hzN, hzS⟩ := Finset.mem_filter.mp hz
    have hz₀ : z ≠ 0 := fun h => hu.ne_zero (by rw [← hzu, h, Nat.cast_zero])
    exact ⟨z, mem_labelMembers.mpr ⟨Nat.pos_of_ne_zero hz₀,
      Nat.le_of_lt_succ (Finset.mem_range.mp hzN), hzS, hzu⟩⟩
  let X := A.min' hne
  obtain ⟨hhalf, hclass⟩ := fifth_profile_two_least hu (by decide) (by decide) hrow
    (A.min'_mem hne) (fun z hz => A.min'_le z hz)
  obtain ⟨hpos, htop, hmem, he⟩ := mem_labelMembers.mp (A.min'_mem hne)
  have hmin : leastPositive (S n) ≤ X :=
    Nat.sInf_le (show X ∈ {w | 0 < w ∧ w ∈ S n} from ⟨hpos, hmem⟩)
  have h8X : ¬ 8 ∣ X := fun h => hu.ne_zero (he.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have hhit : 4 * X ≡ n [MOD 8] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    rw [Nat.cast_mul, Nat.cast_ofNat, show (X : ZMod 8) = u from he, htgt])
  have hb := fifth_profile_two_eight hn hN' hx (leastPositive_mem_of_pos hx) hdx
    hmin htop hhalf hmem h8X hhit hclass
  change 1 / 43 < (semigroupPrefixCard (S n) N : ℝ) / n at hm
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < n)] at hm
  have hb' : (64 : ℝ) * semigroupPrefixCard (S n) N ≤ 7 * N + 112 := by exact_mod_cast hb
  linarith

/-- The only two-label possibility is the tie modulo nine at the join. -/
theorem fifth_profile_two (D : FifthProfileData U S P a s) (htwo : FifthProfileTwo U S) :
    FifthProfileShape U S P s := by
  obtain ⟨d, u, hd, hu, hr⟩ := htwo
  rcases hd with rfl | rfl
  · exact (fifth_profile_two_not_eight D hu hr).elim
  have h9 := hr.mono fun _ hn => hn.2.1
  obtain ⟨hs, hm, htgt, μ, lam, hL, hzero, hone, hstart⟩ :=
    fifth_profile_two_nine D hu (hr.mono fun _ hn => hn.2.2) h9
  rcases hs.eq_or_lt with rfl | hgt
  · right; right; right; right; right
    exact ⟨rfl, hm, h9, u, μ, lam, htgt, hL, hzero, hone, hstart⟩
  · exact (fifth_profile_no_full_zero D hgt hm hL hzero).elim

end Erdos361.Reciprocal
