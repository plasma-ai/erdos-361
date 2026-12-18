module

public import Erdos361.UpperBound.Outer.Bands.CandidateProjection
public import Erdos361.UpperBound.Outer.Kneser
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The low-height half-fiber condition at `2k - 1`

A majority in one low row fills its doubled coset. The `k - 1` top slots cannot
reach its complementary label. At prime order `2k - 1`, Cauchy–Davenport then
leaves at most two top labels, which give the two-class bound. -/

@[expose] public section

namespace Erdos361

open OpenMathAgents (sumFinset)

open Classical in
/-- A low-row majority at prime order `2k - 1` leaves at most two top labels if the
word consisting of two low slots and `k - 1` top slots is within budget. -/
theorem card_topRows_le_two_of_primeMajority {S : AddSubmonoid ℕ} {n x E Y k : ℕ}
    (hk : 2 ≤ k) (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x)
    (hbudget : (k - 1) * E + 2 * Y < n + x) (hp : (2 * k - 1).Prime)
    {H : AddSubgroup (ZMod x)} (hH : H.index = 2 * k - 1) {g : ZMod x}
    (hmaj : Nat.card H < 2 * ((rowResidues S x Y).filter fun u => u - g ∈ H).card) :
    ((rowResidues S x E).image (ZMod.cast : ZMod x → ZMod H.index)).card ≤ 2 := by
  let : NeZero x := ⟨hx.ne'⟩
  let : Fact H.index.Prime := ⟨hH.symm ▸ hp⟩
  have hdx : H.index ∣ x := by simpa [Nat.card_zmod] using H.index_dvd_card
  let ψ := (ZMod.castHom hdx (ZMod H.index)).toAddMonoidHom
  have hker : ψ.ker = H := Shared.ker_castHom_index H hdx
  let D := rowResidues S x E
  let P := D.image ψ
  let j := k - 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  let W := sumFinset (fun _ : Fin j => P)
  have hP : P.Nonempty := ⟨ψ 0, Finset.mem_image_of_mem ψ (zero_mem_rowResidues S x E)⟩
  have homit : ψ n - 2 • ψ g ∉ W := by
    intro htarget
    change _ ∈ sumFinset (fun _ : Fin j => D.image ψ) at htarget
    rw [← OpenMathAgents.image_sumFinset ψ] at htarget
    obtain ⟨w, hw, hψw⟩ := Finset.mem_image.mp htarget
    have hcos : ((n : ZMod x) - w) - 2 • g ∈ H := by
      rw [← hker, AddMonoidHom.mem_ker, map_sub, map_sub, map_nsmul, hψw]
      abel
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_eq_of_two_mul_card_gt hmaj hcos
    let T : Fin (j + 2) → ℕ := Fin.addCases (fun _ => E) (fun _ => Y)
    have hT : ∑ i, T i = j * E + 2 * Y := by
      rw [Fin.sum_univ_add]
      simp [T]
    apply Shared.wordOmission S n x (j + 2) T hn hxS hx (by rw [hT]; dsimp [j]; omega)
    obtain ⟨f, hf, hfsum⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hw
    let F : Fin (j + 2) → ZMod x := Fin.addCases f (fun i => if i = 0 then a else b)
    refine (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨F, ?_, ?_⟩
    · apply Fin.addCases
      · intro i
        simpa only [T, F, Fin.addCases_left] using hf i
      · intro i
        simp only [T, F, Fin.addCases_right]
        split <;> assumption
    · rw [Fin.sum_univ_add]
      simp [F, hfsum, Fin.sum_univ_two]
      rw [hab]
      abel
  have hlt := Finset.card_lt_univ_of_notMem homit
  rw [ZMod.card] at hlt
  have hCD := Shared.cauchyDavenportMulti H.index j (fun _ => P) hj (fun _ => hP)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hCD
  change min H.index (j * P.card - (j - 1)) ≤ W.card at hCD
  change P.card ≤ 2
  by_contra hPcard
  have hmul := Nat.mul_le_mul_left j (show 3 ≤ P.card by omega)
  have hlarge : H.index ≤ j * P.card - (j - 1) := by dsimp [j] at hmul ⊢; omega
  rw [min_eq_left hlarge] at hCD
  omega

open Classical in
/-- In the bands of index 10 and 12, a missing subgroup of index `2k - 1` has at most
half of each fiber occupied by the row through `Y` if `2kY ≤ n` and the top mass exceeds
the two-class bound. -/
theorem lowPrimeBand_half {S : AddSubmonoid ℕ} {n x Y k : ℕ} {s : ℝ}
    (hk : k = 10 ∨ k = 12) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k)
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hxmin : ∀ m ∈ S, 0 < m → x ≤ m)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hY : 2 * k * Y ≤ n)
    {H : AddSubgroup (ZMod x)} (hH : H.index = 2 * k - 1) (hnH : (n : ZMod x) ∉ H)
    (hexcess : n * lowCutoffCandidate s n + 6 < (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ))
    (g : ZMod x) : 2 * ((rowResidues S x Y).filter fun u => u - g ∈ H).card ≤ Nat.card H := by
  let : NeZero x := ⟨hx.ne'⟩
  have hk10 : 10 ≤ k := by omega
  have hp : (2 * k - 1).Prime := by rcases hk with rfl | rfl <;> decide
  have hdx : H.index ∣ x := by simpa [Nat.card_zmod] using H.index_dvd_card
  have hd0 : 0 < H.index := hH.symm ▸ hp.pos
  let E := ⌊s * n⌋₊
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hks : (k : ℝ) * s ≤ 1 := by
    rwa [mul_comm, ← le_div_iff₀ hkR]
  have hkE : k * E ≤ n := by
    have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
    exact_mod_cast (show (k : ℝ) * E ≤ n by nlinarith)
  have hY' : k * (2 * Y) ≤ n := by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hY
  have hE' : k * ((k - 1) * E) ≤ (k - 1) * n := by
    simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left (k - 1) hkE
  have hadd : (k - 1) * n + n = k * n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hbudget : (k - 1) * E + 2 * Y < n + x := by
    have h := Nat.add_le_add hE' hY'
    rw [← Nat.mul_add, hadd] at h
    exact lt_of_le_of_lt (Nat.le_of_mul_le_mul_left h (by omega)) (by omega)
  by_contra hmaj
  have hcard := card_topRows_le_two_of_primeMajority (by omega) hn hxS hx hbudget hp hH
    (not_le.mp hmaj)
  have hbound := semigroupPrefixCard_le_of_twoProjectedClasses hk10 hs hs' hn hxS hx hxmin hdx
    hd0 (not_index_dvd_of_natCast_notMem hnH) hdiv hcard
  exact (not_lt.mpr hbound) hexcess

end Erdos361
