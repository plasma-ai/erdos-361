module

public import Erdos361.Exact.FifthProfileTopsPeriodicPair
import Erdos361.Exact.FifthProfileTopsTwo
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Outer.LowBands.Packing
import Erdos361.UpperBound.Outer.LowBands.Band5ShiftedSmall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Missing order eight at the fifth join

The two nonzero labels of a three-label row have absent doubles. Each
lift therefore has mass at most 2/21. Pairing lifts about complementary
sums bounds each projected mass by 1/21. At equality the half-target
is a sum of two nonzero labels and gives a fixed point of the pairing.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {d : ℕ} {r : ZMod d}

set_option maxHeartbeats 1200000 in
theorem fifth_profile_tops_periodic_eight (D : FifthProfileData U S P a s)
    (hg : FifthGcd U S (4 / 21)) (ha : a ≤ 5 / 42) (hc : Band5ShiftedCase U S d 8 r)
    (h8 : ∀ᶠ n : ℕ in U, ¬ 8 ∣ n) : FifthProfileTwo U S := by
  classical
  rcases U.em fun n => (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 with hsmall | hlarge
  · exact fifth_profile_tops_two hg (Or.inl rfl)
      ((hc.row.and (h8.and hsmall)).mono fun _ h => ⟨h.1.1, h.2⟩)
  exfalso
  have he := hc.quotient_dvd
  have hd : 0 < d := by
    obtain ⟨n, hx, hdx, -⟩ := hc.fiber.exists
    exact Nat.pos_of_dvd_of_pos hdx hx
  let : NeZero d := ⟨hd.ne'⟩
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have hau : a ≤ 4 / 21 := ha.trans (by norm_num)
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨B, hB⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, z, hL⟩ := exists_labelProfile (S := S) U ht d
  obtain ⟨ν, w, hK⟩ := exists_labelProfile (S := S) U ht 8
  have hb8 : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := by
    filter_upwards [D.hd, h8] with n hn hn'
    rw [← ZMod.natCast_mod, show n % 8 = 4 by omega]
    norm_num
  obtain ⟨n, hAn, hBn, hbn, hn8, hl, -, hr, hS, hW⟩ :=
    (hA.and (hB.and (hb.and (hb8.and (hlarge.and hc.row))))).exists
  rw [hAn] at hl hr hS hW
  rw [hn8] at hW
  obtain ⟨hr0, hfour⟩ := band5_eight_shifted_labels hr hW
  have hAE : (A.erase 0).card = 2 := by
    have := Finset.card_erase_add_one hS.zero_mem
    have := hS.card
    omega
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
  have hi : i ∈ A.erase 0 := by simp [hpair]
  have hj : j ∈ A.erase 0 := by simp [hpair]
  have hi0 := Finset.ne_of_mem_erase hi
  have hj0 := Finset.ne_of_mem_erase hj
  have hρ := packingRows_of_profile D.hP (by norm_num) ht hau
    (hc.row.mono fun _ h => h.1) hK hA hb8
  have hμ := packingRows_of_profile D.hP hd ht hau
    (hc.fiber.mono fun _ h => h.2.1) hL hB hb
  have hshift := shiftedRows_of_labelTail D.hP hd ht hL hB hb (by norm_num)
    (halfFull_labelTail hd ht (hc.fiber.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩))
  have hcast (x : ZMod d) (hx : x ∈ B) : (ZMod.cast x : ZMod 8) ∈ A := by
    rw [← hAn, ← image_cast_rowResidues he, hBn]
    exact Finset.mem_image_of_mem _ hx
  have hmax (c : ZMod 8) (h : c ∈ A.erase 0) (x : ZMod d) (hx : ZMod.cast x = c) :
      μ x ≤ 2 / 21 := by
    by_cases hxb : x ∈ B
    · have hxx : x + x ∉ B := by
        intro hxx
        have hcc := hcast _ hxx
        rw [ZMod.cast_add he, hx] at hcc
        have hc4 := hfour c (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
        have hne := (by decide : ∀ c : ZMod 8, (4 : ℕ) • c = 4 → c + c ≠ 0) c hc4
        exact (by decide : ∀ c : ZMod 8, (4 : ℕ) • (c + c) ≠ 4) c (hfour _ hcc hne)
      have hp := hμ.closure [x, x] (by simp [hxb]) (by simpa using hxx)
      norm_num at hp
      linarith
    · rw [hμ.zero_of_notMem x hxb]
      norm_num
  have hcontr (u v : ZMod 8) (hv : v ∈ A.erase 0)
      (hνu : 1 / 21 ≤ ν u) (hνv : 1 / 21 ≤ ν v)
      (hδ : (ZMod.cast (b - (r + r)) : ZMod 8) = u + u + (v + v))
      (hfix : 1 / 21 < ν v ∨ ∃ t : ZMod d, ZMod.cast t = u + v ∧ t + t = b - (r + r)) :
      False := by
    obtain ⟨x, hx, hxν⟩ := fifth_profile_lift_max he hL hK u
    let q := b - (r + r) - (x + x)
    have hq : ZMod.cast q = v + v := by
      dsimp [q]
      rw [ZMod.cast_sub he, hδ, ZMod.cast_add he, hx]
      abel
    have hfix' : 1 / 21 < ν v ∨ ∃ t : ZMod d, ZMod.cast t = v ∧ t + t = q := by
      rcases hfix with h | ⟨t, ht, ht'⟩
      · exact Or.inl h
      refine Or.inr ⟨t - x, ?_, ?_⟩
      · rw [ZMod.cast_sub he, ht, hx]; abel
      · dsimp [q]; rw [← ht']; abel
    obtain ⟨y, z, hyz, hy, hz, hm⟩ := fifth_profile_lift_pair he hL hK hq (hmax v hv) hνv hfix'
    have hmem (x : ZMod d) (hx : 0 < μ x) : x ∈ B := by
      by_contra h
      exact hx.ne' (hμ.zero_of_notMem x h)
    have hrow := hshift [x, x, y, z] (by simp [hmem x (by linarith), hmem y hy, hmem z hz])
      (by simp only [List.sum_cons, List.sum_nil, add_zero, hyz]; dsimp [q]; abel)
    norm_num at hrow
    linarith
  have hδ : (ZMod.cast (b - (r + r)) : ZMod 8) = 4 := by
    rw [ZMod.cast_sub he, ZMod.cast_add he, hr0, ← hbn, ZMod.cast_natCast he, hn8,
      add_zero, sub_zero]
  have hν (c : ZMod 8) (h : c ∈ A.erase 0) : ν c ≤ 1 / 21 := by
    by_contra! hgt
    have hc4 := hfour c (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
    exact hcontr c c h hgt.le hgt.le (by
      rw [hδ]
      exact (by decide : ∀ c : ZMod 8, (4 : ℕ) • c = 4 → 4 = c + c + (c + c)) c hc4)
      (Or.inl hgt)
  have hi4 := hfour i (Finset.mem_of_mem_erase hi) hi0
  have hj4 := hfour j (Finset.mem_of_mem_erase hj) hj0
  have hzero : 2 * ν 0 ≤ 4 / 21 := by
    by_contra! hgt
    have hz := hρ.zero hgt (List.replicate 4 i)
      (fun y hy => List.eq_of_mem_replicate hy ▸ Finset.mem_of_mem_erase hi)
      (by rw [List.sum_replicate]; exact hi4)
    norm_num [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hz
    linarith [hρ.nonneg i]
  have hsum := sum_labelMass D.hP.toIsProfile hK
  have hA' : A = {0, i, j} := by rw [← Finset.insert_erase hS.zero_mem, hpair]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun c _ hc => hρ.zero_of_notMem c hc),
    hA', Finset.sum_insert (by simp [hi0.symm, hj0.symm]), Finset.sum_pair hij] at hsum
  norm_num at hsum
  have hνi : 1 / 21 ≤ ν i := by linarith [D.hj, hν j hj]
  have hνj : 1 / 21 ≤ ν j := by linarith [D.hj, hν i hi]
  let t : ZMod d := ((n / 2 : ℕ) : ZMod d) - r
  have ht' : t + t = b - (r + r) := by
    have hn4 := (ZMod.natCast_eq_natCast_iff' n 4 8).mp (by simpa using hn8)
    have hn2 : ((n / 2 : ℕ) : ZMod d) + ((n / 2 : ℕ) : ZMod d) = b := by
      rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, hbn]
    dsimp [t]; rw [← hn2]; abel
  have ht4 : (ZMod.cast t : ZMod 8) + ZMod.cast t = 4 := by
    rw [← ZMod.cast_add he, ht', hδ]
  have hfinish (u v : ZMod 8) (hv : v ∈ A.erase 0)
      (hνu : 1 / 21 ≤ ν u) (hνv : 1 / 21 ≤ ν v) (htuv : ZMod.cast t = u + v) : False :=
    hcontr u v hv hνu hνv (by rw [← ht', ZMod.cast_add he, htuv]; abel)
      (Or.inr ⟨t, htuv, ht'⟩)
  rcases (by decide +kernel : ∀ i j t : ZMod 8, i ≠ j → (4 : ℕ) • i = 4 → (4 : ℕ) • j = 4 →
      t + t = 4 → t = i + i ∨ t = j + j ∨ t = i + j) i j _ hij hi4 hj4 ht4 with h | h | h
  · exact hfinish i i hi hνi hνi h
  · exact hfinish j j hj hνj hνj h
  · exact hfinish i j hj hνi hνj h

end Erdos361.Reciprocal
