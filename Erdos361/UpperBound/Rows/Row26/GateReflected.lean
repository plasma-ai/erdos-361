module

public import Erdos361.UpperBound.Rows.Row26.GateSpecialOrders
import Erdos361.UpperBound.Rows.Row26.GateRightBase
import Erdos361.Certificates.Row26Doubled.SpecialNineteen
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: reflected width payments at the orders nine and thirteen

The reflected supports of the special census. A donor label whose `k`-fold sums hit the target
reflects them through the omitted target onto missing zero-class points; by integer sumset
growth the donor pays `k` times its width against the zero class in `[A, s]`
(`zero_reflection`). At order nine the larger of the two donors pays for both. At the last two
order-thirteen supports the donors are the labels below their pure reciprocal centers, and the
largest pays for all, since the reciprocals of the pure arities `3, 4, 6, 12` sum to less than
one. The first order-thirteen support closes by packing at the actual cutoff.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared T6 A15 Certificates.Row26Doubled
open OpenMathAgents (sumFinset)

/-- Reflected `k`-fold donor sums occupy missing positions in the receiver's residue interval. -/
theorem reflected_charge {S : AddSubmonoid ℕ} {n L H k d : ℕ} {X R : Finset ℕ} {c r : ZMod d}
    (hn : n ∉ S) (hLH : L ≤ H) (hk : 1 ≤ k) (hres : (k : ZMod d) * c + r = n)
    (hX : ∀ x ∈ X, x ∈ S ∧ n ≤ k * x + H ∧ k * x + L ≤ n ∧ (x : ZMod d) = c)
    (hR : ∀ z ∈ R, z ∈ S ∧ L ≤ z ∧ z ≤ H ∧ (z : ZMod d) = r) :
    (d : ℤ) * ((k : ℤ) * X.card + R.card) ≤ (H : ℤ) - L + d * k := by
  classical
  let F := sumFinset (fun _ : Fin k => X)
  have hgrow : k * X.card ≤ F.card + (k - 1) := by
    by_cases hne : X.Nonempty
    · simpa [F] using sumsetGrowth k (fun _ => X) hk (fun _ => hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hF (x : ℕ) (hx : x ∈ F) :
      x ∈ S ∧ n ≤ x + H ∧ x + L ≤ n ∧ (x : ZMod d) + r = n := by
    obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff (fun _ : Fin k => X) x).mp hx
    have hne : X.Nonempty := ⟨f ⟨0, hk⟩, hf _⟩
    have hlo : k * X.min' hne ≤ ∑ i, f i := calc
      _ = ∑ _ : Fin k, X.min' hne := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => X.min'_le (f i) (hf i)
    have hhi : ∑ i, f i ≤ k * X.max' hne := calc
      _ ≤ ∑ _ : Fin k, X.max' hne := Finset.sum_le_sum fun i _ => X.le_max' (f i) (hf i)
      _ = _ := by simp
    refine ⟨S.sum_mem fun i _ => (hX _ (hf i)).1, ?_, ?_, ?_⟩
    · exact (hX _ (X.min'_mem hne)).2.1.trans (Nat.add_le_add_right hlo H)
    · exact (Nat.add_le_add_right hhi L).trans (hX _ (X.max'_mem hne)).2.2.1
    · have hsum : (∑ i, (f i : ZMod d)) = (k : ZMod d) * c := by
        simp [(fun i => (hX _ (hf i)).2.2.2)]
      rwa [Nat.cast_sum, hsum]
  let G := F.image (fun x => n - x)
  have hG (z : ℕ) (hz : z ∈ G) : z ∉ S ∧ L ≤ z ∧ z ≤ H ∧ (z : ZMod d) = r := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxS, hxlo, hxhi, hxres⟩ := hF x hx
    have hxn : x ≤ n := by omega
    refine ⟨fun h => hn ?_, by omega, by omega, ?_⟩
    · simpa [Nat.add_sub_of_le hxn] using S.add_mem (x := x) (y := n - x) hxS h
    · rw [Nat.cast_sub hxn, ← hxres]
      ring
  have hGcard : G.card = F.card := Finset.card_image_iff.mpr fun x hx y hy hxy => by
    have hxn := (hF x hx).2.2.1
    have hyn := (hF y hy).2.2.1
    omega
  have hdisj : Disjoint G R := Finset.disjoint_left.mpr fun z hzG hzR =>
    (hG z hzG).1 (hR z hzR).1
  have hFR (z : ℕ) (hz : z ∈ G ∪ R) : L ≤ z ∧ z ≤ H ∧ (z : ZMod d) = r := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (hG z hz).2
    · exact (hR z hz).2
  have hpack := mul_card_le_of_modEq (F := G ∪ R) (A := L) (B := H)
    (fun z hz => ⟨by exact_mod_cast (hFR z hz).1, by exact_mod_cast (hFR z hz).2.1⟩)
    (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' d).mp
      ((hFR z hz).2.2.trans (hFR z' hz').2.2.symm))
  rw [Finset.card_union_of_disjoint hdisj, hGcard, max_eq_right (by omega)] at hpack
  push_cast at hpack
  have hgrow' : (k : ℤ) * X.card ≤ F.card + k - 1 := by
    have h := Int.ofNat_le.mpr hgrow
    push_cast [Nat.cast_sub hk] at h
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hgrow' (Int.natCast_nonneg d)]

/-- The label mass through `s` exceeds the mass through `c ≤ s` by at most `s - c`. -/
theorem mass_le_of_cutoff {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s c : ℝ} {d u : ℕ} [NeZero d] {E E' : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (D' : DenseMassData U S P a c d u E') (hP : StandingProfile U S P a) (hc : 0 ≤ c)
    (hcs : c ≤ s) (x : ℕ) : D.mass x ≤ D'.mass x + (s - c) := by
  classical
  let F (n : ℕ) := ⌊s * n⌋₊
  let G (n : ℕ) := ⌊c * n⌋₊
  let r : ZMod d := (u : ZMod d)⁻¹ * (x : ZMod d)
  have hcount (n : ℕ) : (d : ℝ) * (labelMembers (S n) (F n) d r).card ≤
      d * (labelMembers (S n) (G n) d r).card + ((F n : ℝ) - G n + d) := by
    let Y := labelMembers (S n) (F n) d r
    have hsplit := Finset.card_filter_add_card_filter_not (s := Y) (fun z => z ≤ G n)
    have hlow : (Y.filter fun z => z ≤ G n).card ≤ (labelMembers (S n) (G n) d r).card := by
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨hzY, hzG⟩ := Finset.mem_filter.mp hz
      obtain ⟨⟨hz₁, -⟩, hzS, hzr⟩ := mem_labelMembers.mp hzY
      exact mem_labelMembers.mpr ⟨⟨hz₁, hzG⟩, hzS, hzr⟩
    have hhigh := mul_card_le_of_modEq (F := Y.filter fun z => ¬ z ≤ G n) (A := G n + 1)
      (B := F n) (e := d)
      (fun z hz => by
        obtain ⟨hzY, hzG⟩ := Finset.mem_filter.mp hz
        have hzF := (mem_labelMembers.mp hzY).1.2
        constructor <;> omega)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' d).mp
        ((mem_labelMembers.mp (Finset.mem_filter.mp hz).1).2.2.trans
          (mem_labelMembers.mp (Finset.mem_filter.mp hz').1).2.2.symm))
    have hGF : G n ≤ F n := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg n))
    have hmax : max (0 : ℤ) ((F n : ℤ) - (G n + 1 : ℕ) + d) ≤ (F n : ℤ) - G n + d :=
      max_le (by omega) (by push_cast; omega)
    have hhigh' : (d : ℝ) * (Y.filter fun z => ¬ z ≤ G n).card ≤ (F n : ℝ) - G n + d := by
      exact_mod_cast hhigh.trans hmax
    have hlow' : ((Y.filter fun z => z ≤ G n).card : ℝ) ≤
        (labelMembers (S n) (G n) d r).card := by exact_mod_cast hlow
    have hsplit' : ((Y.filter fun z => z ≤ G n).card : ℝ) +
        (Y.filter fun z => ¬ z ≤ G n).card = Y.card := by exact_mod_cast hsplit
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_le_mul_of_nonneg_left hlow' hd]
  have hF : Tendsto (fun n => (F n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hc.trans hcs)))
  have hG : Tendsto (fun n => (G n : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hc))
  have hdn : Tendsto (fun n : ℕ => (d : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hP.le_atTop
  have hlim := (D'.mass_limit x).add ((hF.sub hG).add hdn)
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto (D.mass_limit x) hlim (Eventually.of_forall fun n => ?_)
  have h := div_le_div_of_nonneg_right (hcount n) (Nat.cast_nonneg (α := ℝ) n)
  calc (d : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ d r).card / n
      ≤ (d * (labelMembers (S n) (G n) d r).card + ((F n : ℝ) - G n + d)) / n := h
    _ = _ := by ring

/-- **Zero-class reflection.** Let the `k`-fold sums of the donor label `x` hit the target. Its
members through `c n` whose `k`-fold sums reach `(1 - s) n` reflect through the omitted target
onto missing zero-class points in `[λ n, s n]`, `λ = min a (min (1 - k c) s)`; the members
below `(1 - s) n / k` are a trim of width at most `((1 - s)/k - height x)_+`. -/
theorem zero_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s c : ℝ} {d u x k : ℕ} [NeZero d] {E E' : Finset ℕ} {b : ZMod d}
    (D : DenseMassData U S P a s d u E) (D' : DenseMassData U S P a c d u E')
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod d))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (hx : x ∈ E) (hk : 1 ≤ k) (hres : (k : ZMod d) * (x : ZMod d) = b)
    (hc : 0 ≤ c) (hcs : c ≤ s) (hs₁ : s ≤ 1) (hkc : k * c ≤ 1) :
    D.mass 0 + k * D'.mass x ≤
      s - min a (min (1 - k * c) s) + k * max 0 ((1 - s) / k - D.height x) := by
  classical
  have hs : 0 ≤ s := hc.trans hcs
  let F (n : ℕ) := ⌊s * n⌋₊
  let G (n : ℕ) := ⌊c * n⌋₊
  let cx : ZMod d := (u : ZMod d)⁻¹ * (x : ZMod d)
  let c0 : ZMod d := (u : ZMod d)⁻¹ * ((0 : ℕ) : ZMod d)
  let X (n : ℕ) := labelMembers (S n) (G n) d cx
  let R (n : ℕ) := labelMembers (S n) (F n) d c0
  let L (n : ℕ) := min (leastPositive (S n)) (min (n - k * G n) (F n))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hGF (n : ℕ) : G n ≤ F n :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg n))
  have hFn (n : ℕ) : F n ≤ n := by
    have h := (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg (α := ℝ) n))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hs₁)
    exact_mod_cast h
  have hkG (n : ℕ) : k * G n ≤ n := by
    have h1 : (G n : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg n))
    have h2 : (k : ℝ) * G n ≤ n := by
      calc (k : ℝ) * G n ≤ k * (c * n) := mul_le_mul_of_nonneg_left h1 hkR.le
        _ = (k * c) * n := by ring
        _ ≤ 1 * n := mul_le_mul_of_nonneg_right hkc (Nat.cast_nonneg n)
        _ = n := one_mul _
    exact_mod_cast h2
  -- The finite count: the upper donors reflect onto the zero class, the lower ones pack.
  have hcount : ∀ᶠ n : ℕ in U, (d : ℝ) * (R n).card + k * (d * (X n).card) ≤
      (F n : ℝ) - L n + d * k + k * max 0 (((n : ℝ) - F n) / k - D.first x n + d) := by
    filter_upwards [hP.omits, hb, D.first_mem_min x hx] with n hn hbn hfirst
    have hres' : (k : ZMod d) * cx + c0 = n := by
      simp only [cx, c0, Nat.cast_zero, mul_zero, add_zero]
      rw [mul_left_comm, hres, ← hbn, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
    let Xhi := (X n).filter fun z => n ≤ k * z + F n
    let Xlo := (X n).filter fun z => ¬ n ≤ k * z + F n
    have hLF : L n ≤ F n := (min_le_right _ _).trans (min_le_right _ _)
    have hLk : L n ≤ n - k * G n := (min_le_right _ _).trans (min_le_left _ _)
    have hcharge := reflected_charge (X := Xhi) (R := R n) (S := S n) hn hLF hk hres'
      (fun z hz => by
        obtain ⟨hzX, hzn⟩ := Finset.mem_filter.mp hz
        obtain ⟨⟨-, hzG⟩, hzS, hzc⟩ := mem_labelMembers.mp hzX
        have hkz : k * z ≤ k * G n := Nat.mul_le_mul_left k hzG
        have := hkG n
        exact ⟨hzS, hzn, by omega, hzc⟩)
      (fun z hz => by
        obtain ⟨⟨hz₁, hzF⟩, hzS, hzc⟩ := mem_labelMembers.mp hz
        have hlp : leastPositive (S n) ≤ z := Nat.sInf_le ⟨by omega, hzS⟩
        exact ⟨hzS, (min_le_left _ _).trans hlp, hzF, hzc⟩)
    have hlo := mul_card_le_of_modEq (F := Xlo) (A := (D.first x n : ℤ))
      (B := (((n - F n) / k : ℕ) : ℤ)) (e := d)
      (fun z hz => by
        obtain ⟨hzX, hzn⟩ := Finset.mem_filter.mp hz
        obtain ⟨⟨hz₁, hzG⟩, hzS, hzc⟩ := mem_labelMembers.mp hzX
        have hzF : z ∈ labelMembers (S n) (F n) d cx :=
          mem_labelMembers.mpr ⟨⟨hz₁, hzG.trans (hGF n)⟩, hzS, hzc⟩
        have hfz := hfirst.2 z hzF
        have hzk : z ≤ (n - F n) / k := (Nat.le_div_iff_mul_le hk).mpr (by
          rw [mul_comm]; omega)
        exact ⟨by exact_mod_cast hfz, by exact_mod_cast hzk⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' d).mp
        ((mem_labelMembers.mp (Finset.mem_filter.mp hz).1).2.2.trans
          (mem_labelMembers.mp (Finset.mem_filter.mp hz').1).2.2.symm))
    have hsplit := Finset.card_filter_add_card_filter_not (s := X n)
      (fun z => n ≤ k * z + F n)
    -- Move both counts to the reals.
    have hcharge' : (d : ℝ) * ((k : ℝ) * Xhi.card + (R n).card) ≤ (F n : ℝ) - L n + d * k := by
      exact_mod_cast hcharge
    have hdivle : (((n - F n) / k : ℕ) : ℝ) ≤ ((n : ℝ) - F n) / k := by
      rw [← Nat.cast_sub (hFn n)]
      exact Nat.cast_div_le
    generalize (n - F n) / k = q at hlo hdivle
    have hlo' : (d : ℝ) * Xlo.card ≤ max 0 (((n : ℝ) - F n) / k - D.first x n + d) := by
      have h : (d : ℝ) * Xlo.card ≤ max 0 ((q : ℝ) - D.first x n + d) := by exact_mod_cast hlo
      exact h.trans (max_le_max le_rfl (by linarith only [hdivle]))
    have hsplit' : (Xhi.card : ℝ) + Xlo.card = (X n).card := by exact_mod_cast hsplit
    rw [← hsplit']
    nlinarith [mul_le_mul_of_nonneg_left hlo' hkR.le]
  -- Limits.
  have hF : Tendsto (fun n => (F n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hG : Tendsto (fun n => (G n : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hc))
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hdn : Tendsto (fun n : ℕ => (d : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hP.le_atTop
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (min a (min (1 - k * c) s))) := by
    have h := hP.scale.min ((hone.sub (hG.const_mul (k : ℝ))).min hF)
    refine h.congr fun n => ?_
    simp only [L, Nat.cast_min, Nat.cast_sub (hkG n), Nat.cast_mul]
    rw [← min_div_div_right (Nat.cast_nonneg n), ← min_div_div_right (Nat.cast_nonneg n)]
    ring_nf
  have hLHS := (D.mass_limit 0).add ((D'.mass_limit x).const_mul (k : ℝ))
  have hRHS := ((hF.sub hL).add (hdn.const_mul ((k : ℝ)))).add
    ((((tendsto_const_nhds (x := (0 : ℝ))).max
      ((((hone.sub hF).div_const (k : ℝ)).sub (D.first_limit x hx)).add hdn))).const_mul (k : ℝ))
  simp only [mul_zero, add_zero] at hRHS
  refine le_of_tendsto_of_tendsto hLHS hRHS ?_
  filter_upwards [hcount, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have h := div_le_div_of_nonneg_right hn hnR.le
  have hmax : max 0 ((((n : ℝ) / n - F n / n) / k) - D.first x n / n + d / n) =
      max 0 (((n : ℝ) - F n) / k - D.first x n + d) / n := by
    rw [← max_div_div_right hnR.le, zero_div]
    congr 1
    ring
  rw [hmax]
  calc (d : ℝ) * (R n).card / n + k * ((d : ℝ) * (X n).card / n)
      = ((d : ℝ) * (R n).card + k * (d * (X n).card)) / n := by ring
    _ ≤ ((F n : ℝ) - L n + d * k + k * max 0 (((n : ℝ) - F n) / k - D.first x n + d)) / n := h
    _ = _ := by ring

/-- At order nine the larger donor pays for both donor widths. -/
private theorem nine_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {u b x y z tx ty tz : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a s 9 u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod 9)) (hH : 0 ≤ H) (ha : 133 / 5720 ≤ a) (hs₁ : 133 / 440 ≤ s)
    (hs₂ : s ≤ 7 / 23) (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod 9) (t : ZMod 9) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 9) * (n : ZMod 9) = (b : ZMod 9))
    (hsum : ((9 : ℕ) : ℝ) * P s = D.mass 0 + D.mass x + D.mass y + D.mass z)
    (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
    (hx₃ : ((3 : ℕ) : ZMod 9) * (x : ZMod 9) = (b : ZMod 9))
    (hy₃ : ((3 : ℕ) : ZMod 9) * (y : ZMod 9) = (b : ZMod 9))
    (htx : tx ∈ T) (hhx : (2 * x + tx) % 9 = b) (hty : ty ∈ T) (hhy : (2 * y + ty) % 9 = b)
    (htz : tz ∈ T) (hhz : (4 * z + tz) % 9 = b) : P s ≤ 3 / 55 := by
  push_cast at hsum
  have hcx := repetition_height D hP hu hH hbudget (htail tx htx) hb hx hhx
  have hcy := repetition_height D hP hu hH hbudget (htail ty hty) hb hy hhy
  have hcz := repetition_height D hP hu hH hbudget (htail tz htz) hb hz hhz
  push_cast at hcx hcy hcz
  have hs₀ : (0 : ℝ) ≤ s := by linarith only [hs₁]
  have hlam : (133 / 5720 : ℝ) ≤ min a (min (1 - ((3 : ℕ) : ℝ) * s) s) := by
    push_cast
    exact le_min ha (le_min (by linarith only [hs₂]) (by linarith only [hs₁]))
  have hreflect {w : ℕ} (hw : w ∈ E) (hw₃ : ((3 : ℕ) : ZMod 9) * (w : ZMod 9) = (b : ZMod 9))
      (hcw : (2993 / 5720 : ℝ) ≤ 2 * D.height w) :
      D.mass 0 + 3 * D.mass w ≤ s - 133 / 5720 := by
    have h := zero_reflection D D hP hu hb hw (k := 3) (by norm_num) hw₃ hs₀ le_rfl
      (by linarith only [hs₂]) (by push_cast; linarith only [hs₂])
    have htrim : max 0 ((1 - s) / ((3 : ℕ) : ℝ) - D.height w) ≤ 0 :=
      max_le le_rfl (by push_cast; linarith only [hs₁, hcw])
    push_cast at h htrim
    linarith only [h, htrim, hlam]
  have hrx := hreflect hx hx₃ hcx
  have hry := hreflect hy hy₃ hcy
  have hpz := D.packing z hz
  have hmx := D.mass_nonneg x
  have hmy := D.mass_nonneg y
  rcases le_total (D.mass x) (D.mass y) with h | h
  · linarith only [hsum, hry, h, hmx, hmy, hpz, hcz, hs₂]
  · linarith only [hsum, hrx, h, hmx, hmy, hpz, hcz, hs₂]

private theorem reflectedCap_nine_low : ReflectedCapOn 9 (133 / 440) (fun _ => 3 / 55) := by
  intro U S P a s H u b E D hP hu hH ha has hs₁ hs₂ hbudget L A hmem htail hAE hb
  simp only [specialReflected, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
    ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  all_goals first
    | exact absurd h (by norm_num)
    | subst hAE
  · exact nine_bound (x := 1) (y := 4) (z := 5) (tx := 1) (ty := 4) (tz := 1) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 1) (y := 7) (z := 8) (tx := 1) (ty := 7) (tz := 7) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 4) (y := 7) (z := 2) (tx := 4) (ty := 7) (tz := 4) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 2) (y := 8) (z := 1) (tx := 2) (ty := 8) (tz := 2) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 2) (y := 5) (z := 7) (tx := 2) (ty := 5) (tz := 5) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 5) (y := 8) (z := 4) (tx := 5) (ty := 8) (tz := 8) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The reflected cap at order nine. -/
theorem reflectedCap_nine : ReflectedCap 9 :=
  reflectedCap_nine_low.mono le_rfl (fun s hs _ => by unfold bound; linarith)

/-- At the last two order-thirteen supports the donors below the pure reciprocal centers of
the labels `10, 11, 12` and the full label `9`, of mass `w` when present, reflect onto the zero
class, and the largest payment covers them all. -/
private theorem thirteen_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H w τ v : ℝ} {u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s 13 u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 13)) (hH : 0 ≤ H)
    (ha : 133 / 5720 ≤ a) (hs₁ : 133 / 440 ≤ s) (hs₂ : s ≤ 7 / 23)
    (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ ([0, 8, 9, 10, 11, 12] : List ℕ), ProfileTail U S (u : ZMod 13) (t : ZMod 13) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 13) * (n : ZMod 13) = ((1 : ℕ) : ZMod 13))
    (hsum : ((13 : ℕ) : ℝ) * P s = D.mass 0 + w + D.mass 10 + D.mass 11 + D.mass 12)
    (hw : D.mass 0 + 3 * w ≤ s - 133 / 5720) (hzero : D.mass 0 ≤ s - 133 / 5720)
    (h10 : 10 ∈ E) (h11 : 11 ∈ E) (h12 : 12 ∈ E) (hτ : 0 ≤ τ)
    (hτ10 : (1 - s) / 4 - (2993 / 5720) / 3 ≤ τ)
    (hv : 4 * s - 1 / 2 - 133 / 11440 + τ ≤ 13 * v) : P s ≤ v := by
  push_cast at hsum
  have hs₀ : (0 : ℝ) ≤ s := by linarith only [hs₁]
  -- A donor below `c` with `k c = 1 - A` pays `k` times its width up to a trim `τ`.
  have hdonor {r k : ℕ} {c τ : ℝ} (hr : r ∈ E) (hk : 1 ≤ k)
      (hres : ((k : ℕ) : ZMod 13) * (r : ZMod 13) = ((1 : ℕ) : ZMod 13)) (hc : 0 ≤ c)
      (hcs : c ≤ s) (hkc : (k : ℝ) * c = 1 - 133 / 5720) (hτ : 0 ≤ τ)
      (htrim : (1 - s) / k - D.height r ≤ τ) :
      D.mass 0 + k * (D.mass r - (s - c)) ≤ s - 133 / 5720 + k * τ := by
    obtain ⟨E', -, ⟨D'⟩⟩ := exists_massData hP hc (by norm_num : 0 < 13) hu
    have h := zero_reflection D D' hP hu hb hr hk hres hc hcs (by linarith only [hs₂])
      (by rw [hkc]; norm_num)
    have hcut := mass_le_of_cutoff D D' hP hc hcs r
    have hmin : (133 / 5720 : ℝ) ≤ min a (min (1 - k * c) s) :=
      le_min ha (le_min (by rw [hkc]; norm_num) (by linarith only [hs₁]))
    have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hmax := mul_le_mul_of_nonneg_left (max_le hτ htrim) hkR
    have hcut' := mul_le_mul_of_nonneg_left (show D.mass r - (s - c) ≤ D'.mass r by
      linarith only [hcut]) hkR
    linarith only [h, hmin, hmax, hcut']
  have hc10 := repetition_height D hP hu hH hbudget (htail 10 (by decide)) hb (r := 10) (k := 3)
    h10 (by decide)
  have hc11 := repetition_height D hP hu hH hbudget (htail 9 (by decide)) hb (r := 11) (k := 4)
    h11 (by decide)
  have hc12 := repetition_height D hP hu hH hbudget (htail 8 (by decide)) hb (r := 12) (k := 7)
    h12 (by decide)
  push_cast at hc10 hc11 hc12
  have hd10 := hdonor (k := 4) (c := 5587 / 22880) (τ := τ) h10 (by norm_num)
    (by decide) (by norm_num) (by linarith only [hs₁]) (by norm_num) hτ
    (by push_cast; linarith only [hτ10, hc10])
  have hd11 := hdonor (k := 6) (c := 5587 / 34320) (τ := 0) h11 (by norm_num)
    (by decide) (by norm_num) (by linarith only [hs₁]) (by norm_num) le_rfl
    (by push_cast; linarith only [hs₁, hc11])
  have hd12 := hdonor (k := 12) (c := 5587 / 68640) (τ := 0) h12 (by norm_num)
    (by decide) (by norm_num) (by linarith only [hs₁]) (by norm_num) le_rfl
    (by push_cast; linarith only [hs₁, hc12])
  push_cast at hd10 hd11 hd12
  linarith only [hsum, hw, hzero, hd10, hd11, hd12, hv]

private theorem reflectedCap_thirteen_of_bounds {lo τ : ℝ} {v : ℝ → ℝ}
    (hlo : 133 / 440 ≤ lo) (hτ : 0 ≤ τ) (hτ10 : ∀ s, lo ≤ s → (1 - s) / 4 - (2993 / 5720) / 3 ≤ τ)
    (hpacking : ∀ s, lo ≤ s → s ≤ 7 / 23 → 5 * s - 133 / 5720 - 3 * (2993 / 5720) / 2 ≤ 13 * v s)
    (hv : ∀ s, lo ≤ s → s ≤ 7 / 23 → 4 * s - 1 / 2 - 133 / 11440 + τ ≤ 13 * v s) :
    ReflectedCapOn 13 lo v := by
  intro U S P a s H u b E D hP hu hH ha has hs hs₂ hbudget L A hmem htail hAE hb
  have hs₁ := hlo.trans hs
  simp only [specialReflected, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h
  all_goals cases h
  all_goals subst hAE
  all_goals have hzero := D.zero_mass
  all_goals rw [min_eq_left has] at hzero
  · -- Packing at the actual cutoff.
    have hsum : ((13 : ℕ) : ℝ) * P s =
        D.mass 0 + D.mass 5 + D.mass 6 + D.mass 7 + D.mass 12 := by
      rw [D.total]; simp [Finset.sum_insert, add_assoc]
    have hc5 := repetition_height D hP hu hH hbudget (htail 4 (by decide)) hb (r := 5) (k := 2)
      (by decide) (by decide)
    have hc6 := repetition_height D hP hu hH hbudget (htail 4 (by decide)) hb (r := 6) (k := 6)
      (by decide) (by decide)
    have hc7 := repetition_height D hP hu hH hbudget (htail 0 (by decide)) hb (r := 7) (k := 2)
      (by decide) (by decide)
    have hc12 := repetition_height D hP hu hH hbudget (htail 4 (by decide)) hb (r := 12)
      (k := 3) (by decide) (by decide)
    have hp5 := D.packing 5 (by decide)
    have hp6 := D.packing 6 (by decide)
    have hp7 := D.packing 7 (by decide)
    have hp12 := D.packing 12 (by decide)
    push_cast at hsum hc5 hc6 hc7 hc12
    linarith only [hsum, hzero, hc5, hc6, hc7, hc12, hp5, hp6, hp7, hp12, ha, hpacking s hs hs₂]
  · exact thirteen_bound (w := 0) D hP hu hH ha hs₁ hs₂ hbudget htail hb
      (by rw [D.total]; simp [Finset.sum_insert, add_assoc]) (by linarith only [hzero, ha])
      (by linarith only [hzero, ha]) (by decide) (by decide) (by decide) hτ (hτ10 s hs) (hv s hs hs₂)
  · have hc9 := repetition_height D hP hu hH hbudget (htail 9 (by decide)) hb (r := 9) (k := 2)
      (by decide) (by decide)
    have h := zero_reflection D D hP hu hb (x := 9) (k := 3) (by decide) (by norm_num)
      (by decide) (by linarith only [hs₁]) le_rfl (by linarith only [hs₂])
      (by push_cast; linarith only [hs₂])
    have hmin : (133 / 5720 : ℝ) ≤ min a (min (1 - ((3 : ℕ) : ℝ) * s) s) := by
      push_cast
      exact le_min ha (le_min (by linarith only [hs₂]) (by linarith only [hs₁]))
    have htrim : max 0 ((1 - s) / ((3 : ℕ) : ℝ) - D.height 9) ≤ 0 :=
      max_le le_rfl (by push_cast at hc9 ⊢; linarith only [hs₁, hc9])
    push_cast at h htrim hmin
    exact thirteen_bound (w := D.mass 9) D hP hu hH ha hs₁ hs₂ hbudget htail hb
      (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by linarith only [h, htrim, hmin]) (by linarith only [hzero, ha])
      (by decide) (by decide) (by decide) hτ (hτ10 s hs) (hv s hs hs₂)

/-- The reflected cap at order thirteen. -/
theorem reflectedCap_thirteen : ReflectedCap 13 :=
  reflectedCap_thirteen_of_bounds (τ := 133 / 11440) le_rfl (by norm_num) (by intro s hs; linarith)
    (by intro s hs₀ hs₁; unfold bound; linarith) (by intro s _ _; unfold bound; linarith)

private theorem reflectedCap_thirteen_at_join :
    ReflectedCapOn 13 (7 / 23) (fun _ => 37553 / 684112) :=
  reflectedCap_thirteen_of_bounds (τ := 0) (by norm_num) le_rfl (by intro s hs; linarith)
    (by intro s hs₀ hs₁; linarith) (by intro s hs₀ hs₁; linarith)

private noncomputable def specialJoinBound (e : ℕ) : ℝ :=
  if e = 13 then 37553 / 684112 else 3 / 55

/-- The special doubled orders on the right follow from their census through `7/23` and
the residue classes available in the layer above it. -/
theorem rightSpecialDoubledTailCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} (he : e ∈ ([9, 13, 17, 19] : List ℕ))
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n) (ha : 133 / 5720 ≤ a)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (L : Finset (ZMod e)) (b : ZMod e) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = e)
    (hmiss : b ∉ L + L) (hcontracted : ContractedTailRanks L b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : P s ≤ bound s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  have he₀ : 0 < e := by omega
  have hleft : P (7 / 23) ≤ specialJoinBound e := by
    rcases he with rfl | rfl | rfl | rfl
    · have hcap := specialTailCap_nine_on (modulus := 4620) (lo := 133 / 440) (v := fun _ => 3 / 55)
        (by decide)
        (by intro _ _; norm_num) reflectedCap_nine_low
      simpa only [specialJoinBound, ite_eq_right (by decide : 9 ≠ 13)] using
        hcap U S P a (7 / 23) hP hD ha (by norm_num) le_rfl L b hL₀ hL hmiss hcontracted hb htail
    · have hcap := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23) (v := fun _ => 37553 / 684112)
        (by decide : Nat.Prime 13) (by decide) (by decide) special_ok_13_1 (by intro _ _; norm_num) reflectedCap_thirteen_at_join
      simpa only [specialJoinBound, ite_true] using
        hcap U S P a (7 / 23) hP hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
    · have hcap := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 3 / 55) (by decide : Nat.Prime 17) (by decide) (by decide) special_ok_17_1
        (by intro _ _; norm_num)
        (reflectedCapOn_of_absent fun _ _ _ h => by simp [specialReflected] at h)
      simpa only [specialJoinBound, ite_eq_right (by decide : 17 ≠ 13)] using
        hcap U S P a (7 / 23) hP hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
    · have hcap := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 3 / 55) (by decide : Nat.Prime 19) (by decide) (by decide) special_ok_19_1
        (by intro _ _; norm_num)
        (reflectedCapOn_of_absent fun _ _ _ h => by simp [specialReflected] at h)
      simpa only [specialJoinBound, ite_eq_right (by decide : 19 ≠ 13)] using
        hcap U S P a (7 / 23) hP hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
  refine rightTailCap_of_left hP he₀ ha hs₀ hs₁ hb htail hleft ?_
  have hcard : e - L.card = (e + 1) / 2 := by omega
  rw [hcard]
  rcases he with rfl | rfl | rfl | rfl <;> norm_num [specialJoinBound, bound] <;> linarith only [hs₁]

end Erdos361.Row26
