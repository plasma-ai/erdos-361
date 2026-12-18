module

public import Erdos361.UpperBound.Rows.Row26.GateRanks
public import Erdos361.UpperBound.Rows.Row26.GateSpecial
public import Erdos361.Certificates.Row26Doubled.SpecialData
import Erdos361.Certificates.Row26Doubled.SpecialNineteen
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the special orders of the moving doubled gate

At the orders `9, 13, 17, 19` the census of
`Erdos361/Certificates/Row26Doubled/SpecialData.lean` bounds the profile at `s` by `3/55`
except at the reflected supports, whose bound is `ReflectedCap`. Order 9 has targets `3` and
`6` on multiples of `4620`; at the primes the target is normalized to `1` by a unit, as anchor
A15 does (`Anchors/A15/DoubledNine.lean`, `DoubledPrimeSupport.lean`).
-/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Row26

open Shared T6 A15 Certificates.Row26Doubled

/-- The reflected supports of order `e` have the stated cap above the lower cutoff. -/
def ReflectedCapOn (e : ℕ) (lo : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s H : ℝ) (u b : ℕ)
    (E : Finset ℕ), DenseMassData U S P a s e u E → StandingProfile U S P a →
    IsUnit (u : ZMod e) → 0 ≤ H → 133 / 5720 ≤ a → a ≤ s → lo ≤ s → s ≤ 7 / 23 →
    (2993 / 5720 : ℝ) ≤ 1 - H →
    ∀ L A : List ℕ, (e, b, L, A) ∈ specialReflected →
      (∀ t ∈ L, ProfileTail U S (u : ZMod e) (t : ZMod e) H) → A.toFinset = E →
      (∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) → P s ≤ v s

/-- The reflected supports above `133/440` obey row 26's moving benchmark. -/
abbrev ReflectedCap (e : ℕ) : Prop := ReflectedCapOn e (133 / 440) bound

/-- A stronger reflected comparison gives any larger benchmark on its subrange. -/
theorem ReflectedCapOn.mono {e : ℕ} {lo lo' : ℝ} {v v' : ℝ → ℝ}
    (h : ReflectedCapOn e lo v) (hlo : lo ≤ lo')
    (hcmp : ∀ s, lo' ≤ s → s ≤ 7 / 23 → v s ≤ v' s) : ReflectedCapOn e lo' v' := by
  intro U S P a s H u b E D hP hu hH ha has hs₀ hs₁ hbudget L A hmem htail hE hb
  exact (h U S P a s H u b E D hP hu hH ha has (hlo.trans hs₀) hs₁ hbudget L A hmem htail hE hb).trans
    (hcmp s hs₀ hs₁)

/-- Orders without reflected supports have the reflected cap trivially. -/
theorem reflectedCapOn_of_absent {e : ℕ} {lo : ℝ} {v : ℝ → ℝ}
    (habsent : ∀ b L A, (e, b, L, A) ∉ specialReflected) : ReflectedCapOn e lo v :=
  fun _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _ _ _ L A h => (habsent b L A h).elim

/-- Orders without reflected supports satisfy the moving benchmark. -/
theorem reflectedCap_of_absent {e : ℕ}
    (habsent : ∀ b L A, (e, b, L, A) ∉ specialReflected) : ReflectedCap e :=
  reflectedCapOn_of_absent habsent

private theorem three_fiftyfive_le_bound {s : ℝ} (hs : 133 / 440 ≤ s) : (3 / 55 : ℝ) ≤ bound s := by
  unfold bound
  linarith only [hs]

private theorem profile_le_of_checked_special_on {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H lo : ℝ} {v : ℝ → ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 19) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : 133 / 5720 ≤ a) (has : a ≤ s) (hs₁ : lo ≤ s) (hs₂ : s ≤ 7 / 23)
    (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H) (hv : 3 / 55 ≤ v s)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcheck : checkSpecialWith e b (specialLeaf specialWords specialReflected e b) = true)
    (hrefl : ReflectedCapOn e lo v) : P s ≤ v s := by
  refine profile_le_of_special_cases D hP hu he₄ he hE hH ha has hs₂ hbudget hv
    T hT₀ hT hmiss htail hb ?_
  intro L A hLsub hvalid hAsub hLT hAset
  rcases special_budget_or_leaf hcheck hLsub hvalid hAsub with h | h
  · exact Or.inl h
  · rcases specialLeaf_cases h with hw | hr
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (hrefl U S P a s H u b E D hP hu hH ha has hs₁ hs₂ hbudget L A hr
        (fun t ht => htail _ (hLT t ht)) hAset hb))

/-- A checked special census and the reflected cap bound the profile at `s`. -/
theorem profile_le_of_checked_special {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 19) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : 133 / 5720 ≤ a) (has : a ≤ s) (hs₁ : 133 / 440 ≤ s) (hs₂ : s ≤ 7 / 23)
    (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcheck : checkSpecialWith e b (specialLeaf specialWords specialReflected e b) = true)
    (hrefl : ReflectedCap e) : P s ≤ bound s :=
  profile_le_of_checked_special_on D hP hu he₄ he hE hH ha has hs₁ hs₂ hbudget
    (three_fiftyfive_le_bound hs₁) T hT₀ hT hmiss htail hb hcheck hrefl

/-- A moving special comparison with a chosen lower cutoff and benchmark. -/
def SpecialTailCapOn (modulus e : ℕ) (lo : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, modulus ∣ n) → 133 / 5720 ≤ a →
    lo ≤ s → s ≤ 7 / 23 →
    ∀ (L : Finset (ZMod e)) (b : ZMod e), 0 ∈ L → 2 * L.card + 1 = e → b ∉ L + L →
      ContractedTailRanks L b → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      (∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) → P s ≤ v s

/-- **Prime special orders.** A checked census at target `1` and the reflected cap give the
moving cap at a prime order; any nonzero target is normalized to `1` by a unit. -/
theorem specialTailCap_of_prime_on {modulus e : ℕ} {lo : ℝ} {v : ℝ → ℝ} (he : Nat.Prime e) (he₄ : 4 ≤ e) (he₁₉ : e ≤ 19)
    (hcheck : checkSpecialWith e 1 (specialLeaf specialWords specialReflected e 1) = true)
    (hbench : ∀ s, lo ≤ s → 3 / 55 ≤ v s) (hrefl : ReflectedCapOn e lo v) :
    SpecialTailCapOn modulus e lo v := by
  intro U S P a s hP _ ha hs₁ hs₂ T b hT₀ hT hmiss _ hb htail
  by_cases has : a ≤ s
  swap
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge has)]
    exact (by norm_num : (0 : ℝ) ≤ 3 / 55).trans (hbench s hs₁)
  classical
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  let : Fact (Nat.Prime e) := ⟨he⟩
  have : NeZero e := ⟨he.ne_zero⟩
  have hbunit : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
  let u : ℕ := (b⁻¹).val
  have huval : (u : ZMod e) = b⁻¹ := ZMod.natCast_zmod_val _
  have hu : IsUnit (u : ZMod e) := by rw [huval]; exact hbunit.inv
  have hub : (u : ZMod e) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbunit]
  let L := T.image (fun r => (u : ZMod e) * r)
  have hL₀ : 0 ∈ L := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
  have hL : 2 * L.card + 1 = e := by
    rw [show L.card = T.card from
      Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
  have hmiss' : ((1 : ℕ) : ZMod e) ∉ L + L := by
    intro ht
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hy
    apply hmiss
    refine Finset.mem_add.mpr ⟨r, hr, s', hs', hu.mul_left_cancel ?_⟩
    rw [mul_add, hub, hxy, Nat.cast_one]
  have htail' (r : ZMod e) (hr : r ∈ L) : ProfileTail U S (u : ZMod e) r (1 / 2 - a) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    intro ε hε
    filter_upwards [htail t ht ε hε] with n hn z hz hheight
    exact hn z (by simpa only [one_mul] using hu.mul_left_cancel hz) hheight
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = ((1 : ℕ) : ZMod e) :=
    hb.mono fun _ hn => by rw [hn, hub, Nat.cast_one]
  have hs₀ : (0 : ℝ) ≤ s := (ha.trans has).trans' (by norm_num)
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs₀ he.pos hu
  exact profile_le_of_checked_special_on D hP hu he₄ he₁₉ hE (by linarith only [has, hs₂]) ha has
    hs₁ hs₂ (by linarith only [ha]) (hbench s hs₁) L hL₀ hL hmiss' htail' hb' hcheck hrefl

/-- The prime-order comparison with the moving benchmark on the given class. -/
theorem movingTailCap_of_prime_on {modulus e : ℕ} (he : Nat.Prime e) (he₄ : 4 ≤ e) (he₁₉ : e ≤ 19)
    (hcheck : checkSpecialWith e 1 (specialLeaf specialWords specialReflected e 1) = true)
    (hrefl : ReflectedCap e) : MovingTailCapOn modulus e :=
  specialTailCap_of_prime_on he he₄ he₁₉ hcheck (fun _ => three_fiftyfive_le_bound) hrefl

/-- The prime-order comparison on multiples of `4620`. -/
theorem movingTailCap_of_prime {e : ℕ} (he : Nat.Prime e) (he₄ : 4 ≤ e) (he₁₉ : e ≤ 19)
    (hcheck : checkSpecialWith e 1 (specialLeaf specialWords specialReflected e 1) = true)
    (hrefl : ReflectedCap e) : MovingTailCap e :=
  movingTailCap_of_prime_on he he₄ he₁₉ hcheck hrefl

/-- **Order nine.** On multiples of three the nonzero target is `3` or `6`. -/
theorem specialTailCap_nine_on {modulus : ℕ} {lo : ℝ} {v : ℝ → ℝ} (h₃ : 3 ∣ modulus)
    (hbench : ∀ s, lo ≤ s → 3 / 55 ≤ v s) (hrefl : ReflectedCapOn 9 lo v) :
    SpecialTailCapOn modulus 9 lo v := by
  intro U S P a s hP hclass ha hs₁ hs₂ T b hT₀ hT hmiss _ hb htail
  by_cases has : a ≤ s
  swap
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge has)]
    exact (by norm_num : (0 : ℝ) ≤ 3 / 55).trans (hbench s hs₁)
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  obtain ⟨n, hcn, hbn⟩ := (hclass.and hb).exists
  have hn₃ := Nat.mod_eq_zero_of_dvd (h₃.trans hcn)
  have hres := congrArg ZMod.val hbn
  rw [ZMod.val_natCast] at hres
  have hbmod : b.val % 3 = 0 := by rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
  have hblt := b.val_lt
  have hcheck : checkSpecialWith 9 b.val
      (specialLeaf specialWords specialReflected 9 b.val) = true := by
    rcases (show b.val = 3 ∨ b.val = 6 by omega) with hbval | hbval
    · rw [hbval]; exact special_ok_9_3
    · rw [hbval]; exact special_ok_9_6
  have h1 : IsUnit ((1 : ℕ) : ZMod 9) := by simp
  have hs₀ : (0 : ℝ) ≤ s := (ha.trans has).trans' (by norm_num)
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs₀ (by decide : 0 < 9) h1
  refine profile_le_of_checked_special_on (H := 1 / 2 - a) D hP h1 (by decide) (by decide) hE
    (by linarith only [has, hs₂]) ha has hs₁ hs₂ (by linarith only [ha]) (hbench s hs₁) T hT₀ hT ?_ ?_ ?_
    hcheck hrefl
  · simpa only [ZMod.natCast_zmod_val] using hmiss
  · simpa only [Nat.cast_one] using htail
  · simpa only [Nat.cast_one, one_mul, ZMod.natCast_zmod_val] using hb

/-- The order-nine comparison with the moving benchmark on the given class. -/
theorem movingTailCap_nine_on {modulus : ℕ} (h₃ : 3 ∣ modulus) (hrefl : ReflectedCap 9) :
    MovingTailCapOn modulus 9 :=
  specialTailCap_nine_on h₃ (fun _ => three_fiftyfive_le_bound) hrefl

/-- The order-nine comparison on multiples of `4620`. -/
theorem movingTailCap_nine (hrefl : ReflectedCap 9) : MovingTailCap 9 :=
  movingTailCap_nine_on (by decide) hrefl

/-- **Order seventeen.** No reflected support remains. -/
theorem movingTailCap_seventeen : MovingTailCap 17 :=
  movingTailCap_of_prime (by decide) (by decide) (by decide) special_ok_17_1
    (reflectedCap_of_absent fun b L A h => by simp [specialReflected] at h)

/-- **Order nineteen.** No reflected support remains. -/
theorem movingTailCap_nineteen : MovingTailCap 19 :=
  movingTailCap_of_prime (by decide) (by decide) (by decide) special_ok_19_1
    (reflectedCap_of_absent fun b L A h => by simp [specialReflected] at h)

/-- **Order thirteen**, from its reflected cap. -/
theorem movingTailCap_thirteen (hrefl : ReflectedCap 13) : MovingTailCap 13 :=
  movingTailCap_of_prime (by decide) (by decide) (by decide) special_ok_13_1 hrefl

end Erdos361.Row26
